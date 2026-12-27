import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96216999387271) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 18143082815497))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119307280490633)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 1368103))) (.fork (leaf 30239321546759) (.fork (leaf 56627600613383) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 64325524299827)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 99517816152213) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323533) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 114912858267791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 46734814781461)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397308512430458568904) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212113))) (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 141302345474265)))))) (.fork (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66528037642343))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 70926084186217) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956185305) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4292897) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424137) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4407759)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4489729) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 117657408552976)))) (.fork (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091)))) (.fork (.fork (leaf 11677319203) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10010a788fff2a0a21030097c0e8f077303c780f34879c079f13a5ca4b089ef090b0ec682002247d0a788fff29fda205c11b6092e03a281dc81dde0ef603c001e090f080f0f292c213d409ec09ee04f781dd50ec2d34902c80efa87ff94fa5148c074e03bc01e400f840f8603e503e591f340f9e291201f1591c407d1434202d9a5b754c91169c53e5474752ff87ff94f850ea24dad0eb30fff29eca3bdc1e0c85b2077db238816cc3c5a0a788fff29e623eb81fcc87f42931227bc0ed8859007e33238816cc3fba1ffe53c843eca16ca6de414f10ba48cb747ff94cc4a75285dc03160316818b60c5e07cf82ebc0ff2d258427a813d813dc09ef02a3014f8150c07b643d623b79a692097b03f32e9cc0b620ca70ffd0fff29ad03fbc0ff4075807cb81f601ffe04da29cc83f1d147c053c47ff9444513df3972159e48e2259ba1484a71e8fff027a827dca278d2b41db5053c47ff928ec0f6884f6289e34ad017fc37c2476d236690d9c84bc0220034380d140d7f034f03ffc0f54d37042a502a5c6f52c3ee439e21bb01bb60e0f072d90a644df4247d160e535b42aa9468c131e052c28d2256750a9c84a80376012c009308e1603870b8d90b7204e104e7a112a19b43ffd1b2414f1a6aa8f8707dd8d6b292c414f1a68e8e9b075d9496109ea04f604f7027bc1d2c8e864909a2b3c91c5236e0a78d34243e81496113dec5b60a788b6602d9025e8a66807e407e7146b109ea04f604f781ec51e9eb24a9bcf48e207ff12ef292c42e991ffe05e0030703ed80ff807f842d91390116cc05b207fda18103f2c14f1174c8fff294094c350bc205e2030701d700f0c0fb603fe01fe17b7c89ef298701480a6208588246ec29b83f2a221a7e0d4afe5d4414f11ffe530043c081e641f5c0fe66931213d413de097a25e50148293454bf51e4c0f3fa4c7040147ff94ba1104c049a049b03bdc1e0c878803c4825e8a5e04d161df7053c647103c590a400684292e213d413df2dc61ffe52ae07f781fe40ff4075907cb81f600fb252be076d212f0a4cc8acf259ba1488088009f725a314b310a940a9725a610fb9123c848e4376092065f2410055144a8f7143301bb0123c848e437b11bd497c084ae024111eb9876d49a829e414f11ffe09ef289e34ae10c0d4ada1ffe52b42643a22187e3c2b3c91c4058809820fafd09f3236e0a78858d294794a9d1f76076844f7d258829e22e99a5348bc6031603fdc1dbe89ef294e2162091bafcba1f9c88869913053c692c213d409ec09ef076f01da41d9e097a2943134583b5414f10ea2075e075f03a1d13de528727860ea782c4525d8567828f891c44bbc43424adf8200214f11ffe040a044381d101d1c0e9b03a803ab80eb08eb6075d9496109ea04f604f783a591d0cd26b0753326ce4e5c2b3e6bcc27b80c0d44f21f8cc8e299430fff2643a11087e3c3cea5c2c3ffc1d5e078107f321fda92c52d7e911c25e816cc4b5c28980762832e348dd0b6a05b6075701e000f300fae07d783f9c0fea513c67e1b23881fdc8684029082c1c12f40b6602e8a1ca91cac86e9037601ba00e580e0f07378ba4185664bc74982076c8200348c508180792274b93bd4793c1749a44685dc07cf81f78a44807e6647101ff90d08097a05b30148a5aec2b3e77ac1001a41a840a074d81d400eb4513c690d13bd47535238825fa8ebf46cd21a101a1c0521034a0e1c4160e4b9704bd129a074341749a4028bb607cd825e84d0ac8e207fd21a1016cc05221dd24acb832e347b10a4c0a4e077783e1c0f88097a28fb01f190b65320291c407d2429001a1016cc4bc60767a1620260a4e0e1ebd51af4567946dc121e51c4289e3238825fa8d9a43672367d0a400d0e034501a300d28069e068b947410fc0868405b312e5c12f407696572a1620260aea4a97888684058393fe412f40b66259a213e409f43deb05b304cee59a42a78a2b8897a030203efd0a40068405b312e5c9668c2ac03b42b93e5b043bd8935a078a43420148470e0097a1696cb34a8d623bd89dea3bea9798515e45ff13c301f4c4bdd45a70243e8ccc263e21fc38d90e388e3a437481bb01bb606e803960383c2fe6c5ae0a78c39145b3025e81f9eb7b74340018140a400d9a4367234380d14069406b381ad80d3c058d26f3a49c0a2f28a9b080421ce91cee873c437481bb01bb60706072d8b7da4b1d45cd13ac0b07254d04c948a3306ce0a78865c43d8a4c98919ec3564376037ec1cee4f1b2216214c014dc053a029c83dd9199e893b451b019a0093c6072a278cf0c1f4d053c47d3345281f7e86802865b4174146c051803dd225e88ad83776423281620893484f927780f5f832881a1016cc514525cb8768823281620a27e097a029112dce59a410d80b1446a20fa90fff286414324a25e88db03a203b981e0c878603b13412c1df6858896d70fff2895a1e699d2f24261ffe5125475b01e100ff0cbaa0edd0fff288801fe80eb0078207cb81f641fcc511a259d22b3e82552ce9159e0b67029e23ffc1fecd0cb428c028e8110d3eeaa2088eae03c003ebc0fec076c688322d389c808acf9f874bdf42c44507848fb43cd092c0eef077b03c3c0ec2d0fa03c522c5e4d6c19440d0838700fd522b3c0b10097a96c550d2286c14331159e48e225df21a10a1d4ce7d1dbf50e54767a16207b3e058a1f1f50e003b4825e80a440b079b1505880982943651e9c87b0427c0148a5c3425ea5b54f6e11d0c8b0f02c401d510b1c3a9a169c50ce475d816ca72054331159f3a1e9e1939220a788680a0430465a18d049c0747ce418200a14f11ffe5072433f01a00256e8dc6434501b38a15c8826077303c190f0c0789078b225eca1608b4e02d88ea12724427dc0a432dc6a0f68acf23cf8ea11169c508544bd9428ca13c078a075fcbbe832e21998199c0eb603c24bb7a84ca3a6c0ea00eae075dcb51832e3424ca1208664033283c3e5dbc3bd80f880faf9759508d477781e025ab41971a1104bac42da816da82ac19710a4c0a4e978d0fff03fc01fe81f2e07d907f303fd909784d2202914d1f87ff816340ff0075803c101e680fb20fe627298fc7820023ffca0c08816077783bd80f00078243c203c3ca0cc4fd01df50acf247110dc50f148b4e03424b5687ff9416d0b1a3c1a0a788a3ba0430fff282c216343fc43ffca092858d1fcd05d14395239590dd206ec037401cb01c1e0e6f0290c2b38567cf0c84434c8787ff82c1c7b705027428c140a4a07807fa07cb81f6496748b1e276f87ea84bd81640163e502a647113a1d169c4d89281921f426cb52ef90d08502d42361400e58b540ac1fb52de213ef329a9b021f861ffe48ec0f350fff281032388a042879a42c80f278328cfdfa7f814071097c0e8e9dd7065c47ff940350a4c0a4e078f83e1c0f880f9743e801f499d2c897b034202d39c3c43ffca01207fa03ac4fe5a80222a780f240fbe27f407e0989850018290939d4bf9c10019ff88409020513fa075fd3fe11f7e868405b34b97a7fa123bc9c164d82977d0acf278313925169d3a5a08008fff040b0205c1dde0782478781e299d2c868405a74b9783cd01f600fb24b3a674b22b3e74c43ffc9fb687d842c6c3b0a47112f3097500fff27ea03f1d1f8d3f3e1ffe4f0c078303f9a7e7416ca6bcc243e29f43ffc09b40886263e33f009e3e0b4e07cb814800b5c4fa71fbd07f627da8fc6a7dda19711ffe0cc707cf13c7c3fd50ed01ffe4fb5263e216c81f2f3ed20f953b7a0a788fff263e22d380b640b6702d701d600f040f9607fb23f790d000fff03d5213e898004f224232813f898b043a404c7814b02b3a86ec06f381c041c2c070e038801c709ed08bfe0c2f226f91b3486ce4383238391a1c068a0374837581b7606e5034f037180e220714093813db1883a8589029e232dd0cb88fff03f522c3c822285401ed0019890ce80ccf4337033780a1484ea423d011e022ac14f11ffe0f7b451b4f21832e33b899e58cc6427ae015390a7405390667a24ed0b840454312704004200a14f11ffe054a27a003ded146c0c8709f42e1bc1b768dbe61c4034380d1406ae035881b201b2e0d6e027e13cfd133604d421d58209d86fcb8de134e09ba4383238390dd20dd603960377c1cbc3a8905d3219719e5404f4431081880199e85e443370337a1ff43ffc9e061ed2080284640463824ed104ec339022a02adc8fec3ffd4c443ffc80503dee0b644bcc278593c1e63e414f10a38438f4c2f236690d9c8d9e468701a281a2c0d4706af836ec1b8c0d5e84e14bcc9e15049c9e090886278223abc0fed3b7a0f428acf9c9505b298f90ba6432e23ffc121e4ef445e302f1c198e0664079f03eec0ff4ce9c48b9016ca68b53bc10f380fb608b94ba8a76d22b3c9db64e9a277523c9a5c2c3ffc985e4bcc044313b7898de85b202c483ffc0fd48b0f2470cd2e87ff81e049ab83f9a1fff31120800ced7420648eb82002247d0ba48cb747ff93a689d3c8a9e054f815400aa40ef7079303e1c1f5c07d847d32b93c12f44eac442d815b10d748d7646bba65fd1a1c06880345018781a7406e106c701a580db4066249380444d11ae909403348335c9d3e12629d50119145b301489f96c14f10ca2068021d821460146c07ba62b60d98e24d424fc597d2e1422e539221f7611721f9d049c03a8cdbb85a74d168567c8ea87ff939d9159e4e7c2747a236c8af03c1a1ffe4e87477781e000f04878407878e1c271143ffc970a4e7f03fc01fe81f2e07d907f34b3aa7202c4c10b10fcbe08008fff020401d100eb08ebb9c6543a79ce94b4d70f30fff2738a7ea83c142e990cb88fff25c2939219cb68bc6062f818c0198e066403c481fe91ffc860c029081a100b620caf663e30ec839b4485876d43ffc87664e5025e61394d1ffe0fe666b60fee87ff93460977c3fda08028fff0413024dc1e0c8f1642d8cd16a5e64bdf87ff83f1d1f4e07e507e303bec1f9d38ce0eb936ee0a78ce3207d381f940f8c0fc603ca03a989c6689ef03b5225ec9c16f60e9c172f7691c4058d1d69a14f113de05881edc1237422e44b852708138850f880faf03ee1382c12f4f60e8aae4e1a1efc866c985348521027cca3b832e224e80a4c0a4e03e923d790d0805212705825ea707421b878d8fe4609f242f64899ae9085a7138190f8ac8e205b307d1829e3375509ea04f604f7027bc0a8a05460543137d09bea4df803e301f926f9cea109b860ecf9be743721f4f43711df54ded4328816340ed487654763c8dba6f3aea100f280ea607e7b37962f641da991c41dc212f63a8403d8a3d3d1f9ecdd8051f0263c0a583a88621a0216c8be43dda152e054c1d319008a6e483be81f4e07c603ca01f901d4c090f029e22d98978a86808bd948e226e121d689b86846502c43ba09d420edb9c380e1c4970a4dbc05b301f4a5e2c2d9a4a3c10051ffe041002088221c111e044803a281d380eb28eb703af03af89b52cdaa647102d983b0416c8753c14f19b4c89ef8adb0b0726cf81d559b424d161d4f0b1f25af8e87a6bfb238891ba07604743a1a1012f6052225b93132832e3363d0a4c0a4e03e923b3d0d092f7298e0868404bd01488972e43357b65075203be01f101f5e0fbe24a3a1da50d092e5e97981faa26a3135e1126e0786077da16ca69dc110a63e419719ac8cd71433301d700fca85b19ab54d6f66a78ea7a6b5a1fd81f8c85b197bf0b66264012f6d99128fce442d8f23a6a3d35801f8c0fcf665445eca6a79356d0fe807f602d94bdf82d9132009aa8cc8a442d81104791c1dba97b6cc7c442d81104791c3b7e0938075c075f016c898de885b02208f238743c110876fc14f10d004d40078b01d806f6734c29a6e893703c303bed0b624c7c442d8f23808841d8a9a680ea705b34d3082d8934c10938075c9a2d4c8026414bc987ff81fe00ff4075903c103c181e6c0f9703ec83f989a244d151fed0fff07e3a2d59d2dc110013ee2866144f92d18734e393e0a9d0acf05b38221a63e43ffc96748b679a15053c432881a0091c44b375c1483ffc9a0c4c91442d81104791c3b6a0a788fff05a7016b81fbc93e81c0a23ded0a300a87053d815009960088621da83ffc854acc580376100681c2c070e038801c700e841216076d21ea9883a852c04c781528998089d604d3826e91c1c8dd6038a1334c18ae8c56430a830d84aaa04f4465321190118e0c66219c850a82e9232dd0db086d946dba34380d10068c0349036680dc206e606978f6807f5c866242e2819005c124a46196e8fff031101ed109c23d89662b01b610db28685468701a200ce806e103730f680331432dd70aecc521ed081b650cc4868803733da0829e228eded9d327d0fec4bdf6471123741fdc868462054c894567923886740c8dd264b131c10d083130958707d003e921a10866a0b4f0f930fff03fc01fe81f2e0fe6259d22b3e643d2e9897becc7c1f9d0fff03fc01fe81fcc4c6f1f8f07f403fb4bdf87ff83e5d0f9c07d097bf0ba6432e23ffc98de8c5f0319019941d7c078903fd225e80a410a2a0f152efa1ffe0b072635a2c5c783414f11ffe4bf0262fa13d413de4c62531106ee61dcc26f82c803a1c1d9f31721ffe4c5b458b8f9684bd4c4387ff931249896a6221bf6c3a20dfd065c44c79107519bc273e0dc28dc6468701a280db006ce0c2f385782c803a1e5efc3ffc988c8b170ff30fff262122c5c3cd4148261741001123ecbf12618a10280888044503ad03afd7b70c9400302861791b348d0e034681a521a943ffc983c8b170fb14998480421ce91cec8e77473d21ba41bac06ec06ef01be00e0c070406eb8396c1bfcf4fe1ffe4c1b458b8fef87ff93061162e1e0a0a788fff25ef83e5c1fec868025f2a14f11ffe4aba24a201480876a4c03451b03ded86eecb420376037ec80344ab21ffe07aa65fd300691bf686fe43760376c1cb70ea61ffe4bf21e41b23845fbe12701fe090a243da42ffa00c43ffe5f743ffc97da8b170eb30fff25f522c5c7cbc2c5c0a423fb4454d12d1a00d416243f54375c0e0a0e0f072dbf95a3da893ba5eea2c5c7e34e0aa5edc25edc3c42c5c12f44bce480421ce91cee8e7a437481bb01bbc06f806eb837f9dbe41480264b2cd21ffe12e20fb305900ed9053c43404bb7827c8f678342387887e7a66390b10130507b7a3d6d09f1272e162e48d31f9f053c427a813d813dc48db1edf067e095ba37190d1406ce25d603fec1ffc097a02900ee8e4f552e957b7ccba742c410ed03f2d155c162e1f96174c865c65cc22f1818be063204bd0148870f28736437481ba02ead0a2a97132e5a0a432de297108acf04bd0f60d0a404b1665c5013e496f00769058390cd548cc45c9d48c4bf40a423c7304bd4b1687ff81d201dce079103cc83cd91e7607a024cb219440d08052105b34b7784bdcb578583825e895ca89f7957b3dbc96c109f71d0f04014238811c989ec148812f4338a94050785857f4b62029112d991d6f15c27b06c335255ca13e548cc1d14969ef60e09f2fcb61d6e48dd8adf3aa39669040165a8a27dc08e20472710909f7962d08db03a283be90ec2897b0290827de54541488866aa4025bde1ba20df086fa437481bb00e74071c72470dfe5715237781cf4dea60df08df643748376c0dd0072c03840ea25ec843ffc1f8ec3fd07ff83f1d91c43fda0ba4c9ea432892c590bb80bba075d12c641dbcbae9456781620121e4b1b251d8ba41865c3f2d43760a4380e34071c073b8f60d17fd29220c0c488c7b07059003f32136a52c410010a7885d2657392b95153c0a9f02a8015440aa40e9f03bd03c980f8407da040781760960689ef6eed058d03b432be90b1c0fa657278f6f0121e4abb7e4f053c43ea22c3c6efebdbc09382259c50cc0d3b458b81239865c0688047d01f590d9206cc148302bd968e43c78162f23be0a78cacb427b027bc95a62c0b256e01634162e1daa159e4ad7256b23a3891d03a5a1e75280e0b1a0ec72478876583a803bd81f0c0fb703b4aba0d91d28b0e95894a022561a1d401dec0fb705839153097152374e4cd2ae51d1c0772079d02c1c0b1a0ec764913ab584eb493d8587c917a54502c1c0b1a0b17075303be80fc8090f174821bb01bf6071a038e01ca41cac0e77254a2216c2eacbdb6437421bb917fc06e906ef01cd80e5c065a465b22e99752819721b3486ce46cfa34380d14068c86ab0401547b8a198091c891e637a92a2c5decc7660cb909d692610400448fa14f1196e8acf0583928c494ce888e1edc21818180c12fd651d836691b3686ce474b234380d10068a034a035fc1ab40dc6253403a19163e075442aa8dcf00cc4920a029a185ba45a9117a52ba16340ec2c32e14800f60d17fc0606251d8ba417db686ec038d01c701cef292294771dee09b44a3b25280f60d94a2846574b1432e52330bfe174821bb01bf6071a038e039dc93d8865c4bab221d80dd086ea43772ea000dd20dd606ef01c180e6c0704947509d6919d072e032d232d9725e054e467b829dd199e86704b0905d243ad03c1c0ba80bae17483280d91224a074376027587b0684400bab221d81bce0dfb070b01c380e34071c0733039dc09c20bfe076da1ba10dd486ee5d4004bac0dd20dd606ef01c180e6c070403970e4bc0a9cc7a26388c715a501a27588ef63e861db749cb0f6b0e9a03c803e18162e07c55fd522e990cb8c32e14858f60d17fc1756574821ba10ddc86ec0374837781cee073603973b51947b8a199bd2d266110b6499b24f1a1f080fa2c8e224b1053c64e503efc0f420ebf03c501f801ff407fe24e9213d813dc09ef07b7a1dc1088448da1f9f49d002200770858b83f3d0b10130507b7a136a46dc1001938e840c921505d264e1a177091c4eba60ba4c9c045db493484431251c935a49b324d8126d10fa8853c458382c7c0ed089ef6f7b48e275870400420512388753526a90a7889ef93510400440b9238877d525f908801da2161e37bd1e47261791b3486ce46cfa34380d14068c034a01a781a2eea861e4c07a264713d67a4ca23c980f44c8e2756b490d029e22c5c928e497d24bfa3ee80ed08fbf47d321a000c08053c5eeab260909ec0f5f5d4407a6a225a2c38163e1f52331cc8e286af053c4232827bc92dc0fbf075f81e281ff407fe03e883f3d0b10130507b7a243e498414f10d00495d64b0123880fc80ea6077d01f980f8a494475870bfe04df30a647a7c3ee85c9e444b1f4d495a57278ddd47d3523880fc80ea6077d01f980f8a45ec45ff0181430bcc356436722c1c0d144519034f049c0869c41c40f630a9e07d3b23883f0414f113de0b0f025b42989edc2bbb98602617a0ba4c93045db02edc1e740fb707fb924cc1ff4c8e24d0b0651058b923a03f242e990cb8858d247312485097c0e8e03b903c981d8ec9244567bab583ca2162091ba4b2a92248a9e03a803bd80f240769458b83e9d0b1048dd25db43ba499ba36690d9cc9051b3f3f8917d2a2ff8921a0b0792110400420601e8591c40b171e4f49065bba922f858bc8ff868701a280d180694034f0345dec5414f1889404da247381da91df40fcf44f78617986ac86ce61a721a280d3c49c20a7889ee91090400420611e7c793c16401e4ec8e28f3f0b1f0fab04da919548e291b50bc605e38317c0c650a2a159f1a4e1a7ebd91434601b9095bc14f113def72a147c0fff246701e281d7e07fe07fd03fd9331c853c44f78162220f4b7d9c99523290a920a9623f743ee82002247d0a78c7e623fda1a1091688444022281d681d740e8644f7816207b7092fd46cd234380d2804695c388216deeec14f1911e8f07076da27bc0b1048911dd022ff8121e0b6617482fe3910ec4745239681bb02eac865a465b239dc0dd08dda437721ba41bb60dde0713838980e5c09fb1fd923d598672853988590b4e219742aea4423222d169c432e521d090f05b30ba4176f08b26037602ffa39cc1001123ec86d446f0237c080c486f1c380f60d17fc12fd639691d141b36865a43bb21a2018fc06a6035904e10fd1c2d38865ca4020a78c84044f7815180a7c054103b2320c4196e865c45b30ba417b0686ec05ff04bf50c4a0c4e072b039dc8e5a0d9a46cda1b390cb48cb6468701a200d140c7e063301b941b9e0dc62423219d019ec06624ada05d1865ba1971199eae3c433402e1c8f2520bc0cb8c83105b302c985d20bd83437602ff81cac0e77239681969196cc7328e8d0b4e2197290782c40f72890548b4e219742b1a411a43a91a2e868c06cf84bf416ccf60e0a78c81a4547049c10d3c868a034481b3825fb0f2616cc0b2617482f60d0dd80bfe097ea37ec0e380e56073b91cb41b34865a465b2343818cc0690034a01b180d9408d7640111cc82a7419710a7405390667a24ed0cd0049e33a1053c47ff81d600f040eda44f7816207c4407ea63f7adea58fdc39de8fd686ec06eb85d59fb1c1c70727c054e47ff90fa43d543ffc08ca4779437601bd81bf6071c073b8dea40b1a0fef03fc81d600f04053c465ba19711ffe04401c9f015390a600a6e029d014e41ef68ccf449da19a0093c47b545a702d7875088fde497ea366d0d9c86880345034980d4206a6035901b241b9e069e06e311eb48524100550cc432e048f212394210894650f1083b52230662495b823fc0c8c05c5033ca2cfd0ac21384173922a1c50f417491eac07ac0bbd0400429e217491ffe04be04bf025fc09800746074781dc41dcc0f1f03c901e600f348f3703ce01e781e7c07a1434211a8517fc052123bea13d409ec09ef03c623c5d1d8c897b02202fa2899391d90ab0c2d98163f1dde1bae17f37ec70401432e2ba41088006ec17f88b8a8513e28f7038d01ca41cac091e4247280c48dea082750c12120a0a1414f10b10474944b3029f8150e1270469d234ed1a7c8b66068701a201a2c0d7f06ad01ac81afc474e03c62f62c8d7c56f28e5a065a463f014308e8a1e368e52078c44bd473da39743ee853702d988e5a3a80032d25d58192e2e815c250b66174822c980dd8071c072b039dc8e5a0cb6432d31cc1562e058a7b33065c42a7214e957fc1cd90dd206e80bab3aad84eb11be90a52097a238582d985d2086ec06fd838580e1c0e66073b90fb909c20f17638aa19a02fd095bc8d59217752b7824ed16fc9b360cb88cc6053ba12644b0885be8605085b05b30ba415fe22e2a147b8e1590dd8091e424731bd412bc071a049db0b7111de28ee51610f1763792216c12f40b667bb30401570921210afe51b3412f446d905b30ba410dd80e160387013848dc23faf235ba235d6bdc0a5e02250e3e83cac14f10a60053121f721e350a5c2e125d401756829e234e92b788d0e067f81a500d6c06d80547a235913ae15930c55053c453d825e88d748d3a469da34f92b788d0e0344034581afe0d5a06bf0b61c15be058a03caa1555b9e51add0cd046ac2fd1065c45b302c985d2086ec0394839581cee0ccf6354a1ab11a1c06941af712fa848fa40b1116c049842c502e5c093c95c216ace17612f4052105b311a692ac2843605ab4694899390cb81e5c8b4f1781a216c70ba4bea0800853c42e923ffc0ca206800302119bd097c097e04bf813000e8c0e8f03b883b981e3c0f1f03c901e600f348f3703ce01e781e7c080704bd014f10b1a0ec644f7816202ac84373428c04c9e27641749196ec65c462d0316c197e0660075d03c380baa0baf065d819788cbe0ede54b33a84829e227bc0b11128a8ca8c65842328a589d42414f11db689ef02c4444e8487917d48bf0053c6325a3ab88c9846450ed904657b690fff22f601d608c8c3db41db5053c44f78162027563dca02d5014f11ffe45ee428c02a1c146c45f903fc01fe80eb20f06079b03e5c0fb20fe607bda1ed10f5487ea44d3829b80a5804f904c79185911ee46230813b0ede30fc216c8bfebaca176fbcaa84dd2409d0e1086ec06ed837ec0e020df6130b928f92b3a30d88bfe09ba4813a1c190e1086ec03748376c1bf607100374037d81c9c401a027a2de950b6884640463812188672123210b617565819a1ba9115e0dd687913df98bd90fff03e5117b07cb43ffc0f0045ec0f053ad00244a122108e84d220b10444a76ff453e44bd014f10cb8c5c14523029380a500e9b074f03bbc0ef2079103e21175d169c0b5b18b6a1f2513de05888ad337cf029e216a862da89ef02c4045c87f6ea56747af21460146c0c3603dca269c09e48e1f4388237580dd806ea0bab103b829e315f509ea04f604f78f6f86260456b22ce90b000b1a0e8622d9a1d21f6a41005174cbed444478112008920e87474ba1d290a400440046d21bd10dea86f64374837580dd80e1e039601c341c1ec6ea169c058d03b1046010ec88e8707638e1240a400ed662c522458122e2df64376037ec0e023b7d0bba093ba2c20f6492b3a8478037601c05dbec2a5c2010873a473ba1ba40dd807067095457622b1a236c0e8807782160a16221604221c0e8a074e22b7016341d0ebd9f02c5075582c401634743c2a6e2b5416aa1b94c92e1b844f942846140612b3a52e92984315e160e444a22aea3c3c1f3c3f2f6261455a22ab21741f6a41e101f343dbe5ee5429ba2a9afb55169ceb2e8a9c877222a781634763cf728965515291dec1c995ee512ed9f6aa2d3816b6058d02c50f7440efc0ed65fdba45c80a302e2c88d5053c477d03a980fca0efb03ca03e9c1f9c07c6075381f1412f4435744f79149c264a0b0721582216c0a402fa5628c82d3a1c7c153015361008473ba1bb01bae451d21c7a2d382eacf66e0a788a360bab10db47bb414f1146c0f76432e314010b6a05b6075701e000f300fae07f381fd41fdcc50507e3218108a0cbd9f7bf3058d0ed9437743760395812f405b20ba30b1722141112889f6897a89f507a18891040042e921634889c44eb44bf025fc0980077103cf0201c1e4e8ec6430205591a48d12bc1df407e603b523e9889c48b4e227090bb21a0d132530bc860206cd234380db0435642960263c89ae86ec86e1065c470b01c380e380e7702a7229b80a7004e103d8a333d139e86680613bfd6829e30e7d150e43704376037ec1c2c070e038e03d3d123e852c04c78153914dc0a6f027081ec5127689ce487f845b0093c044a024c222d823541749196e8604224d2177018b40c5b078701754175e0cbb032f03b7952cc0ca646dda36f929528d0e03450219deeb410010a7885d2623da2a7c0aa0055102a901de8101e05d602ec10ec188960a871bd1a15c4890c8b4e21562fa5865bb0dbd1aec8d77434401a281b1c06d4036d0315d23d630ba121e446b61568e1240efcc3704376037ec0e02071c03ba214b088dabb7b0a9d052c1dbeae03a22486f75794c885b05ad8bb7c7594445b076ba4c450d748d774cbfa34380d140d9a88a3053c61c7a2a1c7790bbfb6150035dd32fe8d0e034501b840db43c0818af05d245db8fe203f2416b1bb950cec75342d39f6ac1e281f7e0ebf03ff03fe81f9e897a2218110cc3b8426f92fce07064707224ed0dd20dd6022881c280e1a04e170e50a6e2fef044007ada5e6c826c4c141ede8a6e07ada14b0321c854e5d689756829e21a000f140fbf075f81ff81ff407a107e7a66397b9466ca0cb8852c04c781539874c8a6e053781384127689cf44e72251888188cdf02852ea253f36389e0cb8898f04e72273d128c0cdf02852389d0e2886e906eb01ba01c1c375130830ab60be50fff21e383b6922e4058803da2f8880fd4852103d5213e00a5843e921e7ab7dc1bf6071c073b8dea48034153a0cb88539029d0263c87c03f6361eaa1bb00c304af60cb89756443b01ba11baec339037481bb01c4e0e771c2f0ccf97ba8fd8d127686ec022a01c382754bdd47ec6c01a037601c701ceee48e77bac0ce1c3e13d208ca3a8445a701484097843bd61ddadea51ceeaecc53c10fff05a78fde82203e148587bd9486ef01cb9d44c1bb01bf7006a1ffefea61ffe0b170ff106e90374375187ff81f61162e0fa642d54392865ba32e8c034ea2485325eb6160ef6e20cb8a25e86ef0e77439e21bb01bb60e5b86eb4397425f03a381dce0f2621c30f60d0b641e528728bdb842c42eefa1c7a2c5c5c9eb2f60b640b5b0fc5438b477310e18162e3bee870a3d8345adc38782c318cd8583b83f82c43b7f82002174912fc097f026001e48100f0dce0800853c42400ea2d0a1a8429053d260686eb8dd45ec7c5eb57512b41e0a405e9675081da675081d865bed0db6080098820ba50ba646eb81be81c1e0e2f072d84a0986bebd9042420135817ee117b48fd848c85d32375c1c1e0e5b09412f6410bc884d62079058d0ed5060482250694034f0345e1a34100108040405021c111784eb10d2c84e4eb0e0a788a3607bb229b80a58e6f60a78885b022001da913df0bc60a78afa5442d811000ed489ef7b6d3db843020ebf8200a11e808f047a6184e15e6865888db077790cbd0dd80e7785cb0dd7856942e55b010e77829e30ae90dd8071c072b039dc85de8736439ca1ba41bbc06e806fb90c018610874403bc03bdc0f0a0788077da4bf51b3486ce46cfa34380d14068c034a01a781a2e058a077f30c2513df0b027b7f0b020cb8c2b4452301498149c0e9b85f30672570f11650d29065c5edc10bd5148c0526052701de41f0e0f9f03e32e1e216950ad1080284710239048d89380d7d1d61d0b1c85d607c685cb3ad6856142e947c3c2e5a173a3a6e172d0b91148c42a4856942da484721cb91bbc06ee216d8163485a50ad2828024ee1f3f0ad20cb8865a465b23258859442d347cfaaffa165a14f11f360ecf5882a27bc09f213051ebd42bc0cb9065c44fb8c41557fc1d100ef00ef703c281e201df6c2bf02c68762829e227bc7b94c0d2199e867025970e5b073782e99211c065a5bcb0cb68bab3e148bf9827dd42ec162948643be80f8af23e52121f920b543bea0ea20ef703e101f680ed0ae4f1ee9bdbc86ebbd8f837421bb90dd20dde60510d9a46cfa34380d180d1777f7058a1faf058a0f653d2b174d42940c2f0bf7c2338eb0a1b3486ce46cfa34380d14068c034a01a781a2e119c6be9427a1eb53d895bf981b610db28db6468701a201a2c06aa0356035ec0dc206c006b7826fe0cf48e751c4e87144374837580dd006fc037cb7a582b882c5e134c16a2037c1ba10ddc86e906ef01c180e5cff0a080287b147a7a1f941f8c0fa7075383f38726486ec06fd81c700e520e56073b8402015ec4251211a21a511a1c06a503588366a124c10051a76869e434401a280d4c06b20367061781f9ea866147b8e045406230f21d56823e8104eb0e65ecca19690842048405cb8ba0518fc138407bb214c050f41005123e85d245d3307f430bc0fcf54330a3dc7022a03118790eab411f4082758732f6650cb4842102410135009080b8705cb812780a5c28e11740a31f809bc8f76424c214c00e0c86e903960179117cc05de5447a1798179c068a035101af80d82095b456f82bbd08cc08971afa24e201a1e9355143d0400448fa36691b3686ce46cfa34380d10068a0346035fc1b4c0d26035081a980d6406be06e30345c15be35f460eca1198082a044c0206a1261108c04a8049da14b80a9c8530029d0256d170eb7d60800891f42e9232dd08d4ae0744578108812ae04aa0f958103527080f7644178287915de8be702f3018582ccc303a13ac130420d9a1a516fe60d0e06cd106ed16ccdede162e07e507e303e9c1d4e0fce07e7a1a11eecd064530bcb7ef1bfe236691b3686ce46cfa34380d10068a034601ad81afe0d5a06ab01af81b8c0d1704df8eb0d123e853c465bb063082468adf0533814d00930866242260185816ec15e2831e8b666f673ac342b8905cd5b9410010a78845c061f011a911ac844c044b8dfa1108e042420ba234380d6c06d8031522b980c2c1fd55bab2361d14f4068c06adad87a094091f832e21a1082d6415642da816d80fe807f65e73040145d322a98154e081f05df83e9d0adc871e471f238fd0dd20ddb06ef0381c1bec073803848e04570b2b7bb09bd065c609f82c5c0fca0ea714512a27c50cc2e2a03760e045123c871a039483958406229114241012104304893b4663029dd740c10051d7c3879439b239b91cde8738439ca1ba41bac06ec06ed837780dd006fc039401c701cac070806fb880c409bc98b370230d3a035501ab0093089bf76770400448fa14f1151ec116445b0117008b20498456f810350944082f3f8704004235240b1112ef1ca162e3d3e1ffe405403da2e4c90dd80de706fd81c380e380e77200d1033c1fecb7a91be122d9c1b348d9b43672367d1f8e8d0e034401a280d183dca030001a400d280d67035b01b180d9406a6035901a781a2e10ea046b2235d0f54c0e64298159282002247d0a78865c47ff82a3d0a5204a002a724291089c8a6e029d011600954041a07bda333d09a20668050ba295d13fe674e1ffe06510302061790c040fc746cd2366d0d9c85b002d7034380d10068a07ef21a400d280d67035b0369c0db00dbb0372834980d6a0dcf034f03718815c04de44df2a5a009a8e7860e0c8e0e438421ba41bac0ddb037401c440e280e6706fb01005123e853c465ba19711ffe07aa44c7814b080f08530053d0153981068490024f1021c0cc48674033c0333d0c548cde0337030b909d4850a42b898b0865ba32e80c682d0d0a6d0400448fa32dd2148ae0104ab8198908d488d65ed0010542274247d0a788a8f602fa12a00920093b423c101b4246432dd18deff0e08028ba6427f0263c44ae8a574285227ed0cd0063e42f70121009d488a7104f091f429e232dd21488a560250019895c0e8640061d8171033cc10011ffe09d61f5f83f1d16ce05ae07fb2dee91fbc8bff1bf78dfcc1b348d9b43672dff11a1c0688034501ad81b7606e50353035681aac0dc603d5226fc63088706470721ba41bac070a038881c340e2804e120120ff7d108e04d2450b0321c13f60ca74633239d829e232dd14f40a67029a042910cc485ba031a0ced066dc25bc097424ee0a788fff1fda03fd90d0006040c2f23f1d1b348d9b43672367d1a1c0688034501a300d2806b606ad01a781aac0dc6068b849c07faa07b45bfe21ea9137e04fa1fee01239123cbfec1fefa299c0a6210a447bda1278120c093b50f98a4206fdc100113360847026f210350e0c8414020a81ba408d4bdaf445b01278852440b12ad208b6214906f846fb21ba41bb6072c038438828905062a827c8ff34123c86f846fb21ba41bb606e875530fff03d5211e0131e09be438321c210dd20ddb06fb25568c3837b29fdb0ba685d323ffc708aa9221fdb83f1d75123dac437481c19fdb416a9dbfca5a0308426fa0a443fa87f590ba6432e2e16dd49c4e0829e442910898b81e1ffe3fa914333dd8827d07aa854d8dea50e748e76473ba39e90dd20dd60376037780df0070603820375c1cb60dfe0247224796f4c04015fb1885e120cce1f20a78bb895d653c6e9fc1a3f9c7f108684027c8bfc5ba3414f11ff4a962034001811472c1749196ebf65462d018b80fea0b261fbc81ff952ccf74a0d0804f917f88a3dc7ec6ae2a0247224790dd808e610438a4380b1407ec5ecca15547c54049e05972a3c17124f7287bf2fd8a09f2e14e164c3f3443420ee0917fc12fd5ef9036690d9c8d9f468701a280d180690034a01b180d94069e068b849c021d408d7427c8e14d5fe2289f17150a3dc0dd8048e448f2eab40e520e56065b231980b1404015486080c47b328827424f08609089c866826473f32430219b29ec1af66c09f2be967b94058a1fb53f27431603c3c1f760ff709828f6e8200217491ffe3edb454f815400aa2055203bd03eb80fb087da07dd0203c0bb00f5f5f7ba2ff80c080fbf43420f7c87df48d0e035d035fc520c0ad75f7f8fbe10a788a7e0938223381a768d3e4344034581ab40d57227f0c4602c501f516f4688cf15df0d3a093801629bd1c32dd7dc886841f0a0a41815ac86ba46bb235dd32fe8d0e034401a280c3c06e106c701b680cc491eb2227053c47dfa1a000b54053c565ea28d85c5eb663649b3ebf5f610fb4d7d9e878003c5218100b54f60e1ede8f6703020a86dec1c1749196e92eb1f6321768183c0c1f07fd21810984c4e650fea07fe5f60bdd283423eba9ecd8fa194b343ffc1fde07f903c104c143da41001123e8fff1f43211b811bc08df023801e000f048f07078702018080c04911f540b7b17c28a40217fc12fd5ef9036691b3686ce5480034380d10068a036301b281b0c06c9036601af87d0e8555059723198196c8736439c21ce50dd20ddb06ef01dd10dd0072c0384037dc09f4a3f67beaf7be080085d2465baf87d17fc3e0d1f092f7c87bf0be4c460f0307c0c200611148481ed50aaa3e5d08750f9991a1c0d3a1edfa1a550d2c8688034501b001aee0aef456ba225c99241a500d740d7f084a02b5d15deb65f02b08225c876c247d0a7886864687a1a251a1c06880345035fc0db00d5a034f0d97c26668498453f822d82774247d0ba48cb75ee52316818b6062e03db2a4380aaa3e2f43432343d0d128d0e034401a280d2806c6036481a780b28927002dc8d7b9212c856a059f2255859d4f8a821a08d3a468701b19f13c1a550d100d8e0597223980f58891e427d286687ff83fbc0ff2f72a1ffe3e191f0b03fbc0ff2116f0f690fe703fa845bc7b3cf60d5232bdf25491108e87ff8f8281fde07f9098207b487f381fd426083d9e7c083e03468ba1a301b3e3b0925fb058a1fad058a03d921fb025fa8d9a4367234380d140694034f10d082c507e987b321fc01fbe4c120ba48cb743080ade94f00a4885c98ba661dfe87755ef521579afb443407a341001123e8cb747ff811b811bc047002488249c1dfea900168e215a099d43ad81d7e868417820bfc451ee2e2a6f4b06867b3b052004fbafa59ede900883023d839ee6218106740bdba1ee53dbb83c501dc17b3e92fd46cd21b391b3e8d0e034501a300d28069e068b843a9d50c16343b74b7dc73bc216dbdec4f743b843bfd0b521e2a0eb40eba5ebb07c51e47876a82d53a8485abbaa0874301da9520ef60e080286e8037e2d1e837401bf00e583a891c4421c211bb60df6024722479410ee1160c80b8c60c2cf616791cafdf21d5069e09383af983420f611569c37ec0e380729072b0ae3049dcbf7c2744f23a147c6a92790032de5cf426fa1c1e0e5b0bd6aea2573d41171e38c4e89d50c315d210e0615030b2a6d82dc117d82a62e459e5da19f80a940a9702a602a6c2010868403410341c0e748e76473ba39e90dd20dd60376037780df00706038601cc40e080e1f06eb8396c1bfc0b077acd08860f2905d2465baf4e918b40c5b065f819801e1c0f3f03ef01754175e0cbb032f01ff9194c8dbb46df236fd1a1c068a068b01a181a7406d6034b01b680d783d46076f2ea100b201f9a0a7889ef09380b2a0769e87e6442d8ea24123cb888026f24199c3fc1001123ebd2942370237811be0470049701dc81dec0f07040301018092217565bd904c80264ad04829e21749196ebd10460f0307c0cc20f3a07db83fe9189e86da4345036f87a26846504f78ee800fc8ad1714f00947965543b6d750805900fc9053c5e7c213d813de3cf61e7e8f41174b60ec703b2a1d912eacd2320f62879403b523d3d2fe6346a458fb15985678f3e51d8eb84625e5375179e13ceb1e7a21da57508ba0e76f88ec75d420e119bf6c16402f5aba89026f2c5bc3b2cf3a10f200f8676f93ccf1e470f38925da3cdf1d5a9756897682c5c7994aedf1819aeb2877ba12701dfdaef211a1c0d774cbfa36680dc2068a036d0315d781066ca10b63cbe1e628f324162e07946f4b10ea4cf82f29c789c66ca0faa87e042c703e9d21d499f04e403c4e98620dfb425c493420b1a090f1dbc02c1c795e3ca643b901e401e740ec749652c311d5ac3bd81f0c0fb703b4af2a0976c30d832feef2261884b8a7568174a0a788cb75e4fa19841db689ef1dd02685829e2f25109ea09ef0290069690ae23c74442d8221870ba1daa78e01faa1e3c849607562bac3429e2bf7c79068a8e095ba1b850dc88d0e034601a501a7ed7d2196ebac24938234e91a7eae35068701a300db006e4313d085b02900eb0d0ae23c731874afa5858b93258423b7e8861f09db85678f1a1d69c2a1c0a32efe60a78854405470ef19e02c10017894885b042f8219c789a040d434321a251a2e8d0e034501a300db00dc606cf8148070923c470918866d5256e18bb0cf82f138770466ca394a7342123e892e02903ba29c2e87878788c858a1f1d05d2465ba45c8780a3aca176f8c0cd77ba12701dfdaef211a1c0d7646bba65fd602c0d9a036b01b840d10068a0348836381b2c06da02900315d780c3c074bab21ba10dd48dd7437721ba41bac06ec06ef038d81c9e072a039b01cd41cee072e1e04066c961b0108e065b2196918cc2e9402c501ec90f50b0e045f3030fd0bbc8cba02f419d39dfe85d29dc1219382c53aa5829e22a38256e86e146e3234380d14068977f71a9d0cc485de834a01ae9de4410010ba4b7e51819abb7c779086ba46bb235dd1af4997f468701a200d14068c0352836680d4806da03548315d77be8ba702f4826d9084c269a0ba4939143c9040042e9234e91a76869e469fa34380d10068a034601ae80db006b9036701b9015b4bad20997031590bec084e158d0adb5d7e0ada82002247d124c3aa743e2a15c477668d0e03430eb91775a86a84354a1a280d18069606bd0235d08342b6e0d20069406a781ae811aea150089d04005d72210350d5086a9434501a300d2c0d7a27d704fa1ead04fa1eb704005dc6891f82e9232dd183c0c1f078383b6d0c5286d8436d236dd29448d0e034501a3010ce0d3a06bb834bc379a2b6e08dc08de046f811c1d6cc45bc10dc380d09380bfc16fa237dd256f058a1874a13e43d9414f10d00640608a8edea2eacde9608f040fe16fc052e129f053c42e9232dd18b40c5b065f819801e1c0f3f03ef01754175e0cbb032f03b7913de3b3f428c02a1c0a883ae81da18ed3c194c07fe45d3219717666975643742375d0ddc86e90376037780e6c0e77039704238196cba940cb50dbb436f236f91a1c0688034501a181a7406d4034b01b686be8eb6a10b63b3303ff2ea8dbb9cecc110b60b071d9c3ae9829e230f814ce13ba10ce14a90290019500ffcbb0942b88ea8d874c10010a78bae81d74aec65151c1270425a8259c1a748d0e034a01ae80db00adb456d2315d0b1407ec4557015d021da884e08d33b0143432343d0d128d0e034401a280d2806ba036c036b80d3c08d7446b22b6d7610058a0fd9091f5af7011300ae804984314a22dc61fcebe50d140d7702c50e9d03f64100111aebaa211ad0400469381a580d3c06d506d781b6811ac90d01afa030b80c529fcf061fa10355680ea76162e1f9a161e058803f6216383f34100109b889b75d6ea1a590d140d775d410400446bae03c46b430b862bc2018080c04915bd9119c421b0bf7dd61ce124d2d4e1d02e9440f871b41a710d1806e0032aaea7832b41629d53c1a191a2e8d0e034601ae80db00d9f4e2f0b1726070cb757ef8eadd1a1c0694036c0d7d118ae8d3f571a818588dfc34e80dc2ea5e162e1e521a2e99b5580c387b858b816280ed4b85d1dad0736439c21ba41bb6072c0384388883e2ad7887c7413e87520ea4609f41eb20834c2e624e0d7d20a78868074770c863045091f424c222582122846842c3045e865bad7d15dc24be218ee063a5d1504f90f6104f975191103087f845b06be81ea209f43d1a27d08c875a1d25d2174d17d742960263c08a2e1361ffe0acf1d2da16343fcc1ba11bae86ee437481bb01bbc0736073b81cb8211c0cb6568a065a858730298200236ed1a1c06a50358828f8131e052c1d31840202fee8a6e07bfa4d390a1a884f09a3073a473ba1ba40dd8070606eb8396c2fe6d2321ffe3a5342c68fef84fb8243c16cc04401c9eb17d87ff816340ff007fa03ac01d640f040f06079b03e581f2e07d907f30e48813ee053c47ff8110073520ff64340028f80978393e74753829702939d942a50243c1ffe04da1ced28d910a788fff05870bf4470523814451b03ded738a86ec037b038580e1c07101d0e8e7a909c284e044d381184131e38da58db040145d321c191c1c87084374837581bb606e8037801cb01bbe071406fb0e819132c04ca168601791104e8ace0242022fc42d4100173e039fc421081210117e3169442d220bc15762b5a080084014413a105008f43169424621090120c0ad64953015502104100509ac0827423d028390a2412321ffe39dd426b026b873c209be4c1e2ad38139e1eaa08028ba644cb01329bfa43ffc1374898f0f550fff7233053c47ff82c580fd48b0e1c148e051146c0f7b5cdea29b814de39c54376037ec1c2c070e049da1384255e1eaa0de20e5b05d32409d250489960242022fdc2fc2e990c44054e471b21c711c7486e903760376c0dd00716039601cc0204e92825683a26585a18048408aa060d9c9f01485cd2c12395706e1561ffe04da1cccae4610df88dfb437481bb00e0c0e5b0c4eae53d0bc42c580ba48fff03f52e151161c2fdf08d282bd8729a05551caca14c00f54b95e03da2e5e45fa23960456b218580c2a25551536a482854389087436c234381b2e0d9a0d9285de8200214f119fe12b75bbf01b850dc48dc646e3a34380d10068a068b01ae81ab406ce06ab835f815ac89bf056f8109023e0b169430a997898fdac61c62bce14d08c2053a1c5781bb1c4ec3ffc0a9c8e36438e21ba40dd8072c07078e171313a87aa5ca08ba685d323ffc6f52873a473ba1ba40dd80706072d8e171313a87aa59dfa1324135e17921ffe89d20802a8f717150a1985706048e449da1208095c0827422830ed86eb8383c1cb6e222174c865c432d232d90ce22d140667add11174c8bbe02f8813644ddcdea42a7414f11ffe04f5027b01ed10f548a3e1c8b2216c70ba8d9212ec04b812770ba65c7da1524152c0976025c024ed0df88dfa46fdabdd40dd20dd6037601c180e180e1f06eb8396c68d4b88842f6060f10bf80bf608bda271c27942c59c7cc1860274c3ffc0fd4b854442d81184147c0ba65c5821528152e38d8437421ba91bb486ee4374837581bb60dde037a01c181c4e0e1f071301cb811b4b8da44d38135413f638830bc904f144e309ba8200ae3250dd806f606fd838180e2008da444f81144104e893b426a0503d0b0013d2080286f107078e2e011b4889f1c482209d0df88dfa426a01ba41bac09ba43860387c09ccd1aa0cb886f4437aa1ba41bac0e1e038681cc9c434e2810dd086ea46eba1ba41bac06ec037a038d81c3e0dfb046d21144127685391c4997f29c4d214e82b3c06f606fd839dd7a1456750dd806f6038801c702fe488da42a72188409c8279e0802889f02288209d127684d402410a3bd7214137962de26fa68d48cde62b30b6661d73881174d2d07137d09960bd709be8200a12394a3c085709b3068c030e13348c578ffe84fb814840a9c97f570ad0ada57faafa3829709ce85b30ebf85b3078a9c35817491a2e91e3266b05d243432345d1a1c068c036c036ec1b3e0655432b2603c179e472a2530179214b6a3f20ae2e1520a4285e2132c0c770a13060c0290865a82c22e868290a8a084af093b858735de86eb8383c1cb6189d48470c5bc26f498410dd80e0f072db48c82b882c385ebace8208841e521ffe2f5d1c1faab4d0b500b171fbd0fff1c0a236ed1b7eb8290687034580d0c06bc1c1a278783c14e0c10b1a0b1702c5381f87ff81fa90b120b1607e3ab20076d42c5c3e341749196e8dbb46df234380d140d9a037081b685f8e315a55a6381446df21a280db40c5758b503b590efc07e849ff07e1832b218d00c6c963e12f40520091d04190213040d869d21a791a7e8d0e034501a301a9e06d8034481b380dc812b7062b2315d0ba4938f49c91fdc848fa235921280459024c2df302122185e24632e44104f069448b6234381b34617a0d3cb7e921ff065c43c881e640f408b8a233e617a0800840d49a9843888b602359123e9094022c8df30266e10ff6f9d06e14371237191a1c068803450351c1a9e06a6034481b38266ed7ae0d28aece5d9504fa0f4b12314848849882002247d0d9c8d9f434501a300d3c0d17024c24244206c3ffc0f3407d8097e82d9c7e3c10016f5e174a144e13661ffe37b75bd887d887ff8617825fa0ff642d90fcf8bd30ca787dfa1811b9d42a7c0aa0055102a90203c0bb0de920cb88d0603408ccf828f251e851fa4d09b31b7a29bbf87d49bcc8de7c0b14de6a24e08d3a468701ae80ad848be6eee1f5217fc379502c507d48326133c82b88ddfd24e08d3a468701ae8110c0fa6456ba18101f7e9756574821ba10ddc86ec037483778520c8e77039b01cb974ccd98dbbbc32dd1afe86c0468701a200dc206d9221f376f02c6876887dfa1810162ebd0e0a788a3b03022cbd857b0dd49169c05b2029e232dd1f4c8b6605ad83efd0fac868003020dd00597a8ad6435d265fd1a1c1949436401b840ca4066246778b3a829e232dd151e924622c90b176ea1372208030fa65ba5a216c6d0037396d3d374707dfadd0c6d00da7a50cc2e2a147ba4d0832505e487d3210d80c08bbd20b7006341b9e24a302ca418580b7015da0b643e9a15ec3723495ba1b850dc88d0e034601ae81afe0d3f1b3102c5c1f4c8ad742b6218986cbc857645cb82dbc0ba2b6021cad3720245f043c043f882785678da00123e853c465badb306e068694434aa34b91a5e8d0e0344034580d180d3a036b01b840d800d6f06db819890c2c062a4577a15d9187e844c066d123d848fa14f1196e88d6446ba11306dd68d0e069d01b580dc235ee024c230fc0cc48957030b018a90db28db64344034580d800d6f6bf1091f429e21ad80d740d7f036c02b5d6da835ee024c2d9881ebe89571b2f22a3d0c42053a0294815391c6c86e9073f8bcf1483432dd1a768d3f434401a301b5c06e41b008662829e219d06d5208d6446ba1128089807a65b55a34380d6c06ba06bf81b6015aeb65e42540d9891a76868806930117913ac0534030f02a3d0c54852906138ba410dd80e16038710a19b010d8f0bf941a510d2a8696468701a200d140d3a0360035dc6cc4365e15af053c47dfa1a000c082cbd42b6216b059cc87a6435d235dd32fe85c9027d034380d142f434349034e80dac06960bab223596bdc0dd7422f230fd0dd804a8033a2df5829e215100a80367907dfa18100b54d77a196e8af61b2ea1a510d2a8696468701a200d140d3a037081b000dcc0d77056bad9886cca0662430b0d694c21c19d06cbc84fa0f4d091f4254012610898bdda6c7ad5ea11ac88d74225011300f4c84fa032e2ba410dd80dfb070b01c380e380e56073b8d8b90ce80ccf4bf9229786c788d0e035d01b6015aeb63e07afa13840c3c04e94613862a971e217254834247d1a7406c81af7012611ebe84aa02560b8f114dc05c903dd21f590c8c1682123e8cb7432e2d87d1a1c0d3a03708d7b80930866247afa12a00cd0093b57440ccf848fa32dd1afe06d803728d8240cc486e2437221a200d180dae069f8d7b809308c3f0254018a912768c2702970263c275419710cd006161ad28336d199e8b6f55cd06ec5d21053c465ba32e80c2c0576431523368187e89d7151f0576466d0a8f822e030f857dc1001123e88d6446ba225c08984e6a123e9094088708d7826e210010ba488d755cb8abf85c34841905d3898e87ff83c780f8433a01f2d0400429e217491ffe3568454f02a7c0aa0055205dd81d440ef40ef7079301f081f0e0fae03ec23ed81f7604040407817580bb00adb435d235d91aee86bc46bd234380d10068a068b01a300d240d3a035281ac40d9006e1034c01a901b1c0696036d036fc0d5212b71ad1213d409ec09ef07afa1e990ed0897b64950cb7430b019a82bb4247d0a788cb7492ba65fd0c2c07a64331219d0187606780843833bc0cea0f5f459d013e00fac85c902c681da124e008d6446ba11790aea044c0254012a86ade04d11abc214606af80fbf4c1b028ec11dc16560d080b5a04bd0b8c17484b2f4143c0fbf43dd21a1016b4052104bd0cf117484d5b0136eae6c134d053c428c828dc134cced6080085d247ff8d199097c097e04bf813001d1e0771077303c781e3e079203cc01e690f380f3e0403820380bb21327029e216341d8c89ef02900d2550d0834ee1a6aa2a1c14f60f175a8aa14680f1a898f02960d4dd134e351e484fa1bf11bf686e9037601c181cb642826a5a86ec070b01c3809c209ce44e7a1128184e12f811af040145d32375c1c1e0e5b0c4ea4238137684d604d70209d0bc8841c041d031dc8954269c14dc054e471b21c710dd206ec03960383c8504247d12f40b66174821bb01bf6071c0394839581cee3040437421bb90dd20dde039b01cb80aaa108e056da48390cb48cb6435d235dd0c2c0c7e168a034380d142e16057b01e350d2406b1034b0287d11ac84aa08bd091f429e233f8151c12b74370a1b890dc88d0e034401a300d2806ba036c036b81a7e08d7446b22b6d08980574024c218a5116e1094187f0cb75a59025e816cc2e904376037ec0e380729072b039dc608086e8437721ba41bbc0736039701554211c0adb490721969196c86ba4cbfa185818fc2d14068701e350d6206e10286219e0331414f1096c34a503c62d2ad0c2c322b5c2d091f462ba4be00db0923a084a135084eb01554123e8cb7456da45e1241c9199435d265fd0c2c04aa068701a480dc2296708bd053c43d0a1a0012f434834804239dd0dd80dd769090ba644c7845ec137c89ba42f22269c17b4b8ea65343c5e0a7897a55a36228d81e2e878d429605d590dd08dd7437481bb00e180e3606fd838580a9c8a6e053781e3109c2093b424f17298bd2a9f94bcb41005174cb18318d88827829e23ffc674007f803fd01d640f040f06079b03e581f2e07d907f30c3101db4b43f430a8155815b686ba46bb234380d100d7b037081b00256e324e58c0013d409ec0ff643da21ea90978052119d98446108c2cf0a1ffe33b71a080cfec1fecb42b4290825d80970093b437e237ed0dfc86e903760376c0e0c0dd7072d85fcd8b641484681833fa42200d084677aafd1068702b6d0db098560a788fff027b01ed10f54af751a08a1ae91a1c0d3a02308b8d908a2093b4254016e48524c8ad9dd414f119fc0cff02a333ad9a0421ae91a1c0d7b676705d2456da2b695fca33ba42b902b7d1a1c06be436c01a28189e86ce261531806053053c47ff8cf0109ec0546054301ed10f5484bc19f78c1e87fb419710a4233e2434083418199e873a473ba1ba40dd8070606eb8396d877410010ba48cb747ff8c8a91a1c068606cd01b480dc205de59dd235d90d1006c002308cf080af08aee430b01890155c066259d8810350ce8042119d90cefd1ef686ec053717f282250110171b4c8ad9dec375c2fe6bdf20dc212b717e882b6d15b48aae67630fff04fb07aa84c709b686139778857b0adf8322ab938200217490d0c0d9a618f040042e9232dd0cc4afdf0370a37191a1c068a035d01b3815b6b0c815b5091f429e232dd09b4324845230291c0a48052503a703bb80ef0079007c301f281f340f9e024a832f8581689ef19c4a13e83d24174966ae8ba7030a8155866d4097a02900cdf110b610ea598004a28343410010a78b24e456da2a380d748d77468701a280d0c06d6034b01b6811ae88d64314a225c3f9e10360800853c421b012d8649c8adb42a201ae91aee86bc4c6c834380d140d16034301a581a6e040d49a888d7829e2cc45086c04b619a8214600a88cd060800b029435d235dd0d788d0e0345034580d0c0696069b8457d11ae8488444b9250829e2b4ac0f48b319451d814680fa287b84342014b0131e30294200217490d748d77468701a280d0c06c806cb836680db80696036d0177922be88d7462ba2f980894089706138103509d4931d038721f210dd80b5a5c05053c4547a1ad91adc8d0e034501a181aeebece0ba4897a02900cbed10b610ea43432345d1a1c068c035d01b601b3e05de5980031590bec7c6e0a78867e034001f4516ccc3a60a7885d259510cb1d0cfc0680054701f4516cc2e904376037ec0e380729072b039dc608086e8437721ba41bbc0706039b01cb80aaa108e056da1969196c86ba46bb235dd18fc0c66174a0b4501a1c0688034502bd80f9087b8434901ac41b3406d1034b014310bbcb047046b2267c22f41749654832a345b30ba410dd80dfb038e01ca41cac0e77182021ba10ddc86e906ef01cd80e5c0555084702b6d0cb48cb6435d235dd18fc2d14068701a280f7086b106cd01b680a1893680bbd0684192d87d1829e215100f48b2994804239dd0dd80dd70bab159d82e922e9965028b66174821bb01bf6071c039483958608086e8437721ba41bbc0736039701554211c0adb465b21ae91a1c0d9a609b053c432e21f45146c07b842960263c64ca975643742375d0dd206ec03860389c1c6c0dfb070b039dc0a9c8a6e0537814e009c2093b4667a273d08f04ac25e86959d45ad81bb00f90871c0a03015395d3c0a6e0f5d302942e921ae91aee86bc468701a281a2c0d9a036d036fc0bbc91d518ad055624212f43481da4b148044148008805e6e0800891f5900a236c08dc08de046f811c00e8a0772077783bd80f000784078782018080c04910487814f112f40520190c227bc6452885b1862a4add0dc28d0e035d3029829e217495bd88b6605ad81e291dfe855503400c60015ac8560190d017793ccc82220c2a290a24c1053c42e921d8513ee044018be8b7b10f148b5b03400c6001dfe8555056da2b5910de85600346a1a391a1c068806cd036398c0cc31062ae885b18b68c7e113ee4cee08008ad658de26ae829e216340ec4076e076f81db01d0e076907638c7600ee0868018c00c6cc12f4052018f10736d20108e774376056743b2414f109ec053e02a082a18230087645844a40212b3c39de0d08052118ea025e98bec14f1234a8434034321a251a2eafdf468701a280d18054608c021a400d740d7f036c01af81b8c0d9f03b22c6b05eea0adf084fb09e820a810918b4cc6d40bc884d504f322fd826f41324569c13a20a788a3b62cd04d4045f0b90909bc8bf609e9053c42e9232dd234a8430021a01a191a1e8689468babf7d1a1c0688034501a3009ec0690035d035fc0db00d2606c3037181b3e317642ab015a40bbc861c0627a18580ae8057203312bfbd15f485c6117506d8456fa34386bdc263c4df41320113e13aa24c0177a0a78afd145433079834202d985d20a89f17150a3dc6204c28615ac85d2455f017790c2a308e457b8c4f8200ab9b85d341634767c42385a0e62760c2ab0820800886f49a9840d88d2a10d00d0c86895812a34380d140556180701a401afe06be056fb08e83110ad3830cc14f161ac84f5027b015140a8c053e0543025e86298868462930520057b0c5180aaa0adb583c998e85b301005627884120413011c408e4078603c48c3ac3b14100562043131420801044111e044803ae03af81d0e844061db312f42c68edf988b872640b1a076543b221db81d9e0ec7183c2a289513e28f7171502b7d0dd80d7b435f21ca41cac0d0e034501ae80d122fb3608131141889a1100763c11003b4c16340eca876443b703b3c60f08adf46bda1af91a1c068a035d01a245f66c2aa0cb885260527054e832e216d40b6c0eaf03cc83ebc0fe807f603b6217450e548e56437481bb00dd017f3514504014247224794062ba562fe6be6211b4913e514504401433048d97482a3dc5c54c28a0cb8ae3c42e8a33180a742e87170d065c4c39819410a740cf602a7217450a5cae221bae92c56075040042e92bf7c618a92b74370a37191a1c068a035d01b3815b68ada42ab02ab80bbc8562081b2fd160530400429e227bc5fbe10ea185c0bf4460668adb456d22ab8109c10360a788a8e095ba1b850dc88d0e034601a500d740d3f046ba2b690898089722432e904376037ec0e380729072b0c1016054a3de513e06ec039483959820415540ba48cb7456b2c2380bbc856002fb03b5d189e85c905ad018585144866243762f38848fa185420c091184250844d82002bd0d16b60ed742aa82b590848056017d60643914dc076649da24fa1304613466052afc40ba5040042e922e99121e0b66174821bb01bf6071c0394839581cee3040437421bb90dd20dde038301cd80e5c0555084702b6d0cb48cb6435d235d918fc187306330ba501a1c068803b323b5d0d0c06b106cd01b000da230470206ac12c0bbc8be626790400430a8446108322f5e0ba48480050f2266c09a009bb572705de8200a5d585fe22b830247280c568f41ba10ddc86e906ef01cd80e5cbf4e0b143bfa604c9270469d21a791a1c068a035d01b600d9c9c5e10b6055515b7073603972f44976f88d682e921a190d128d17468701a280d1806d806dd837181b3e065557dc05de9446a1850cfac1ae91aee997f468701a281b3406e1036d18bb82e9232dd174e2ffe468701ae80db00dbb032b2319c179e05ea0627a2b6d1876181b234b068608d28bfd51aee86bc4345034580db40dbf5bd30400456da2b690ab24ac616cca19a5d82bf760ba486864687a345d1a1c06880346035fc1b0c0d9f5fa9040042e922b6d15b4855605572fa68cfaa18597ed417495d6e2ea90bbd0cb74344aa449336a868a061b9bff97682e7985af8423974bc1749196e86ba46bba65fd1a1c068a06cd01b840db40c57430a81858c8841ae91aee86bc468701a281a2c0d9a037081b681b7e065557d3a1749196e85f5063f8710c627c1001234a0adb456d21558155c11f8081b040056362b1951b76847622ff2de90bbd0abf5f492b835a070abe20d90abe0bbd2f8a50ac8bdd408c00539046d2be5d0dd80e0f072d8bda97be438180e20071c073b8bda50a9c86e84377213940dd20dde038301cb8c4ec85645eea093b42970114411b488be17be21bb01c2c070e038e015394f1c4aba08028dd707078396c104e84c8313b05b915dd0ba6437e237ed0dd206ec03830396c211c189d426f213249ffc4238a09410055e84853a02a7214b81276846002e6012c911b4ae3e0272118582002247d0a788fff02040102408140887022201114125e0744074703a6c0ea00eae03ac23ad81d76040202028124809282f3744f79d6088472e9995c1ace9832e2333d2fe48a5e029c8b9dc49dc17280a740c9619f71f1a514506745c79053c426d025e85dda2f2c454704add0dc28d0e034a011a8eb04bc105e408b4e1793816c8753428f816cc1d8f4804239dd0dd8159d0e932eef4567828f80a78aef30eb02bc1920108684039d239dd1cf4a9e0075fa1ba40dd80dde03ab216a40df00dfe128f01d31146c14cb0a5f149795c18bc0d680c13e83a4c100551ee2e2a144f8ba4150cc2b8303760123912768729072b01208104e858a40632b835a031d6048afa10d816acbb7e162e3a9a3f3414f210b62ed5065ba11001d0c9117434a24be11a1c06e102c501d510c2c2e1f0cc50694434b234bd25f08d0e034501a301b340d7706db9a8b895ba1b851a1c0694088b9d60830e02af857dc34380dc24ade0dd80dd75d590694434b234bd1a1c068a0346036680d500db7273105d2575d8315d241c86da45eb125f82e9217a00bd213d615b705d25759a17d817dc450e0ba48c564cbf81b6915b4868a02fc91538200a10e410f4209e08008d9a46cfa34380d180d4f035d0345c136e8ada50a8133f82e92434c0bbc8c5642b0114f832d2ba5065b419695d1c32da08f2b47a174c865c464b019316884375c2eaca28a174c865c463b018e40bc8864a199f053a0297054e862ba31590c2c981e0ed285901f4f065c544f8153914be0ccf439d2b8a073bcb43026f417790c2a44620802845113082236909905ea2196e8c3b0677822ec4adc135009aab422123e853c465ba21b80ad886ba46bb235dd1af4997f468701a200d14068c033a834e80d6206b4034b035b80d520498493802359151e84dc42550295d13fcb7e627201da20c2a098717af0736439ca1ba41bbc06e8037e037dd0954a78080441bb9254e1792174c8e0f072d861084dd48564113e236a5bea85392fe50712038a827ec507c1050206c856446d434e95c208d0e030a974c861da8fb83762df583bb01ee822de3dda0f5084f80f6506fc46fda1ba40dd80706039b2e208343034e821d41270567f0e5b50bb0d2f49aea1a30186e0db718ad04004fee24e882848269a080085d244bf025fcbf44a1985bdc123a0ba48d3a434f234380d1406d8036718bd861b819112acc100111ae846a4211045e881f854e864d9fa182002247d0a788a7e029a812610888044508d5053c4533050d83760375cbab419711bf60e56073b824ed252017460dd21cda120c11523ea9053c56f1227bcf1841749196e8655432b22f3c30348675189f090f02e922e995b82867e054d81a1020109fbc43c521ce91ceea9e005d3817940dd206ec077fa1be00e0c0dd7072d87ea4123c85e44e03a7e9424041066032aa13793c0806091df52d8c16df0b66c3c547ea95b742d98095bad9982aa814f10ba4ad2d0fde2ae0c50cc0cff095ba12390dc286e246e3234380d10068a036301b280d6406c9036707c010bbc8c660f9f0427412768906048381dd93e583bfe0a78868016969fbc82e921b850dc48dc6468701a200d1406ba035901b3815ac9f3e0bbd05e505838b5585aba2d853f550c3e022e09de96be22abc0a78ad7d03c5228d80eecad2d3c3b090f5af3090f05578b4b13c3c8615062ba1b610db28d0e0344035ec0d800af6056f815d916de0774427d04428570605d142e6024ed0df88dfb437481bb00df0070606eb8396d47ec216c5a4086da4345035dc110c2d221df5053c434002a38256e878a4370a371d121e0d0e068b01a400d2806ba06bf81b181afc2d40442d8221808800efa483907618fd522abc5a7486ec089823198597437ec1cac1e1e430a82bd815be057645b781dd10ba284fa02e60ae0c49dc13e83ba4782c3c541a691a6c8d37468701a281a2c0d9a036d01af138bc2b6d0aac787a18ae86153c3d093b42410827865ba3ffc167c8b3b433b05c88200a21dc10fc209e174c865c464d0325c0bc88638199f11583f470c87194f040145d3226b809ac22190bc90ba642650265851d61792162e0b070200ab3a40f1407d103ff01e841f7e2cef56720b3c0127686fc46fda1ba40dd806f806ebac0f8483ac18829e2ab4c44b684f607b7a5f5c7adc14f10d000b2659450fa642d487d6832e2a7803f9a2cbe437c21be50df486e906eb01bb00df807020392039fc1bcc071c072b024ed120e0b960aa5017450a9c84b242de02de8199e852c047b816340b0408c6057f822b819f68b47432701664c93c420c200c10010ba48cb7454f815400f8407da07d322b5932fe86ba46bba1af11a1c068a068b01b840db40dbf2d9507be49f40fdf829e227bc21a014a9462b27f0861fc10010ba48cb755de0b1f50bb80bba062d0316c0c5c0660075d01f9952cc0ca646dda1b791b7e8d0e0344034580d0c0d8e035e0b2001dbc8b1f03f621554165c8ad6456da1090082c10360a7889ef12b194a982002174958142c7144bf025fc09800746078f03cdc100e15642f4b053c5620213d813deb19a200e26ea196e8656432aa618d0c6a0640240f058d35490c6f032b236ed0dbc8dbf468701a201a2c0686035701ac40d880d9a0358036381a3e06bc05032140513f4ac45162601fa10b220555165d040049812321c105c040d44230211c50f410010804040503ab221bc981410010ba48cb7560f8b06455a62c28454f815400fb40fa643eb22b59297c06ba435e2315d1a1c0d160370836fc0cac8655433497a6956ea16283b1e07e403f0a52f84c280c57430b258f874d01f080f9807c554b20b0355824048e437c21ba40df8070215ea093b8200a241c090a5986123cabbd091d2add4a0681634767414f1150c0a3616020aff558061ee22cb2ae4a207686ec06fd81c700e522bd91277040042e92af8d153e055002a901f68101e0fa643dd216a820769034056b21bb032fe8dfb0703030d81276abd40254029bc0facaba009ea8f5f95e221bb01bf60e06038e01ca41276abd415698896914de054e452d8964d0b14ae22174c890705cb012394a8286f8437481c880e48073402c902d1d17f60aff0259243bd5c6c10051bae06fa048f212394b88aad34242903582002247d0a788816040b811b811bc0470024b024b81e0e0f0e04030101809220927077d216a8574a8a86051b07ab13c3a1dda0a789e0b427b01dd52fae1dd2134e09ba482c21bb01c2c0710038e013c92302153a08009fdc49d1013389ac413402fd414f10e8c0f1e03d0a1a01574c29bc64fc14e40b98054e42e8a809c32e410054f2889cf420f0455829e21264093c2af7434001518160e2b1355a581e280fa207fe07fd01e841d7e0fbf15b882c5c7e7c2b3c3780aad354f00aa48164c2b5102a7211e0123c86f8437ca1be91bec86e906eb01bb01bb60711038a0399c1cac070805d32ad5556ac8bda434528f10c7d065c4284227ed0a70a876128e094e0252ab4885d3217b017be26fa567804781449891e848f21be50df48dd6037601c001cac1665129f10ea25d908d7446b2225c9cf410050cb8872c472d2396d0e5ca9220374837580dd80dde037c038d80e540736070f81c640e6a0e16037702479091c88ef02520251c104e85d150bba15390908042a067d062b519be058012c7284e027041971129c0a5f095485d187ff83fd908f00a5a048f21be10df286fa46fba1ba41bac06ec06ef01c440e58073a038a01c700e7228570a9d063a199f05d2548227f712744099e026e213142ef4197155b0894704a7014b814be091e437c21be90dd206ec039d0395855d0333e55ca1e861ffe07aa45cb85d182002174912fc097f026001dc41e6e08072b870f2e03f121f200fe00eff432728fe544a0ab28559a8b17156801fc90b541f8a559c0b4f1f9f05a9278b0fff07fb216a07ef43ffc524429e01521212185524054e555f83fd955622a7252792ab64477824790df486ec072b02c5c0cb8aa1e54d5065c54b00a67d199e8b7f5347065c4477824790df086f946fb21ba41bac0ddb038c01c880e480700072381cf80e100e3e154c829dd19ee0cfa153522c980b24a9ce0cb88fff029d0333d5278aa8d54f32a16838e2a5790dd808ef037d091e87ff8a9c911de091e437c21be50dd20dd6038881c600e440724038001c500b242a7803da23ffc0f5488a713cd094f832e2275814ee8cf7067d02b1c5a34197152c029aa0667aa76d4cfc32dd0cc4920a2fb3053c432e2a935198c053a14b0223bc123c86f8437ca1be90dd20dd6037601c280e1a073202708a93942ee84a605bf09e50543684f602c6846450b543d3e1ffea90e0cb88fff0667aa67d11de091e437d21bb01cac28f1149e0ff6832e212390df086f9437d237d90dd20dd603760376c0e140e1e038c01c880e48073406ef81c000e1a0e47039f01c701cac0708071f015395432aa1f150ea1971198c0cfa10bba169116f6164a0cb88cf714788ccf93050cb783d8a16a87b7c3ffc1fecaa0d5279040145d321971199ea99f42e08253d5318041e24b32a09056381695164c164a0cb88cf70667aa76d11de29e602c90a7ac129e8672056381005174c8b4754f781791193c0bf705fd017f814ee856e441f8160409d404e013cd0ba6455d0108117b615ba0802841e08bd826e9144c327e174c85c114c6015700bc885645341073a500321ba4090a06f8091d040145d32a6dc091c86f8437ca1ba41bac06e8037801c600e440724039a0391c104e856514e002d1d0b24847902e08a6300bc88c9e02ff0a3bc53bca6f014ee8a2602c0885a85d3229b8118e0c9f42ff085a8200a1214090c0827437421ba90dd20dd6038301c640e6a0a7754b40c9f8200a39ed0e7c86e906eb01ba00df2416a0802848502d128fa85fb856e8200a1971530e048e437c21be90dd206ec037401ce81cac08274667aa3c41ffe0ff647ff8a62851e2a4f2233c063c0b3505650593292982c60eda8200a2e990cb88fff024281218104ea006037421ba9199e86e906eb01be00e0c072a073d81c64123c8a77425204b2c1fec85aa07e3aa5a00bc88c1704df22f7c0be2339e09aa417e1876198a0ffc85aa0fcd07d142d507c587fd216a83f24197119eea56e08028e36482f071c8200a1971529a048e437c21be90dd206ec037401c900e38082742a7233e8905c10051ffe04850413a1ba13f9a06e9149da1be00e5405a1048f212900ba20ff642d502b1c7e3c16a87e3c10050cb8a929437481be01c6c048e42a72121419f408274375237693f9a0dd606ed81c941c8c4b32080286e8039101c90104e8592024285a583962396d0e5c86e90376037780df00dfb0377212a94870a42c521229075489845c9486c2d3c3ab44d9c2e941005104e9fea51350b4f0fe10b4f1ecd0b4f0fd10b4f0f91115618af0b4f1fbf06ec20a50b4f1daf0fa645a787d6820024e88081a84c409b90efa45a78eff944a2850923f048e831d050a82e225598413a174522161ba20dd086ee4374837780e0c0736512b0b7f25970d0e0d8d0ace2bf106081475a376d473410051bb407080413a26bc26f437d8afcc1749176c07e44a6d0edb85d322ef851602877431c02dfc516e054e54630196141781fa1439b212390dd806e906fd838580e20071a072b039f80ba2985542c0030bc09c0962a510810f80673a4b681cf6873e473f21ba41bac06ec037e01cd00df2251e1443091e871ba1c711bac06ec039f039bc21f061560cb88cc612b6233dc19ec054e438e238ed0dd80dde037d0395c123c84a40ba30e0f072da88b82a7238d90e3886e9037601cb144641ba10ddc86e906ef01c180e5ca17608f0a19e1bec8df746ed8377942fc35381acc6316511432de1c1e0e6f50bb06894cdaa1a2818766ffe091ca0870ca10401439b21ce50dd20dde037401cd01bee0827424721214090819420854236a0802865c4667a1ce91cec8e774374837580dd806f8039a8375c20a41fa1424727e88328424790df08df646fba1ba41bb60dde039601c200e720ba6484707c7c0cb484de42ff05e4832e2a1490c740ccf467b90e8828424acc4fdc14f11ffe0478048f21be10df286fa46fb21ba41bac06ec06ed81ba00e140711039601ce81bcc0700038681c500e640e67039f01bd80e380e560384015390a6027da45430a0a1146c282907bda29b809c217da0f550b07504f07a14dad053c451b0a018129ea80f140ea3dfd14dc04e10bed07ac82e929f9450168bb6078381ef943260a6e02c501f914fee04e102c805f6822b41ee114dc04e10bed07a4940021ee914dc04e10bed07a6832e22dfc16f60ccf429c027ec950c253d0b1427f113fb8163408ac8b17112d229b8beec1005081c041e094f227ed0a2026ea0800891f45d3211b808e01fbc43bb21794308285e443048787477d410010ba4897e04bf813000e8c0771078f03cdc100e16082b87040042e923ffc4f96897e04bf813000e8c0771078f01e691e6e079e040385e943d0c3ffc4daca78407f781fe40f040f9603ec09e34160e05d2432e23ffc4ca627a30667a19a04b1e8ba709010701d4f58a79a02e1019c00f6887ea4285218d80c2a0987307b0fff04a7a600108940d0e06bd89b740fd484540f550fff033a014e00a741c0747bda1ed1190c099f2763065c429d029b8199e89fb0338050885d3219710c4404e944e7219c89dc413c0270c14f11ffe04f604f781ed10f548eda42288263d308414f1160e273f427b027bc4cbaa6691336815c44e84277204a7a9dd04ed88ece422887a483a4a11447434197116fe0ccf429d013844d9a3d1a174c862204a7a174542ee844a05c3819a04eac065646330339d4eb20f4643b221869254c8bdf026a09ba85d321398185e4966196e8dbb436f236f91a1c06880345035ec0dc206c0036d019894e880c4f461d8615115be055a15df06150312266387afa1da1202c1e9a080085d2539b22a7c0aa0055103e101f681f749b020ba48cb7538c2316818bc0660075d03c381976187f432b2309c1b7686de46df234380d10068a0343034e80d680696138c8253d0f588451134e03b7914ae987e4d1a1eb24e2c9c0e3516315e1d340eee03e609c28129ea17753420195918cc0ce74285213983d24197116fe0b7e0667a14e809c226cd0f49268702e9219714ddc8b7f0667a19d00a740cf70e03a2e9c3f78255512c7a864c0caa97ec46df263341a1c068a4ce505d244a7a85dd0894066812c7a2e9c24041c074c00234381af626dd02c501df843260b170fc30400448fa18544d5c888e056fa63348c3c3ffc0f1407d103ff03fd91f7e0b07136382c5d12dc2e990c440b7f025309a352770273a0a78865c427b027bc1ede8f5b53328770832e29a9c0fa8a6b645bf8333d0ce81877461389a343d34253d42ee844a13572309c19ce8c6613558656862ba2bbd24181b661b7e8d16035e02b58917c163816fc0fa644a7a85dd15ac857a03340615532fe8c66329304004200a9a34129e844a045381144104e8ede4210849c0081a88d7420b020b8ae6c197116fe04a60667a13a50a7413861e0e2193058b87e486dda36f91b7e8d0e0345034580d0c0d9a06a3035b80db406bc058b860c918ae8c5643e2a43a8c8c498151b3406e1036d0439874b419710f6c87ac53328ede832e23d590f6a8edb429d0114495e41749196e8d9a03708373823b6177a4cb0094f48a383b5908a81d920cb88b7f05bf0333d0a741eca0a78865c47ff83fbc0ff2078207cb01f604c7c84f604f781ed10f548eda429d0114411b48ccf44a7a13c00ce413a60ba4865c47ff898891b768dbe468701a281b3406da062ba31594c508ba7030a8701d0fd487aa433a01150199e85c2129f065c47ff8963d21a60668089e87b4832b2195518dc95560a788dbb46df234380d140d3a06b7049c0547c11500b80253e15ce315e3bce07e243f0a52f88a541bd80e1c071c046d2273909e0153a18aca559090f06d88c988cb78c158b3f848fa14f10cb8a5d1424f02c5c0b14058d12e6a896d0ed487e1437601c040e380e56073b89774199e8668052f82dfc4b1e85d1453d828d8170e0581112d27cac08f007b144a7a43fc2414044a024c231594ab208b6286d053c433a02e5c0ba2894e02a7214e044b48a3612c7a1858c3bc305c928c970412768dfb437602c5c0b14225b43f0a97100caaa58f46df218589cfc14f1146c103b44b5053c425402c5c0b14058d112da1da90fc2a5b143340963d146c225a52c0229bc14b645164afc854812d6a1bb12c04247d196e865c473b81d044b268ccf45b782e6c0ce80cfb461b031590db086d9468701a201a740d7b037081b0009308adf0331211300c2c15e20cb88e56073b844c42e8c65dcfd3410050908085704f30a778200a1ba01bdc082742420958853bc1c701cac054e425885d186eb81be8aabc44e84ade86ec037d06298091c895e02a7238dd1c768dd606ef01ca01cae0b860ba3065c438e039dcbf747e85417806ec048f212910bbc315932fe19b50a51243a8997c1005123c848e5043884214ab6042a13cd0401442b890e862b219e525681b620dd062ca174c865c47ff831f80a40201d1291217880c240c26033303ad80ff0a52d07bf289541ff68b660342094ad29c412390df086e9037e01c880e48093b42c902e582d243d5d4a6886ec03871777837d039bc123c8658423c014183138273e4a4c252a42960f57881da1bb00e1c17771eaf05b205b301f950ba0736e47b2854a054b8902528e424794902123a0cb88fff1051893ad0b6c0b6e075701e641fcca346034203fb944aa0f7a5284219080fdc8486024727cb82d2414f10ba48cb742ef27e991b348a87068701a500db0103b462ba31590dd80c27033a81c380cc4861603d4a1fa5131e0b1f02c7013a90ed88fc64225043a846bc1005174c8fff126e21308130c0f364342040210f448e76512a837580f1c8e2e0a2b247b1267240210e748e77473d21ba40dd80dde037c0375c1bfc091e4aaba05282e9232dd1ffe248e07fb289541ef6a4b002ef236691a1c06d8081da315d18ac86ec0613819d41c2c070e0331218580f5487ea44c7813a9139e84540270a40d08b841005174c8cb7432e23ffc17cc0642063f83f790cc484860334012390df086f94374837580dd00716039101c900e58073a038a028bd0bc88ccf433d016910b4c85924216031ec11ee4b220cb88d0603408333d0e748e77437481bb00df0070606eb8396c4900123a4120414a1ffe07aa4200a6275211c62d60ba4865c47ff891480ba0075807fb22d9c1a0c0681065702d781f8e8ccf47ef28dfc0e74873c42ef282b90dd20ddb06cd25018411e06f4038301c301c2e0d0e076d21fa90db00c57461381ea909bc88a60274a236913be13860ba48651112a890fd0bea0bef0321065fc4880900842d902d6c1cec8e7743de237580dd80e2e481b0fff46d7053c42e9232dd0cb88fff02ef27e991b348a87068701a500db00c57462b2309c0cea0662433401858482c07ea43d523ded2b3a898f0376037ec1c0c070e073b813a9199e844a0453011500cf40eda449da11a9120c08af0965100842d9039d91cee8dd60376038b8481a159d1e8f240b424212828517a1358af642e990cb88fff05e38317c0c64066403fd21a101ffca25503e02174047ec864203f8a1218091c926c0a2d05d2465ba17791b348d0e036c040ed18ae8c5643760309c0cea0dfb0387019890c2c0f5a47ed2263c473a84ea4713a1c5108a806e906eb024ed0dd006f92aaf05d245d3232dd0cb88fff11cc22f1c18be06310319019901d7607fa51cd88e99477e05de46cd234380db00c57462b219d40cc4861602c70fda91d9062bc1ffca255032101f010fe28486024721be10dd2072402e485a48200a1cd90e7286e906ef01ba00df80df7048f21239410e23a00fe30fce4e6da62bd1cdc8dd6038a239e8647089643e043d69131e052c141f05b205b30864c7e743ffc465ea34611c7a3a381e6c85b205b306f743ca417491ffe20a311ab01d6046e80ff645b382d781f8e8fde51bf81779415c94061047a37582e923ffc0bea0bef10b88315932fe0ad64a510155446c83b6a0ba48fff112a83ded46c685f505f78190832fe0fde42d7083501f8e8eda456b21554162c1faa0ba48cb7432e23ffc0bbc8d9a468701b6018ac86750331219a046901eaa196e865c42d902d6c16cc225b50c9889541eec87e24320019890cd00f4f429608978acec1749196e8fff075703f990b640b5b05b303f190fdc8fee4320019080cc485de46cd250181a1c076c436c0315d0c2c0b1f0fd3065c47ff88c810b6a05b603cc83f990ba28e564376039bc4644103b1ef5225510a30fee8200a32dd1ffe22dd474703cd9103c22e003c728954401a0662433408c38091c8df646ed81c20979417490cb8a2ec03ca28bdc0bbc9fdb46cd22cd81a1c06d8062b230d825e487064374837b80e740e7f04872333d12bc095f19f705d242fa82fbc42e20c564cbf8528815ac8ec7458f815543cb48b7845ca8c8e0797a241c127698570df91fdb5047816383cb4333d30ae1cea25e49034452d12c485d323ffc4324227303ac03fd94146225507bda8ae0091c86f8437d237d90dd206ec06ed81bf00e2c072c039d01c700e1022ba5161a2f990d342e99452e093b453781459145e854e4503826b8bd543ffc455a3f1e1ffe0906024303f790c84103b4376037ec0e380e77114b893b820021005091c86f8437ca1be90dd20dd6037601ba00df8072c039d0377c0e382277049da8a5d42e2228b4206a23bca0841749196e865c42ef236691a1c06d8052d031590a9c8675029c20378200210050ba48ba647ff82f980bea0bef10b88179132fe0ad6506a010350aa80eda421084a98104e899708410fff0537815390a581eaa0ba48cb75129817791b348d0e036c031590cea0b17112da895444b48cb7432e2864c0cc4866807a7a14b0207686ec038e039dc949c864c7e7c779c7bb42418090882160a58098f141d053c451b1fd08200a2e99196e865c45f30864c441286450647032180cc48fcf43f9219a044568907024288860400c091e4667a1be10df286fa42e501ba41bac06ec037401bf00e580ddf072b0209d127685e442e8a265c157404a60841040145d321971091c86f846fb21ba41bb606e8039201cb00e74070802f22333d182e21a504df2265c413c10050cb889070242887cc400c08274667a1ba11bae85ca037481bb00e540dfb43670cb750c9887701f9e87c150f902479091c8486048301fc90c8806624334087e10dd821f320a5065c46fd81c701cee21b2199f21cb0803040145d321be11bec86e906ed81ba00e58070802f22305c137c84de44cb90178200214f13fb893a2051b8235d136c8419131d0ba6465ba190818fe0662433408685435ca1d210d6048e8200a8704439007bc424202418104e883e047784548bd6c1005410e848506fda209d0dd8083e2f5b065c43742375d0dd206ec071b01ca81bf60e770667a86c80f7885ca048384d282e8c24180a70093b44a3854e85d3224790df08df643748376c0e58070810d185e482e5015942d34305c132c26fa0cb88f7643f121218091c86f8437481c900e740ccf42e5014e00b4c8afe30150acf3bcf0651104f032dd414620f3450b080340cc4866810a60852c424ca16a50aaa860841fe123a080288570241024ed0948094710bba1bb01c1e0e5b084704de832e21c701cac0e7702a7244ec2e8c10010ba485f505f7865fc15ac882f15b50fff076d2858917cc0c8e105a882f042523f7a1ffe1fdb504781fa90f5488a610aaa8564117e236a0de89891437481cb0847410053fd4065a4304082d481ac1001086a0adb441b84dc90a2a1bf11bf686e9037601cd8424a7e860ba48fff109421d61425e05de46cd234380db00c57461381d25424c959d42960263c08f006ec0c4e0273d2fae0e1609c30be60647082d441780756448f2821c24748408424820ff123d06080cb50401508f012390df086e903741035908d22f9841f2a0b5410f05d242ef27f6d1b348b36068701b6018ac8c3610842257812be180a4374838d80e6c054e428286588200a24ed121c88ef06f7a61d0413c83fc123ca053091d06f846fba1ba41bbc072c039c90e882e9217d417de0c8e0cbf883443f1410050ba4a0ae45f3017d417de1fa1462b265fc0dd806f606fd81c700e520e56105a882f0123c848e506828368104e848407bb21d31068c105011de093b448303dd90e98528a1ffe075807e3a43a856d410051ffe20c80413a23bc4182093b44830f7b8200a10a809040484049da1d99128c236a406288ef049da2418163e1d9a174c86f846fba1ba41bbc072c039c9f9e85d321ba10ddc86e906ef01cd80e5c7e7a0ba48cb742ef236691b368d0e034401b601b740c56433a864882e92345d336a868c02fa933487ff88025402a06ec06fd81c701cac0e7703a0880d8123c848e458b81d6104242418ffc41749196ea00d0647019890bbc861609450d9a8200a1214ffd47fe0413c10010802a051103a081dc104e8414047781035127699b544af0257d01e43ffc09080b171ef704004200a1749196e865c47ff880340cc486680667a816c0bbc85f50647066d4081a84140413a1208090a093b47ef21290128e113c0ba304004200a367d0d180d170206a1050104e8482023c093b8200a1084104e88ef049da2418120e095e04af8174940780c56436c234381b3405de45f3080f5401a06440f79200b196f0cb7432e230d80cea0cfb0882066286fba80991bbc0c0f039c865a832e22479091c88f60477824ed12bc095f02a72174519cc2e1a174c86f846fba1ba41bbc072c039c817910c14196a0ba486e146e3234380d1406d80367052c862b42e990dd086ee4374837780e6c072e099f065a832301914fedc19890cd07fde1cde1fa14607865a8200a1ce91cee8e7a437481bb01bbc06f806eb837f8123c848e4413a241c11de24ee174c865c430607fa80cb4865943408333d1cee86ec072d85eb50be2179208028736439c21ce50dd20ddb06ef01ba00e58070806fb8209d313a883e123d13a2136f05d2465ba17793fa88d9a433a97d8822d0afb82e921779191e92191b370c863f4d045a022c8c3f83742375d0dd206ec037c037ec123c848e423c8241c49dc225c5774100110ce0ada456da15f0083411a60800891f47ff811b811bc08df0238012580ee4078003c121e101e1e0806020301244124e1f99058b8efa829e228d820761dda3c8e32de0c840640380f1f340a790485104f0ba6472d839bc0bc8865a45ed06588374872c825b046a82e9232dd3d58078a434207d2c0bbc8d9a46cda1b391a1c0688034501a500d7406c6036c034980d6406c903660373c1b8c0c57462b214843eb81f4c029e232dd3ed48a87053d87abd196e8cef0843830ec0b14059e022f01df921e60ad642c6815d0302c1d86196e9e1e430b0198924140774433a019e019de07754286816780eec9ee51dff0cb745ad03bfd3eaa0662433a833bc2cf47ab865bc2e991c1e0e5b073787c7c211c05e4464d065a833a9eaf85f3014843e320c57436c21b691a1c068a0358835dc16cc1e1e4f8da14f10ba48abb02fc82fbc0ac00eff42e487cc80eec8a1f453d850e864d812180b4c848e439221ba437c4323859f429b8134e10584376038580e20071c0278a153909c0852e081a118385d326275211c05f1196d055515ad11320ba30cb74f5807b8418ac86d8468701aa80d5806c806cb81b841b9c0662433a07bf81dfe8b5a029e23ffc3dfe07764533019140cf28af6171f0fff30231efc3c3d056003220b3e83ba226fc3dda19b1455d815803cf60eff433ca17241936048602980169923f85fca0ba48cb742fc0191019dc09da077fa1dd5090c0a6e024724540bf941749174c8cb7461b0187018740c3702fb02fb80bea196043baa19890dc286e2468701a200d280d26035901b2408bc0b3e077fa172416b41eb7028701dd914dc0c9b0243012390df08df74374837780e58180a439c817910c7019620a788a8702c5016340efc876142ba046a830b1e1e83312335c0cd2165a196e9e454f3327a9c3bda65de0a788cb74543829ec14760a3a0f44a36ed0dbc8dbe46dfa63341a1c06880345034580d2406e1034881a580db40d1f062b26a7518740c370437a11780cc4957b08d50cb74f39219a40ca41e790331230dc18ac86d846870365c1b9c06794f39a3ffc0ac060420ba486e1468701b6018ac85f60cd89e1e82e9232dd194c85f5063f831590db086d9468701a200dc20d8e3ca505d2465ba17791b348d9b4367234380d10068a035d01b180db00dbb03648371818ac9cd14f28032990cea0662466b8596865ba19a40ca40662461d833bc0b3c10f30f0f8ad68e03a32e8edc4174918ae86d8436ca1b691a1c06880345035ec1b2e0d9a0370837380d800d7706df017790a789df3453d8787cf17c16343b0c1749196e8fff056b217d817de0560055f0329915be0b8f033c819890b14066a02bb077e82aa816283bf4785c18ae86d9434403638155e4982184e077442960263c2b3a86ec070b01c380e3809cf42a7229b8270c32dd3be61c07465d076e124041187465ba36ed1b7c8dbf4c66834380d140d16035c01b200db406bc062b22b5919de067502cf0ac682e9232dd174e1977465d061dd0cd20cd7032b21b790d100d8e0b2d053c42e9219713b1e852605270293c0a500e9b03c881f101f3607ce03e801f490a9c8680071b238dd0e3886e906eb01bb00e2c072c03868383c3b6e1dc945d39dae865ba701d19741db8492ea1749184e1989430a82f3c1f1e865643d2a633409d29cc304530ecf8cbb05d2829e22e99146c1d9303dca1791250489ae0242051485d3232dd17cc05e44ec98478c32ee8cba0bf6234381a7418774613818580cd20f8f432b21e951b7e84e9468b022980d780ecf4938043a8322a635a0a788a3603dca494c94141001123e853c42e92736d088804450223022381d1c075003ad03ad81d76040202028124809280ebf434007575174e1d6c062ba1b610db48d0e0345036f83ada8a7b051b048183a921d3222c265de3ac0853c4eb1a2a1c14f60a36023521d313abe1a5232ee861602c5075482c68e86868704818ea4c14f10ba49d450ea3817791b348d9b468701a200db006a606ad0315939a28a7b051b028e80e9884d2027603a5932321d2633120aaf241d053c42e92749c25f00c57436c21b691a1c068a035c01b081b340d1e06bb836f80bbc9d304543828ec1474046a10df0cb749010701d0caa8ad6433a819000cec057e158d053c42e9273a910dc04360e8c817791b348d0e034a01b6008d48c5645439cd1829e217490bd0061405e7873e43a04046a45438701d0cac91bd06dda36f91b7e8d0e0345034580d7006da035e02b59292e2b1a0d288696468701a280d7006e106bb836f8327e2b5a0a788cb74c6685760194c86564543828d808d4994d434a230ec0cec0d0e0361057e8743273990c2a0b1f0ea9053c42e9217791b348d0e034681b6018ac9cd1451d828e8437c14f137ba8fb703f021a0039001cac0e59a7261398672662fd86152080085d243432343d0d128d174a0ea34380d10068a0346010901b7672de0ba490ea442f8219c1a1e8689468ba507529520688034501a300d720dc606cf864fc2ef46a7c0ba48c57490721b611a1c0d9a22c105d245d38729c353c19f5331b1c984e4d21749196e86864344a66d51a1c068a02fa830dc1b760dc6328110ea02c687698cfa8315d0db086d9436d234380d10068a069d01a801af606c406cb836680da406e106e701b001b1c0d96036881b981aee0dbe347b18cd0e32a1870157c197f0cda8315915b486d8436ca6c401a1c0688069d01a801af606c406cb836680da406e106e701b001b1c0d96036881b98d1ec6ff93874141d087501da538920c57436c21b650db48d0e034401a281a7406a006bd81b101b2e0d9a036901b841b9c06c006c7036580da206e606bb9a3d865ba710918760b1f03eaa63100c2c198a32fe0c564de1a2b590db085720687035ec56f410010ba48569055f815783832197f0cda83159081a86d8436ca10581a1c0688069d01a801af606c406cb836680da406e106e701b001b1c0d96036881b980b2205de4d1ea2f3c597410010a788c3b057b87018081a90ea020a81da5380e8a360cac0315d163e06d943eaa1a200d802bbe32d265ce196e86864344a67d51a1c068a0d318371833146fa918761bf842af06fd137dc67d60ba49257456d26624cad41001157e055e0206a6fb80ab0483a0a7899584d49028d8cb9c10010ba4997f0cda8315915b68ada436c22afc1a1c040d46cd015642ef41749196e9bc0460f0307c0c5286d8436d236dd1a1c068a034601a181a740d7706979bcc8de40400820026f1415b69bc44938052890834235e21d4058d1db70400456b220bcc97c10010a7885d2465ba67f10d001a594d4fa6e510dc28dc6468701a280d7406c606d381b601b760689036281b3818ac9b9c02ef265a50bd00bcf051b02b59194c84240cfb019d4081a994d420b14cf82e9232dd174e05f602fa832990cd219b1185d05d24d82a2e9c0b1a1b5a0d98810010ba48cb74db6217d817dc05f5061b819890cd20ca646dda36fd1a1c0d16034301ab80d6206bc0875013f015ac8ec7076f81db80eca8764441786439081a8530053702118143e1d9a0a7885d24cda8315921d406da476383b7c0edc07654345036f836b68bef032aa28d835561d9a3362696a0800891f429e21749196e851c0cbba5fb123c617eb065d019a41a1c13b60a18819591a7406ae0358831590dbc8dbf42fb02fb80bea0688068b01a900d6006bc056b220bc081a84c6042305701304a89fa423a828790a64126218740c56436c21b650db48d0e034401a280d5406ac036a036f8d8f4247d0ba48fff02fc81580306884ac171f05d2465ba26fc362c8669061725fa10bf266c60a7885d24653219590bf00a7b13b50400455f0187032fe0c56456b21b61105e0d0e0c97a35ec873c10010ba49aec0cbf866d418ac86d8436ca1b691a1c0688034501b101b340d8e06df017790bd00bcf056b23299084819f60206a105859741001123e853c42e9232dd1ffe1ac64557818500c2a0bcf0331265240cea0678030f02b59194c842406dda1b791b7c8d0e034401a280d0c0d8e06cb035b8081a841602cc22ddd127c04a20547a28d80b1464de0800853c42e9217791b348d9f468701a300d7406c6068b843a8354e8569021201035082c1aaa0c2a24828146c058d076383b7c0edc076643b2a64643b2432dd0cd20cd70b310ad642aa81634d2d43b1c1dbe076e03b2a5f5c3b24662435246a2a0ba48cb742fb017d4186e0ada433121af10cd20d1606df8ca68370a37191a1c068a035d01b600d9c191818ad05d2465ba69f815b486ba435e265fd1a1c0d1606cd036fc345c177a080085d24d3b215880bec197f0cda847e856dc10010ba485de46cd2367d1a1c068c034a01ae80db00dbb068b82b6d18ac855502ac01035109c058d34bd053c465ba32e82fd88a3632b1053c4a58a2a1c11ac058a1dad05d24cfa8315d0db086d9436d234380d10068a069d01a801af606c406cb836680da406e106e701b001b1c0d96036881b981aee0dbe0d1e82b6d331a4582080085d2465ba686015ac855502ac02abc15bc040d42ef21088108c08470d15230dc0bea0662431a0ca6848fa14f1196e8fff02fd264bc18fe06420331261dd171c06340543829ec0a800cdb44ad816e824c41001123e853c42e9232dd1ffe0569021201035082a04160417047e40bbc85f6055f0158017de0adf02c88195515de05954c12029ec16ee8662424818128ce622abc33d20adb4cf5067c0cc742cdc2c8c1a190d128d0e034501b60cf5c43a910ce06894a5101a28270a315e0c2a66ca0ba486ba46bb235dd1a1c0688034501a181a7406e10348836381b2c0696036d04adc18ae908a030a82f3c331e198e49380235d339e1323089d091f4250824fc2cc41749335a99bf02ef236691b3e8d0e034601ae81a2e198f056da1554cd9410010ba499b342fb0158832fe19b50206a1560331e2b6e0d0c99830d1319b102c50fdb830b0155415ac996032ff053c42e92665d19fe12b74370a37191a1c068a035d01b600d1206ce0314a17790bec1960456d2155421d40fdb458f877082e92315d0db08d0e0343036680bbc998d4875016343b84100124ae920e42b111fa82e9218500bd00bcf056da6524cbfc34380d1406d806e31979835d235dd1a1c068a037081b68256e315a082a2bbe23a662020bbc98540bec0d9a82e9232dd0cc497ec468703668303405de432b2458c845417490dc28dc6468701a280db00dbb0367046c062bc1749196e85f6061b82b5925dc198a0bbc91650d7505d2465ba65340bbc8d9b436721a200d140dba06e301924ca0417490c280bcf090e8ca6865ba1ae90d788d0e068b01b841b7e0662433a8ca688d38ca682e9232dd174e061405e782b190cc48640194d0fda03cb03f5c0f5087b24c8c8f77830e030ecc8d4100118ac86d8468701a180d84040d42110afb8200a2e99123c86f8437ca1ba41bac06e803960377c104e85e444cd04208c6206628537190e82e922b6d26162b6a08008adb4c862106825b8366a0bbc8c370cc5052c04c797be82002174915b68ada4837810680bbc88d742fb034bd2430315a31ac88670c7da34381a74127031ef06ba036c05fb020de62020ba48cb746cd0639c15b68d77435e21a281a2c06da06df831590caa8656433a817d4c0d410010ba49202020d0177911ae86964697a1a280d180d7706db82b690bec315a080091784212919982e9232dd295214a2032b2315d18ac866905e7985486dda36f91a1c068a06cd01b840db418bb18ad04d1143d05d24370a37191a1c068a036c01b388a5c1779186e315a0ba48cb7461d818700cc4908a0bbd04de42640215c413c1bf02aae24ee10761156174c98a00cb90ba6432e232d90cb08bf70318033d8328410051bae06fa0247224790904420218be06300cb118920cc5108e137d070c4386a1ba41bac06fc037c838dc127693d8091d0478129f061618af040145d321bd10dec86e9037601ba00e580e0f026f226f9099204c802f2226bc413c2a7c0aa02b5a30a8315a0a7885d2465ba316818b607fe432a21a008ff414f10d00143118af0dd60dd5065c45370325cbf7c10010a78852a031a81959194e860503010321c13f415c04280a20d82634174930bc0656432aa31b88b1417490c040bff0bbd0400448fa1114088c13ba0dd2070625e50a5f300505d2465ba61240cc486e146e3234380d140dbb0367052c832ac1749196e8c37033a81779306619560b70336e09921792080289be426f2107880bc4a2465bc2e990c4405e44306a1cb10dd2397e0a78851c0cab12c0196f11591b35091f465ba3ffc0a480926024a825b89d44247d0a788fff02e4212a412b42a3e0c6a281a0c682cba22b21a960d34869c468701a30303486e030030a57151f12dd0cc505d2465ba36680dc2601e1ffe046a462381618171e19e616ee165a157c2e3e0ba48cb743348319c296418a20cb8873a073f97a788d005de829e229980c8210682cd50b7f19cf06410cab0cb7436c036ec0cac86554633019d419ce8c270c51054e4bdf238d9207c111a0803065c438e039dc2f30153a199e8a760a9d1766196f0cb74336033588ffc5f7065bc1bf11bf686fe437481bb01bb6070603860396c1c2e04e12fb506ac037095b58bd48ba68370a480c62b42e990cb8852c04c785ef90a72053a0537024ed0df88dfb46ff21ba40dd80dde03830389c0e240e5b073d045ec13f60ccf42f2231e8507c2e990a9c924f071b21c710dd206ec038881cb01c1e09ba48bd826f9134e05e444fd82f68507c2e991c1e0e5b24ad1254137d098f27b708be104f0cfb199f06400cc517620bca85e5d0a7884f5027b027bc0f188f174763256750a5806ec202d0a5e199f13270af695c38b7282c1c087c04400bab21ba11bae86e9037601bc80e180e360395037ec1c2c0e77049da40202aa4177645ad83cb9297c0c57461384c9c2ee804e1078ba14b0131e273e264e1772429c8119094b4197109c21553078ba153909620a7602e8a333d0b7c0672022a84e9836c036ec18ae86690cad0499024f05d35152e1008439d239dd0dd206ec037c0375c2ea68401421f021d8413c100508f0048c4afd8209d27883c5e264e5d2e0db0315e0a78972403c6213d82b86885b0b9fa16c81e4e8b0709172155497d42c1c0802865c421f0110010ec0ec64413a1ba11bae86e9037601c301c6c072a070b039dc09c2172902a72253814be4b7a123e853002a4056302af412620802853c4b7585bf82e0e16aa024721be10df286fa4374837580dd806e8038681bd8160e168944f783c5d1d8c852e0228823690a9c84f0045f027390990209e16b60f2e4b06811e0091886fa437601c702d6c153a2de68b5b0797258340802843e043b0209d0dd086e9071b128d8200a10f810ec0827437421ba40df00478091b08fa0afd85b19122c16e5058396e2829e227bc08803b1a0802865c421f0209d0dd086ea46eba1ba41bac06ec071b01ca81bde0e1f070b039dc2d9e853a088216a4832e21539129c0a5f029716b1862ba19590caa8675234f16b545ad812281e5c960d0583859210a7889ef078ba3b190a5c045102a7238dd173c4ede0a5c3c5e160e053c4b4b227bcab0c1380199e966502e8a19f0121c89a709e50e36438e21ba40dd806e8037d1600865ba14c014dc078d4b352285d1a1c06b2436c036ec0d100c56432aa1b888e04197108f00a5a048f21be10df286fa4374837580dd8073a039f01c70b3ec1971091c86f8437ca1be90dd20dd6037601ce80e7c071c052d015392cf4853a2209065c42a7214c00a740a6e0667a1e3516fe166a468701b601b760c57432b2309c18cc339e196e86b10370814310c82198a0cb8894e052f84ab42e8c24ed0df88dfb437481bb00df00dd7081a891e829e228d80f1a89a7082c229b8206806ec06fd838580e20071c049da1539120c11834231126a829e22d6c0ba005ce05cf03cb92c2c163d451b01e3514dc537e297c0c56461b058340cb895db049da1bf11bf48dfb437f237f90dd20dd603760376c1bbc0e3606f78387c0e800e17073d015392c38052c052d857b109c00ccf4487213c9144e33ee0802854e42960138013ce885609e504780b0405828091886fa437601c7014b4054e4298029b82a561e3611f415fb2c0f0a5a2bef0a5a0b02058042a7414c014dc15da0f1b12e11e2f04014247224792bf608ef104f053c424215e4823c091e8463885a829e228d80f1a8a6e02a721c710dd806fa081da16c8ae4c57a0af0410051bae06fa09f488278804239e91bbc0dfe2b83078d4242828d82bbe3cba2b50577611f404842a9d0dfb049da14e4a6fc4fa122b0285e196e855e056b21ae91aee8d0e034501b840db40662461d8c56832b214090dbc86880d61053c451b01e3508f012824242048c83c622c1cad9c557c49dc14f10a38063502950500865ba34ed1a7e86880346035680dc815a60cc50b6f19b7091f4ab5856442b4886d84687034e80930849e049da37ed0dd8159d1e2f053c430f10f5862ba421c1e2e959b049da37ed0dd8052c04c79027848fa32dd093c0498469fa1a300dc80662430b12fa8296054e848fa14f109200a670ab0a14f1196e88b604b3813b10d588d5a468701a200d200694036c01b8808d48c574843819890c2c113a196e8d3a469fa34380d1806d803720315d210e0c270331218581e2e8795422a04e9824c85594ab1c14f1196e8a8f49d509da858b816a8793c557c2ac0058d1d8d04652a7d1008439d239dd0dd206ec037c0375c0ba00401424722479090440d60a583c5e11f40907048303cb90f1a93e84643845602874197112bc0a76024721be10df486e9037601ce81cac0ccf45bd05d1829e22c982a22853002a4029bc0960095e025881e35146c1516062b2315d186c0c27078ba54a01e5c93e8464384d246ddc2d6c091c86f8437ca16280dd20dd6038501c440e40072103868138413f605700583213a50acc4a7a0db094314687018780d58276a29e086d8436d234380d1406ac06df053f01e5c8b5b05cb0241c091c86f8437481c080e44072402592164815fe2d1e0a7894be49f4029ec0f1a902c4483022bc1e2e898f02960448894b4315d184e0f174296015391c6c8e374374837580e140de603868138409d289cf42660162822ac3c5d131e052c02a7244cc813c32dd0cc2075a0783849910db494a243450219c0ab00d7715b705d2459723299155e458a297c0c56462ba421c29628dbb4687036680dc243820ba48640061b846bc65341b692862868a032012a882e9232dd280c142a0331218d021140ca642fa85de82e9232dd0caa8656433a817d40c680bcf28bf040046dda36f91b7e8d0e0345034589f9410010db086da46dba34380d14068c0343034e81aee0d2f27dd053c42e9232dd1ffe0c56462ba51a519740c37033c019d40caa8dbb436f236f91b7e8d0e034401a281a2c06a5035701ac41b3406980358036381b2c0696035e013440bbc846a455782f3c0bd2061502a102b5916ee059842ca223b90b380500450f09fa82e9232dd28ba8d0e06dd819550cac8642031a018d80cc4910d0bbd053c42e9232dd1ffe069903640365c1b3406e10331219b00c68108a032b217790dbc8dbe46dfa2fb80bec061c02fa81a200d140d1602e401a900d600696035e02ce9167e84c6023522b59164e0481453f028189da414f11b6e9431434602a1ca08c32dd0db086da468701a280dc20dbe247d06e146e3234380d1406ba03449400821308d6836c21b691a1c068a0343035dca00417490d0c8d17468701a300d7406d806cf82b5918ae85e80bbd04d409bd0d2f08d50421104f0482023104b282e924f940caa86564321018d80bbc8d9a46cfa34380d1806ba068b843a8988c13542f2436ed1b7c8dbf468701a281a2c068606cd01b840db406bc0875132e8343034e80d2c06bc0206a43a824e00ada442708d6823d048c829e228d8190e19561b768dbf4687034580d0c0d9a035e043a898141da90b523b5e22f609be49eb89cf84af054e82f605e488a084dc87ff82b590d748d77468701a280d3206c806cb81b68235c108702e402ced16748c87090305a80fc5073a473d21ba41bbc06f806ff837f8127688a704778253d173e247a17be186623d8253e0800843526a9053c43400321c0caa8dbb468701ab80d6204fc0a19060422df061e052b0662848fa14f1196e8a4703e8a1a00547c100110bc0866081b114918af0400448fa1a181a7412f9081b12fd22df05d2499b8137125f08c5644dba17a417dc177a0b103e9a1a74869e468701a281a9e06ce099b84dc82e924ded0be84dda1b8c4ade0ba485f409a306944697234381a2c06e106b784adc547c1001081a84d14687a1a20353410010ba4840d43432343d0d128d0e034401a280db006a606e301345256e0bee18ad06864344a345d1a1c068a034601b601b8c0d9f095b914b82e921a5125f08d0e030a91718206a13710832235e0d101aca086210360d0c8d0e0d1b041809130d0e069d049882e9232dd18b60c5e0a1904a4127711570a190400429e211f811f6040d4876a1a1909680d0e24770429081b0c0f030505e4863b85e4827d076482caa2cb90cd42dde0ba486012593068c06cf85de82e9232dd183c0c1f0c55055815b705d2497e84adc15b68ada462ba17a097f413e878bc13e43d8c13e87a7c1584206c10011ffe0897020d0106016ee16620a7885d247ff823f80ac2045a0244217200a880b3f462b217d43244100115b68ada4981215600ac241ae0bd005f60bbd10ff0881818a5242e434222de92eb25fb058a0fc305d2456da2b69155e05600bbd05d24603018002ef416283cac116024c41a511a5e8d0e034601b841b6e4b1a08028ba64260813084dd4475035d416283eac22dc46b436690d9c8d9f468701a280d180694034f0345c86842c5c7d3c10051c6c92d31c6f11480ba310eb1b8d0d0e034a08d7832e21ba11bae86e90376039ec1cee491e0dd20dd6037401c00104e847c0453894f82c90b4682e485d182c50796860385de8413a266828544adc62bc1bb073bc11e0123c92bb487186f9835601b842054198a1cee333e2520253e08028ba6426082618507414f1196e8cfe21a90d0e1b9d065842888508855f840d866f850a82288263c4e741728667c2479091c8478251d0cf6199f0dbe0cab0dde0e5d0401437401bf0104e889e12770a0e42842265831f410050dd407140413a10781076283a09b00ace10b50dfb07030453049dc15390a70333e2358329a16fe333e0918890612770a5a0a9d0d8f434506c189018c5785eba1b410da28d0e034401b840db2468a08028ba643110375c0df40e0f038a81cc0104e84ca023d026f922f609ba4246218350a240bda0a13091f429e212d412ce12620df086e90e2d0401481a01239137486f8426510e282e9232dd183c0c1f0c510636165d04dc434506a8862ba1b690d140dbe230f117b0bc90b170f8b114f18af09be48bd8305c2f241358132c26ea0c121792084a10361c4e87144374837580df8073a071b8427c8f2c339c667c247d0a7886e14372234380d1806b6069f923d88d58656824c2299c547c1a688d34247d0db48db7434501a301a6c0d2f0244a24fc46bc100122061036162e3e9a0ba48cb7456da48390d748d77435e230781a1c068a068b01b840db40dbf08438469c32b44750331432dd0cc48649437121a206dd41a306dbc45f06dbc3ffc0b1a058c1f8f0fff0753216403ac42c380c2a0adb48a70c57834406c082b305a6865ba187821a6910d0cc506ac06cd0434c2774343836c417490bd405e8032b2458c62bc132821041bb03934141051741560206c18d85ebc10010ba4856202140177909108d9a4687069a82e92177921a605f913b50dd60e010669066b8594849da209d1bf686ec1baf10080a9d06790cc50cb7434321a251a1c068a06dd847651b8c46aa0cc48c7f0cf305d2436c036ec0c5085f50cab0d0e0dc30cb7436c21b691a1c068a0370836f80cc48c7f0cab0cb7434321a251a1c068a036c036ec1b8c0628432aa19d4331419890d181b920a788534030f0174909dc86ac46ad234380d1006d806dd8366c0c50865645e785de861f0161462b418d82ef418d0331419550cac8c7f03348662847384898200210c0086810360c50861e0cc50c670cc5068a0d9d0ba645ef11868200210b8086410360a7884b602c4010d809108adb469ba345835e43efc1d7e07fe03d081f441ff4078a07e7a1dc122e43dbe0c6c195a0be0339e104e885709e309ba4278a1388270445d029e434380d0c10360c68336e0d1834be174c89be42fe09ba82c4010d822be915b15b704f604f7876582c4116f86cd05de84d389ba885b0431821a086944697a34380d180d9a0370836dc87a434386cd414d0331445246df419082ef418d032b42abc2ef414f1096c043602c408d686bba1a2834b434386ddc36ed1a1c1ac60db286881b1d0bf7145f06a8136f06ec06fd893b837606fa856d21b690d1435de0b9812ca0bbc861518af068a0db50b97199f0451022907a8837601c702a742b69136e8d7a434606a984df84ee837606f6829d0ccf867d054e867d0ccf832e22e6809620ccf42a721ce90dd238da0dd81c720dd8395a1734333e174c8e5b0737817910cb08bf7196d050a4713a1c550dd206ec038501c3809c2273a0dd8409e0800891f429e210350930884e04b388d6821d021ec413c1558577c1001123e844402228469829e232dd210e10d418af10870cc5044c093106ce43450dc68374872a8200a1ca920fe86e9043b010f8870c19a0667c1749196e8686487d90c682e9232dd1a7490b6468703078183e40f6174c85ec02f70cb6829a09da884390e082e921779158c90841b370907053b04b282002401448fc1a28344c100110be41b6211c196a0ae42b7a08008409075d10e086eb0714837481ba0413c1749196e90da460f8434d2114198a0a7885d2465ba18a518ac8c1e067f866282e9232dd183e42960800891f429e242e8081a8459042f82359212804b50931053c42e9232dd0d0c8689468ba34380d14068c036c037181b3e42aa123e886708488425024c414f10ba48cb7469d21a791a7e8d0e034501a300db006ce03720421c0cc48cff0845031591874177a123e8fff07cb0498827084e9884709bb825c825dc49dc1bf11bf686e9037601cd81cb6108e196d091f48458cb7829e2259c116c235a0a7884b5044b08d785d3230580c1017920cc012620a788cff030a0c57829e233f80c3c315a0d101ae6091c891e4242823d8413c2e990e548e56437481bb00dd0072c037d0383c0bc8891e43040419826f42b6d11ae8556089d086702ac8adb8433840d82ef210351b3e868c1a2f0d0e06dd86558200a2e99135e05fc0413a20f84df418542bb4182426f41ba40dd806e8037d0209d090a123a080286fa070784149123c883e1375040146eb81be8104e8484091d052c04c78409d0dd80dfb070b01c380e380e77027084020139c854e4228829bc49dc1ba437441b60314c2f6c4dd410051bae06fa0247224790908047a104f0706438421ba41bb606fc06fb024ed120c123a0a7884f609d9053c429a018784ef41005174c8dd7070781c480e2a0e5b04dd226f90bf805e445ed01429141e847a04fda1358413c19711bf60701038e039dc2010054e429c814e812768ccf4228811e016fe253e2008197211b489df139d1002081b068206838ccf8344a1a280d3c1262

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17445 21540 == pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17445 21540 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104)) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 85, 90, 113, 153, 155, 169, 181, 193, 207, 209] := by
    by_contra hno
    have : (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 ||| neg 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b42 b45 b56 b76 b77 b84 b90 b96 b103 b104
