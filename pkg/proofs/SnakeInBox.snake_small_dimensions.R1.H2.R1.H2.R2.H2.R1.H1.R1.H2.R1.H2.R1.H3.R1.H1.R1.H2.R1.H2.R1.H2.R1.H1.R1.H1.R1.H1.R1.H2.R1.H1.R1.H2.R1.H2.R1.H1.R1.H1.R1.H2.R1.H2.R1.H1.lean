import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 39033669476355) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 118482109704489460334379140) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 25840603766799)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))) (.fork (.fork (leaf 1237015) (leaf 47830836387863)) (.fork (leaf 47830433718279) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (.fork (leaf 122713866609000723063652486) (leaf 84628054144109948558278664))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (.fork (leaf 1368103) (leaf 30239724199943)) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 128104984289447) (leaf 128104984289445)) (.fork (leaf 101716168319113) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122137102) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (.fork (leaf 132504104607913) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 1548349)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (.fork (leaf 4362575929) (leaf 8657575993)) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 127007486189767)) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 128107668906181) (leaf 137826103698209809360273604))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 120410416455883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 122609439695047))) (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 132506252353737) (leaf 64327672045651)) (.fork (leaf 46734814781461) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 52232641470487) (leaf 103367511432038939215151174))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688))) (.fork (.fork (leaf 142662397308512430458470552) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)) (.fork (leaf 123710025097375) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212065) (leaf 123710025179297))) (.fork (leaf 123709890961569) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 108807751488355205487820840))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 110016824881924623630630988) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 140203907735759) (leaf 140203773452495)) (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192074417) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))) (.fork (.fork (leaf 151125025727869210456654004) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69826975162455) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 152334099125940578825339064)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755))) (.fork (.fork (leaf 16846315739) (leaf 16846250203)) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732019293))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245757) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4243749) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4309353))) (.fork (.fork (leaf 4243821) (leaf 4227445)) (.fork (leaf 4243829) (leaf 4276597))))) (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4211071) (leaf 4292991)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (.fork (leaf 4489631) (leaf 4538783)) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4440541) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4555259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4555263))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 1532043))) (.fork (leaf 1597579) (.fork (leaf 13422911560) (leaf 13691347020)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 1794187) (leaf 15033524320))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 1532051) (leaf 1597587))) (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 13825630286) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033589856) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (.fork (leaf 16107331696) (leaf 1990803)) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 1531939) (leaf 1532067)) (.fork (leaf 1597475) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 131952938975276) (leaf 12550832180))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 123157382692916) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 123157516910646)) (.fork (leaf 131953610063926) (leaf 1597627)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825957966))) (.fork (.fork (leaf 15033917536) (leaf 1925307)) (.fork (leaf 16107044923) (leaf 16107659376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16644530296) (leaf 13423370312))) (.fork (leaf 13691805772) (.fork (leaf 13826023502) (leaf 1794243)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 1990851)) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 16309125196) (leaf 136353133035596)))))) (.fork (.fork (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 16309141582) (leaf 136353267253326)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (.fork (leaf 16107921520) (leaf 1990875)) (.fork (leaf 16644792440) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16644989048))) (.fork (.fork (leaf 37850546188) (leaf 37984780302)) (.fork (leaf 38387613732) (leaf 38521847846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39730249820))) (.fork (leaf 39864483934) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 5046837))) (.fork (.fork (leaf 5128759) (leaf 5128809)) (.fork (leaf 5210739) (leaf 5292669))))) (.fork (.fork (.fork (leaf 5374599) (.fork (leaf 44162933309) (leaf 44834103871))) (.fork (.fork (leaf 5472915) (leaf 5554845)) (.fork (leaf 5636775) (leaf 5718705)))) (.fork (.fork (leaf 46981849669) (.fork (leaf 47653020231) (leaf 5817021))) (.fork (.fork (leaf 47787254343) (leaf 5898951)) (.fork (leaf 5915337) (leaf 5980881)))))) (.fork (.fork (.fork (.fork (leaf 5997267) (.fork (leaf 6062811) (leaf 6079197))) (.fork (leaf 6144741) (.fork (leaf 6161127) (leaf 6226671)))) (.fork (.fork (leaf 51143107153) (.fork (leaf 6243057) (leaf 6308601))) (.fork (.fork (leaf 51814277715) (leaf 6324987)) (.fork (leaf 51948511827) (leaf 6390531))))) (.fork (.fork (.fork (leaf 6406917) (.fork (leaf 6423303) (leaf 53156618839))) (.fork (.fork (leaf 53290852951) (leaf 6431319)) (.fork (leaf 53962023513) (leaf 6587163)))) (.fork (.fork (leaf 6513241) (.fork (leaf 6669093) (leaf 6595163))) (.fork (.fork (leaf 6677085) (leaf 113)) (.fork (leaf 97) (leaf 77)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb9857985ee613e61bb985f984ee616561db9852d856e61be618b88cdcc280423730f5b0f5cc2b6c2d730af30d5cc2fcc257304f30e5cc116c297304ab0c5cc25a4217304690f9cc62642e730ec1052046ce6140213398598874e6090a153984c6864e61b72113987dc878e608f216398262868e61f0a12398722870e6091a14398a20860e61eb61039826d87f6615b617d9857986f6613e613d985f98776609e615d982258676608b611d986bd87b6613f616d9858386b66131612d987a5873661f9614d9850386366095610d987b887d661aea175989cc86d661f1a13598f2c8756614d215598c4c8656614821159820884a823cb30a010b2cc496434b3185905204496614021c598208851661f820bf08c2cc280420b305010fccc3b242f330a110dccc3b4417e11399850087666131a15998581866661d9a11998b8c87a66148216998c4c86a6614d212998596872660986149988648110a31330a01084cc3c843e330ea104aa45c6614021b19826484c6608221aa08e8cc28042a330d610cd0464660896111987258786615e6161985f9868661656121986f986e8238330a010a0cc2cc430330485080cc2c0c3fd30e910bf4c5bc437d31fb109f4c47c43bd318210af4c462433d31f8908f4c37743dd30dbb0b74c3eec35d30af30974c2fcc39d3048b0a74c112c31d30d6b0874c146c3ed30ddb0bb4c35ec36d309fb09b4c2c1c3ad3050b0ab4c12ac32d30a9b08b4c2bec3cd31b290b34c2c3434d3048d0934c36d438d309750a34c291430d304c50834c3dc43f5304430bd4c388c3753096909d4c11a43b530a510ad4c394433530f0108d4c3a043d530ad90b54c2d84355314a90954c3b9439530e1507ca452a6131a18a986b6842a61d9a1f2987be85ca6165a0e028d94c280426530b310e94c12142a53098d0c94c2c0c22530e910f14c7d242c530f0d0d14c36d4245309750e14c3dc4285304430c14c3c0420530e810fe4c2a442f9309550de4c7b24279304650ee4c35b42b9319490ce4c388c23930f8504b447b26090a16c9825a86b261b4a12c982728732612d214c986dc863261f0a10c987be8388a3e930a010ba4c1214369304c509a4c25a43a9304690aa4c3b0432930a0108a4c2cc43c930e910b24c6e2434930fe50924c3dc438930e810a24c2a4430930b610824c139412a91f898ec085e2626c20dda8dc4c280427130e910ec4c3e542b130e550cc4c2e8415211189850087a261662168984c686a26160612898878872261b6a148987da862261f4e108987ca87c261caa170985d086c261eda13098c848742637e20ddc8a84c3984149d1909850084426131a1e0986dd8582617761a0985798482613e61c098279850261bb6180986cd8402614821ff1876685fc6094a0b148df8c3a4427e31d810ef8c2f6c2be309f30cf8c2a2c152111f1822d87bc63fc20a5a8b78c3d6c35e30edb0978c2bcc39e30ff30a78c376c31e3047b0ef0443c616621f7189d885dc6153a1b718ec084dc61bb61d7185ed855c61fb619718579845c613e61e7185f9859c61eb61a718545849c616361c71852d851c61c9618718fd8841c62f620f708fd8c6584090917b1850086ec61d021dd089d8c28043b630b310ad8c377433630dbb08d8c2eec3d630fbb0b58c11ec35630af30958c27cc39630bf30a58c3fcc3163048b0858c28ac3e63051b0b98c116c36630ddb0998c27ec3a630b070a98c578432630f0b0898c39ac3c630aeb0b18c366c346304ab0918c2a6c38630feb0a18c3b6c306304510818c39443fa30f010be8c3a0437a30eb109e8c5b443ba3098d0ae8c3a4433a30a9108e8c25543da30f6d023245b46090a1ad184c684b4616061cd18e2885346091a18d1858684346148a1f5185a285d46098a1b5184ba84d4608861d5187118554616da1951876684546164a1e5185f28594615521a5184ac8494616720f268e28c121428a3098d0c28c2c0c20a30e910fc8c2a442f2309550dc8c3694272304e50ec8c3d942b230ecd0cc8c2ca423230db90f48c35a42d230d490d48c3d2425230e110e48c2a542923050d0c48c25d4212304430f88c2fe42e23050505e246c46131a13118c88874461d9a1511873e83ad2322304850888c13243c2304690b08c598409591a1184c6848461caa1c1187ca850460922181186b68119220230d6d07ca47f8615e617e184f986f861b7613e185ed877863b020ddc8af0c2cc433c3048508f0c112c3dc30ddb0b70c3dc435c31d810970c122439c30d750a70c377431c30f0d0870c11ec3ec30ff3076d45d86154a0b148db0c112c26c30af30eb0c36ec13b9156186fa8110a32c3048908b0c35d41e191e618232829522cc304790fd046986140212618242871861ad2146185e28618609821061828682a523f4304850bd0c3ee413791ba1850084e8608d21da184b4856861d8219a184b08290223430afd075a47a8608f20eb48b50c2cf41d691aa1853484a8615820bf08e50c28042943098d0c50c3a4421430e890f90c26242e4304810d90c260426430b610534474861402152184c68648608d2112184b487886165a16218760868861d9a12218520870861f4a04ec8a10c38441529182185008408616621fc1827085f061dc20e548de0c2cc427830fff0ee0c3d1c2b830da707b846706166211c1877b87b06098e16c185d383dc2358318c10960c2b5c398304e70a60c69041dad18c184c684306153a1f41828e85d061fce1b41870783b32268304010ea0c37fc2a830d970ca0c3a3c1c0111418cc087906288216418ec082f723483098d0920c387438830ded0766451061bb6184187ed8410615e61f8185f985e061eb61b81872584e0617f614808ec0c26342b030bed0800466061b761181823d87a0615e6168187f986a060896128184fd872061db6148185988620616061081824687c06151a170184ba86c061aea13018221874061fea0f708a80c2634320304f30880c102c3c030af30b00c282c34030dbb0900c28ec38030bdd0a00c277430030bad0800c14741d99) (ReplayFast.packedGroup 6 0x113d85a2850d23c7b0b310b1ec122c347b18150545448f616621c3d8279850f62eba0df28c1ec136c207b09f30feec366c152917dd824286f76160613dd8225877761a9615dd857986776141611dd87ad87b76080e16dd87fd86b761e1a12dd822187376168a14dd859e8130a31bb0b31086ec376c3ebb0fdb0baec2bcc36bb0bf309aec3d6c3abb0e4b0df2455761402195d859884576131a1e5d8581859761aea1a5d84ba849761ee21c5d8225851761496185d8725841761a961f9d857985e7613e61b9d85f984e7614161d9d8595856761c76199d853d8467615161e9d858d85a761e0e1a9d86f984a761fb61c9d87fd85276383a189d85208427608861f1d876685c7609921b1d8a8e84c76243a1d1d86b0864722a3b0f1d0c8ec3a443439111d8500878761f42161d86d082552343b046509a244876203a0d688e0ec2634283b0e910c0ec3db42689101d824287fb6131a17ed87dc86fb608f213ed87c2877b6095215ed84de867b61c4611ed85b687bb61d9a16ed8252812b235db0a010976c2cc439db04850a76c263431db0b030876c44343edb11790bb6c4b3436db0d7509b6c25d43adb0f710ab6c112c32db0a4b08b6c392c3cdb0d4b0b36c2bcc34db09f30936c2fcc38db0a0b0a36c2cac30db049b0836c256c3f5b0e3b0bd6c29ec375b0b7b09d6c3c1c3b5b0df30ad6c3f6c335b0ffb08d6c110c3d5b102d0b56c2904355b162d0956c3b34395b1d2d0a56c25a4315b0a690856c3e143e5b0a210b96c388c365b0d6d0996c279436211d2d8500854b6090a192d86b0844b61d821e2d8f50811a22c5b04850d16c1324245b04690e16c29a4285b04790c16c35841d69102d824287f36313217cd84b486f361b7213cd823c877361f0a15cd8711867361efa11cd87d287b361d6a16cd87ca86b361c2a09e48966c2804399b0b310a66c1214319b164d0866c3dc43e9b044b0ba6c392c369b0af309a6c2fcc3a9b0b2b0aa6c3d6c329b0df308a6c3c343c9b04c50c5c4593614021a4d82428493609121c4d8fd8851361eb6184d826d8413615b61f8d8cdc85e3615e61b8d84f984e3617e61d8d86dc856361f72198d823c846361f0a1e8d872285a3609e61a8d86bd84a3613f61c8d8583852361316188d87a5842361f961f0d850385c3609561b0d89ac84c3614021d0d84c6854361606190d87c684662221b0a010f06c12142c1b098d0d06c4f94241b10350e06c1224281b0d750c06c7ec4201b0f5b0ffac136c2feb0adb0dfac276c27eb0af30efac27cc2beb0bf30cfac282c23eb04f30f7ac3eac2deb0d6b0d7ac3bac25eb0ddb0e7ac35ec29eb09fb0c7ac2c1c21eb0f4b0fbac366c2eeb0e7b0dbac281c26eb04ab0ebac106c2aeb17350cbac49d422eb0e2d0f3ac54542ceb0fa90d3ac6264148112758500871d6090a147584c6861d61bfe1075876687ed61f5a17b5823686ed61fda13b58e82876d612aa15b58577866d6170a11b58f9a87ad6148216b58c4c86ad6134212b587d4872d6310a14b58282862d61c720b76885ac2a9415291f358208870922e6b04850d9ac2c0c266b0db90e9ac3ee42a6b04790c9ac3e14226b0e450f1ac60d42c6b0e230d1ac110c246b14350e1ac36f4098514358cc282632306b158504c6440d616621fd5824285f56131a1bd5858184f561ee21dd5822585756149619d58725847561a961ed5857985b5613e61ad585f984b5614161cd585958535612b618d587ad8435615161f5585bd85d561e0e1b5587ed84d561ff61d558c2a855561b721955823c84556098a1e5587c2859561e1a1a5584ba8495608861c558ac28388a28ab0e6106a746156131a10558cca87e563b2a1795876686e561e3a1395858e83ad23b2b098d0acac3a443689199584c68465631321e9587d485a561c5a1a95876684a56083a1c9587f683ad2292b0de30c4ac3f8c212b09a30f8ac3e8c2e2b0ea30d8ac278c262b13410e8ac2f841b211515850086456131a1115871687856145a161587d48685609820a94890ac2cc4382b045b0a0ac296c302b0af3080ac27cc3fcb0f5b0bf2c292c37cb1fb107b844f9616621de5824285796131a19e58581847961bfe1ee58ea285b963f8a1ae58bd284b961ee21ce5822585396149618e58725843961a961f65857985d9613e61b6585f984d9614161d6587ad855961e0e196587ed845961ff61e65858685996091a1a6584ba84996148a1c658221851961c46186587d6841961d9a1fa5858e852122f4b04850dd2c2634274b04890ed2c35d42b4b1fb10cd2c1044234b14410f52c3d6c2d4b04db0d52c2b6c254b09db0e52c2bcc294b09f30c52c2fcc214b0a0b0f92c27ec2e4b0b070d92c3d2c264b0d9b0e92c12ac2a4b041b0c92c7094224b0b850f12c74142c4b0fad0d12c3b34244b0a2d054a4709614021425892c8609617e21025856083ea23f8b0a010be2c2cc4378b048509e2c13143b8b0e450ae2c1234338b0f5b08e2c136c3d8b0af30b62c27cc358b044b0962c3d2c398b0d9b0a62c3dc4318b0d750862c10443e8b0bf10ba2c108415291b45823684d16152209548ea2c28042a8b0b310ca2c1214228b16050f22c3dc42c8b04890d22c7ec4248b14410e22c3d6c288b0adb0c22c2bcc208b0bf30fc2c13cc2f0b04ab0dc2c2904270b18990ec2c3f642309158587d683df2330b042d026144616131a1e8586ff85a161f521a85871684a161d9a1c8587f6852161d720aee8c42c2c0c210b04430f82c3c142e0b0dd90d82c3664260b0a59026147416090a1505858186416178a11058711878161bf204428b02c2804340b04850902c2634380b0b030a02c112c300b0a4b0802c392c3ff30d4b0bfcc2bcc37f309f309fcc2fcc3bf30a0b0afcc2cac33f30f5b08fcc3c1c3df30df30b7cc3f6c35f30ffb097cc2c3439f3048d0a7cc290431f30975087cc29143ef304c50bbcc626436f3044309bcc3ea43af30e230abcc38b432f30fad0766445e614021e798598859e636721a798cdc849e63f621c7987b8851e6089618798525841e61c96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105b852087e6e1b82179b851082a523737048509cdc26343b370e910acdc132433370b2d08cdc3cb43d370d490b4dc130c35370a95094dc37e41c211c9b82468526e151a189b85fa8426e1bea1f1b84ba85c6e25d604428d8dc392c26370adb09c04746e167a151b856e8646e131a111b87ed8786e15f6161b87668686e14da0a02890dc2ef41c051c1b8bf58121228370fbb0c0dc660420370bf30ff5c2bec27d517eb874c82f7237d7146b076d44fae131a1deb8581857ae1fba19eb870183bba23d7098d0f75c2c0c2dd70e9d056e46bae15e60f7a8975c2cc439d709fb0a75c3fec31d70af30875c282c3ed70f5b0bb5c352c20d51b6b86ba83dc226d705090eb5c288c2ad71bc10cb5c2dd40885116b8598879ae1606166b87a1869ae1be2126b8221871ae1fea1bc08a35c3fcc30d7047b05ee441ae1ee21fab86ba82a322f5709fb0dd5c2bcc1b7513ab85d5876ae13e60bba8ad5c27cc1f9519ab85f982a6a235709f3026d47aae080216ab874686aae1f9a12ab8224872ae171a14ab8700862ae1b5a10ab875687cae16220b188b95c268c0a651b2b820084cae0a621d2b8281854ae080a192b8542844ae140a1e2b89d1858ae09621a2b8781848ae16221c2b850c850ae14ea182b87f0840ae1c021fcb857485f2e16820af08de5c2e3427970e010ee5c12cc2b970e6305314672e1b760bdc88e5c25b41d991ecb822185b2e1d9a1acb85fd84b2e17e60fda8e65c28042997098d0c65c3a2421971c0b0fa5c12ac2e970bf30da5c3eec17b9134b85988752e0896154b87b88652e1aea114b85ee8792e31160b148b25c380434970de102584492e22160a008e25c2cc428970b030c25c3dc42097044b0fc5c352c2f170af30dc5c282c27170f5b0ec5c36ec2b170ffb0cc5c3c34231709750f45c110c2d170add0d45c25741bad128b84ba8722e17ba148b824a8622e257a0bba8845c12143e1705050b85c2df436170a5d071144c2e1e221d0b87008542e134a190b87e882c8222170d690f05c25a42c170b490df94682e1bba120b852e8110a38170a010a05c12143017098d0805c26243fe704e70bf9c266408d11bf382148290227e70abd0261477ce090a15f38273867ce13321ca088f9c12143de70b030b79c112c35e70d4b0979c2bcc39e70a0b0a79c3d6c31e70ffb0879c3c343ee70b23022145dce16621b73859584dce09561d738579855ce17e619738225845ce15b61be48f39c10042ce70ba30d39c3e4c24e70ad30e39c3ccc28e71bb30c39c3f2420e70e010fd9c3a942f67052504b246ece1d1a13b384d2876ce179215b384b2866ce1c4a0b8c88d9c2df417b11eb3858185ace16561ab3825584ace15e61cb385f9852ce13f618b3856d842ce326604428f99c2cac2e6704ab0d99c2bcc26670bf30e99c44cc2a670adb0c99c25d41e1911338581878ce13f6163385838788a34670af307ad448ce14021c3386b0850ce0982183384e0840ce2ca61fd3824285f4e131a1bd3858184f4e2de21dd386ee8574e1e1a19d382468474e1b761ed385dd85b4e1f761ad384ba84b4e15e61cd384f98534e17e618d386ed8434e13f61f53858385d4e0a761b5386ad84d4e08861d5385828554e1c46195385b68454e1d9a1e5388d0812b22ca712530d29c60f41e19125384ba8624a38a709fb02214514e091a18538cf18280a20a704850fc9c26342f270b030dc9c3b3427270bdb0ec9c3f6c2b2709f30cc9c2fcc23270e2b0f49c3c1c2d270bfb0d49c110c25270b050e49c388c2927097d05944624e090a109384c687c4e1606171386ff86c4e1d721313851c8744e1672151385778644e16ee111387db8784e1452161387028684e3bc6121387668704e17b6141387ed8604e13e6101385f987f8e1e0e17e385fd86f8e088613e384be8388a3bc704bd0af1c7b8c095919e3856d8478e17e60afa8f71c2c0c2dc70e3b0d71c14ec25c70af30e71c27cc29c709fb0c71c13ec21c704430fb1c25f41ff91763850086d8e1bfe136387488758e21461563888e8658e1482116382798798e15e6166387058698e1656126387ad8718e1b76146386b48618e091a106386ee87e8e16c217a3875c86e8e096a0aee89d1c14c43b4709e30ad1c144c294519a382988468e1bc61ea387f185a8e13461aa387d184a8e14261ca384f18528e096218a387f08364221470a010f91c116c2e470a5b0d91c2bcc264709f30e91c2cac2a470ef30c91c35a422470aa105204788e1c4604428b11c263434470f950911c3db438470ecd0a11c2ca430470bdb0811c27cc1c551fc3859885f0e16061bc386ff84f0e30061dc3853c8570e12f219c387238470e154e1ec387fb85b0e23e21ac387ec84b0e3b061cc388a18530e3f1218c385008430e1bba1f4386dd85d0e1f761b43857984d0e17e61d4382798550e095619438f9c825a222870a010f21c26342c87111d0d21c3aa424870ddd0e21c36ec28870af30c21c13cc2087048b0fc1c376c2f070a410dc1c7074270704c907664760e1402158388818660e223a11838fc487a0e1bba168386dd86a0e1776128387dd8720e15e6148384f98620e17e61083827987c0e1cd61703825586c0e1482130386b48740e1582150384ac8640e16720eb68881c7e243c070ddd0b01c11a434070fbb0901c2fcc09551c0384b48500e1d8204688c01c2804200704850ffec26342ffb0dff0dfec706427fb0bc70efec259c2bfb09af0cfec485423fb1aed0f7ec44742dfb155d0d7ec637425fb123d0e7ec290429fb1e3d0c7ec707421fb0ecd0fbec13242efb1e7d0dbec36e426fb04c50ebec3c342afb0f5b0cbec2bcc22fb0a2b0594479f61662167d8d5e869f6277a127d87b8871f63f62147d87ad861f615b6107d857987ef617e617bd828d86ef6095616bc89dec112c3b7b0a4b0adec2bcc337b09f308dec2cac3d7b0b1b0b5ec74741ad11abd86ff87e92257b09f306cd472f6090a14bd8581862f6089610bd86a587cf615e6173d850586cf61eb6133d8203874f61ff6153d8786864f60886) (ReplayFast.packedGroup 6 0xd9b0bf7c130437df09c109f7c28541e291def856a857be2a0219ef8fa5847be3a320d688f77c2c0c2ddf0fff0d77c79bc25df0f470e77c3b5429df19cf0c77c2f7421df0dbb0fb7c11ec2edf0af30db7c3fcc26df09fb0eb7c3b6c2adf04430cb7c123422df0df50263479be1402166f8598869be1d22126f8f67871be1daa146f8fa5861be3696106f823487ebe1ad217af85f986ebe228213af8550876be0a1615af84b5866be12f611af857d87abe08a216af872886abe1e0212af8758872be16c214af8ce7862be17ba10af858187cbe1d22172f86dd86cbe1776132f823d874be15e6152f84f9864be1fe6112f874d878be13f6162f8785868be15d6122f876d870be0886142f8708860be17f2102f824687f3e1bea17cf85e186f3e16b213cf850a8773e140615cf8d7d83af2339f097508e7c6fac15191ecf87ff86eda2d9f04850d67c27e4259f1b0f0e67c7c3c299f0a010c67c2cc4219f0fff0fa7c69dc2e9f0fff0da7c6edc269f0a010ea7c26342a9f0e910ca7c3b54229f1f4b0f27c6d2c2c9f0bdd0d27c4504249f04690e27c35a4289f0bf30c27c36ec209f0bbb0fc7c3c042f1f0e810dc7c3db4271f096d0ec7c142c2b1f0a9b0cc7c2bcc231f09f30f47c2d842d1f16f10d47c3aac251f0bab0e47c3b94291f0a8d0c47c3da4211f051505f447c3e17fe170f87ff8543a361f0bff0987c3ffc3a1f19770a87c3b1c321f04670887c3b3c3c1f0a010b07c4bdc341f0edd0907c36ec381f0bbb0a07c3eec301f0af30807c27cc3fef0bf30bfbc13cc37ef0eab09fbc2eac3bef04ab0afbc11a433ef0d6908fbc2a843def0a410b7bc130435ef0f6905f444bde16061cf785ff853de36ee18f78579843de13f61f77822185dde12ba0a2e8dbbc2ffc26ef0dbb0ebbc2f742aef0b550517465de140211778598879de1ffe16778fdb869de1ec212778570871de1e8e1477876a861de17d2107789d58706a3f6f0fff0bdbc4edc376f15d70e7344ede14021db784c6856de160619b78748846de1daa1eb78fa585ade38361ab78da584ade22821cb786b4852de1b7618b7823d842de17e61f37878085cde1d021b37857984cde1fe61d378285854de1e361937854d844de1fb61e3785b0858de13f61a37876d848de1d9a1c378221850de091a18378592840de1bea10fa8febc2a84165117d7850186f5e1afa1c0689ebc381437811dd7873e8110a2baf0f5502674675e1ab60eb488ebc13e417891ed787ff85b5e1fb21ad78a6b84b5e332e1cd7825c8275a29af098d0c6bc3ffc21af10570fabc739c2eaf10170dabc112c26af0eb90eabc28e42aaf0b390cabc2bcc22af0fcf0f2bc39dc2caf09b70d2bc36ec24af0f7b0e2bc280c28af1c070c2bc29b41bb91057824287e5e1d8a179787a28739a372f098d09cbc28743b2f09ed07664565e15e611328ccbc1214232f1d810f4bc26642d2f0ddb0d4bc3f6c252f0af30e4bc2fcc292f0deb0c4bc3d6c212f0e4b0f8bc2fec2e2f10170d8bc1234262f0a8d0e8bc45ac2a2f141705e24645e1d460e00888bc2a343c2f04c30b0bc136c342f09f305034485e1ed20de88e0bc2bcc1bb5141785988605e26d60b02880bc12143fcf0f090bf3c122437811be7822584f9e15e619ca8ef3c2e94148115e787ff8679e3dce11e78c5382f723dcf0bdd0b73c2c0c35cf0fff0a1344b9e1cc20f8e8e73c419c2ecd14e787008639e13460ea28873c3c443ecf0dd1020445d9e090a1b6787ff84d9e2d8e1d6784eb8559e133219678da58459e17e61e67875c8599e14721a67859c8499e15f61c6787e78519e1cee18678e03826da20cf04850fd3c26342f4f0fff0dd3c3e34274f1a270ed3c529c2b4f16c70cd3c275c234f09990f53c6d2c2d4f0ddd0d53c2fcc254f0eb90e53c646c1f9d14a787ff8629e1b7610a7823d87c9e15e6172787f986c9e08961327876d8749e091a152785468649e16ea11278de08789e17ea04ce8b13c478c1f751a2785818489e1ffe1c278ee38509e1b761827823d8409e15e61fc787f985f1e13f61bc7876d84f1e2b8e04428ee3c471c15b915c782468671e1bea04ce88e3c3ffc3d8f0e5d026745b1e16621ac7824284b1e131a1cc785818531e1ffe18c7855c8431e0a721f47821c85d1e1f9e1b4784db84d1e1cee1d478e438551e1afa194785018451e28a61e4787bd8591e15f61a4785798491e17e61c4782258511e1ad6184784fd8411e15b61f8787dd85e1e36961b87854684e1e088a1d8789438561e0886198785ba8461e37821e87856e85a1e1c121a8784b682f62250f120705814721e160614878e038621e1ef61087857d87c1e15e6170785f986c1e08961307875d8741e13f61507856d8641e1f76110782468781e151a16078efd8681e0886120787e182b72380f098d0a03c2c0c300f0a030803c380c3ff7097d0bfdc3cf437f704bd0f6544fee097a0ecc8efdc2c0c2bf704830cfdc2dd423f71bc10f7dc50ec15b916fb86be83b3235f70b25097dc2f7439f7188b078a453ee088618fb84ae8145a21f70a65077247dee39360b028bbdc257436f7044309bdc27ec3af712eb0abdc2bcc32f70bf508bdc3d6c09191e7b8200859ee0a621a7b8281849ee1bfe1c7b87ff851ee2376187b86c8841ee13d21fbb878885eee16221bbb85ce84eee1c861dbb8258856ee1c0219bb826882bc2237704010f5dc14c42d770fe10d5dc2f842577130b0258472ee131a14bb8581862ee283610bb8a2087cee2fb6173b87c686cee15ba133b8c1d874ee0886153b84fd864ee1bf6113b8975878ee15e6163b84f9868ee1eb6123b84dd870ee091a143b85fa83d7230770b03081dc3f0c3fb70dc30a2945f6e131a1bdb858184f6e1d9a1ddb8c6d8576e15e619db82258476e13f61edb8a4085b6e08861adb856d84b6e1cfa1cdb85f98536e15f60a028c6dc29ec21b70f7b090d47d6e1402175b84c686d6e12ea135b85ee8756e1b76155b85dd8656e15e6115b84f98796e1bb6165b87858696e1b36125b85038716e3736145b87668616e1c52))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x375184fd89d46634219d69da8c269c56a304b518504cd4614522351851c8129a7aa3098d16a8c2c0c6aa30fff12a8c814472a304cf14a8c397462a30f5510a8c37747ca30dbb1728c11ec6ca30af31328c3fcc74a3044b1528c3a6c64a3045b1128c27ec78a30b071628c3b6c68a304151228c8e8470a304431428c37d460a310110711481461daa3f918fa58be466e822d909bc8c2c0c4f2304f31dc8c37cc57230af319c8c2fcc47230dbb1ec8c2fec34152d91825c8dc426b230a0112c8c121473230b0314c8c3a44632309f910c8c3d0c7d230df91748c2f746d230dbb1348c2eec7523047b1548c2bcc652309f31148c3fcc7923044b1648c3a6c69230f0b1248c366c71230edb1448c8e8461230a151048c4a2c7e230b151788c2f041c213711910889c4646223b11876b8ac46096a3311875c812da462315011e88cd4445a233c1102274d4461402251184c68e4463bde29118dd08c4463a32211187148f84612da2e1187b68d8461482261186ee8e84614422a1187dd8c846335609e49108c399440213c11872e8b0461bba34118b78890461b76381187dd8a04615e6301185f98ff8240233be110704ff8608962fe184fd8df861ab627e191d08ce8277c30a0115f0c263467c30b0311f0c39747bc30a5d16f0c29b46bc3096d12f0c375c73c3046914f0c25a463c3150110f0c3b047dc30a411770c12846dc32ce11370c110c75c30dfb1570c27cc65c30b6b1170c2f6479c30a3904bb4b386090a34e184fc893861df238e185ee8a3861d9230e18ad582eea41c30a011fb0c12145ec30e911bb0c37744ec30dbb1db0c2eec56c30fbb19b0c11ec46c30af31eb0c27cc5ac30bf31ab0c3fcc4ac3044b1cb0c3a6c52c309fb18b0c3c2c42c30e7b1f30c356c5cc30edb1b30c91844cc309f91d30c37e454c323a11930c285444c30dd71e30c4a2c58c3131f1a30c37041c21246185818e1860886286185988c186090a2061875a8fe861cfa2fa187fe8de86226627a185de8ee861fea2ba1857c83dc2674331a1075a48e8616623da182428b686160635a187a1896861bf239a187868a68617ea0f7098d0c2c0c434304431f50c37d45d430e7d08994da867c4226a187ff8ea8659422aa187a38ca861daa22a18ce78f286414204c69650c3ffc694335211250c369c71430ed51450cd30461430eb905b34828616063f21872e8bc861bba372186dd89c8608f63b2185798ac861fe6332184fd88c861db63d2182218b4861bea048c9a90c3ffc4a431bb71c90c3b545243198105ee4c4861daa21218cc0837727c430bff1710c3ffc6c430ecf1310cd704744322811510c2ffc644304371110c9f0478430dbb1610c3eec68430af31210c2fcc704309fb1410c2bec60432bc11010c2c0c7f830e0317e0c280c6f830b430eeb49f0617fe29c09de0c2fec08852bc1855c839ba67830a0111e0c2f947b830de516e0c3c943bcd35c185ff897065d8239c1875c839ba5383157718e0c2ffc43830ddd1f60c3974145d2ec185ff8db062aee2ac09360c2ffc75830d7d0a2f4ab06131a32c193a088b0669823cc187668b30627ce0dda9a60c263449830b031c60cdd0451830e031860c280c41830b431fa0c29b45e830e7d1aa04dd062e960afa93a0c263476830b2d15a0c2f7466831627070148d063a323d4195c086e825a83174b054d4d506088625418bd58377272830d4914a0c3d2462830bf910a0c2f747c831dab05754b9061ffe3641992089906179e1bb69d20c3b3454831c1707bd4c9061daa224190c084502788319cb1620c2bcc688304f31220c112c70830ebb1420c7d2c608309691020cae047f030a9b17c0c2fcc6f030adb13c0c3eec7703358106ee4ae061402338186f288e0617ca3d8187d08b6061e4a0a409ac0c2cc44b03048d1cc0c2a3453030df118c0c50ec1ee1218185ee8fa0616622e8186dd8da0608f6268185798ea061fe62a8182258ca061db61f3e9140c2cc47903098d1640c2c0c69030bff1240c3ffc7103113f1440c3f746103043d1040c28f47e030fc71780c359c6e03094d1380c2a0c76030a6f1580c2f3c66030ed51180cf0047a030b4f1680c54fc6a031d191280c3584720304f31480c2bcc62030e8b1080c29ac7c0304eb1700c3d6c6c030dbb1300c2a3474031c1b1500c37c464030bf91100c2b4416b13c0185008b006166234018748890061cca38018f5f8a00622fe300182348800615421fff8a7f85ffe15e61bff870584ffe14d61dff8275857fe1eb619ff86dd847fe151a1eff8e0d85bfe1be21aff85fc84bfe16b21cff856082d8229ff0b8b0c7fc28ac21ff0d6b0fbfc2cbc2eff137f0dbfc3ae41ddd137f8a29875fe17ea157f8518865fe13b20b2888bfc28043cff0b310b3fc3cac34ff04ab093fc27cc38ff0bf30a3fc262c30ff0e6b083fc2bac3f7f0adb0bdfc3eec377f0a8d09dfc706c3b7f0df10adfc2fe4337f0b5908dfc2b0415a11ebf859885afe1ad21abf859584afe09561cbf8579852fe17e618bf8225842fe15b61f3f824685cfe151a1b3f86f884cfe1ee21d3f85fa82cba2a7f1f4b06b4464fe1cc20b4e889fc2ffc3c7f0fff0b1fc5b3c347f1eef091fc3b1c387f04670a1fc3b3c307f0a01081fc2c0c3fbf0bff0befc617c37bf0f4309efc6d7c3bbf0a2f0aefc2d5433bf150108efc7d2c3dbf0bdd0b6fc11a435bf0bbb096fc2a8439bf09f30a6fc290431bf0d9b086fc13043ebf09c1054a45d7e138204ac8dafc2ffc26bf0d690eafc55dc3e95155f84c68657e13f6115f85fd8797e15e6165f85f98697e1b76125f87ed8717e23960ddc8a2fc28e41aed185f85ff8417e145e1f9f850085e7e16621b9f85aa84e7e2a021d9f8fa58567e17ba199f82348467e1ad21e9f85dd85a7e15421a9f84f984a7e14821c9f86cd8527e16b6189f82608427e13821f1f8d8f82a522e3f0dc3050146c7e1be204f4898fc28043a3f15010a8fc7d2c323f0bdd088fc11a43c3f0d690b0fc36ec343f0bbb090fc2a84383f0af30a0fc27cc303f0a41080fc3a6c3fdf) (ReplayFast.packedGroup 6 0x385986f28a16657520ddc982cc263440b31b4b1fccc2fcc5f330a9b1bccc3f6c4f330a611dccc398457330b2719ccc269c47330de51eccc2f945b330b251accc3b344b330f6d1cccc3f6412d1299985008c666166221999e0c8fa661fb22e999b0c8da661b02269985c08ea661ec22a9987708ca663e96229984c68f26614c22c9987308d2661d722499851c8e2661672289987c38c266168e209982138fc66148e2f1982238dc6612d227198d7d8ec662fae2b1985148e90266330a01118cc26347a330fc5168cc151c6a330e0f128cc2f947233049b148cc2a6c62330af3108cc2fcc7c33044b170ccb9a436353619900c8a4824c330b031d0cc36ec54330f7b190cc5c7c1bb922199ff48263278330fd91bf44b066164a341986a4812b248330af31c0cc112c5cd1281987b08c0661dc2128a900cc6f9c5cd13fe99bd48bfa66a223cc09bf4c28044fd3098d1df4cf7a457d336e919f4c3a2447d30a6108654f7a614022de984c68d7a61f8a25e982128e7a617ba29e987dd8c7a617e621e9854d8fba613ca27889774c25d4229536e98fa589ba61cc23ae993548aba672d232e985a388ba637ce3ce997348b3a6739234e98a80893a612d238e986b48a3a63eb630e985ee883a6090a3f6985818bda61b763769823d89da615e63b6987f98ada613f6336987f588da608863d6985e28b5a6160a35698211895a6144615e09cb4c12d452d32a691e644c5a6162a216987868f9a61d2a0a149734c2cc46cd304851334c3c2474d3048907b84a9a6090a326984c6889a62a023c6984b48b1a61ad234699b54891a63eb638699a888a1a66f5230698766881a667523fa987848bea61c1a18dc9bd4cd3244f530b251dd4ca84417b92ba98cd583eea6753048511d4c26347b530b0316d4c557c6b530ecd12d4c110c73530ddb14d4c2bcc63530deb10d4c36ec7d530bc51754c108c1bb936a9875c8109a4d530a011d54c2cc4555304851954c263445530b031e54c2d1459530b851a54ccdc4495338291c54c3d8451530ee11854c2c0441530a811f94c2ec45e530b471b94c4a2c4e531afb1d94c3b3456530ddb1994c2f6c46530fdb1e94c29845a530af31a94c27cc4a530bf31c94c3e1c52530bcb1894c36ec42530f8b1f14c38ac5c530b6b1b14c2fec4c5309691d14c35a454530ddd1914c706c44530a311e14c110c58530ec91a14c370c48530f990cbf4e0a66b22282985ee8c0a6131a202986dd8ff2617762fc987dd8df2615e627c984f98ef2617e62bc982798cf261bb623c986cd8f72615362dc987668d726759225c994e48e72614c20ed694e4c2cc46393098d10e4c35a47d9339411764c3cb46d930df11364c27c415293ac9825a8ab26164a32c984f288b2669923cc9875c8b32614c204b69a64c280449931ba11c64c77bc519304c91864c3e84148120c985008fd2616622f4987ff8dd261f02274982208ed2614e22b4986d38cd2614ce234986b38f5261e022d4987408d5261d6225498fa58e52656a2294985ee8c526131a214987488f9261b762e4985dd8d9261f76264985798e92613e62a4985f98c9261bb6224987858f1261b362c4985038d1260a16244987668e1260972284985938c1267f12204985b0835a27f130b0317c4ce5046f130f430dcd49e261cc20e0e9dc4c3ffc5713218919c4c361c47130e271ec4c285c5b1309971ac4c3e5c4b1331211cc4c3b54531319cf18c4ca8240a2d218985988fa2616062e8987ff8da266612268986d38ea2614ce2a8986b38ca261d62228986d88f2261daa2c898ce78d22617ba248986dd8e22608f6288985798c2261fe6208982258fc2613f62f09876d8dc260886270982468ec261bea19c09584c2c941dc93309858188c261ffe3d099c848b4261e8e350984e3894261f8e1cee9c84c3ffc521332091884c143c42130a8f1f04c363c5c130ed51b04c673c4c1331211d04c2c3c5413177b05814c8265812220987ff8f026139e26409604c263468130b031204c3b54701321f11404ca4846013043d1004cd7c47fe32df117f8c280c6fe30f7b13f8c2bec77e30af315f8c2fcc67e3044b11f8c2b6c7be325f105974b7c615720eee9af8cb9041e6d25f185988e7c6151a29f182468c7c61be229a090f8c2cc47de311eb1778c36ec6de3047b1378c2bcc75e30ff31578c112c65e30edb1178c2a3479e3048d1678c37c469e30f711278c2fd41c5d38f185988a3c6160630f185ff883c61ffe3f7186da8bdc6176a3771825789dc6159e3b71876a8adc637d60f0c99b8c2cc446e3098d1eb8c2c0c5ae30bff1ab8c3ffc4ae30e4d1cb8c253452e30d4d18b8c2d3442e30f8d1f38ce1c45ce30db51b38c2ed44ce304af1d38c2b3c54e30ed51938c3c3444e30edb1e38c3fcc58e3047b1a38c377448e30e5d02174e1c617fe287187ff8c1c66d4220719f188fec61d8e2fb182338dec61d9e27b185ff8eec665622bb19cd88cec61c9e23b1856a8f6c63e962db19bc88d6c66a2225b1825c810da73630e6514d8c2ffc6363157710d8c2ffc7d630a2f1758c39746d630ddd1358c3eec75630bf31558c356c156932b1824288ac616063cb185ff8b2c6168634b1877c892c6176e38b199988a2c61c9e30b1856a882c63e963f3185ee8bcc61b763731857989cc609e63b319a888acc60a7204369998c2ffc46630e651e98c55dc5a6337411a98c2f744a630fbb1c98c2fcc52630d5b1898c26d4426326c107fe4f8c614022e3185988d8c61ffe26319be88e8c61ec22a3187708c8c61e8e2231876a8f0c625162c3182638d0c616062431872e8e0c61bba283186dd8c0c615e62031822d8ff4613f62fd18ab0860826fa30a0113e8c2cc477a3048515e8c2c0c67a30fff11e8c3a447ba33d5116e8c369c6ba30f0112e8c3ac473a30ed514e8cb34463a309f910e8c3d0c7da30bdd1768c2eec6da309f31368c3c2c75a30e1b1568c366c65a30e111168c2a5479a32b5105524b34676a234d1873289346174e38d1872e8a3461bba30d186dd883461f763f5185798bd4617e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ce5164ace394692b0b4d124ac3e34712b3315144ac3c24612b0e0d104acb9a47e2b0f01178ac2a946e2b2ee9138ac2854762b0e5d158ac706442893315824288c561e1a3d159c8a8b4561c8a351582618945617fa0eb49c8ac2804522b0b31188ac1214422b2be51f0ac3c045c2b0e811b0ac3ac44c2b0db11d0acc854542b0b851c384c856090a221587488f05609862c1585e28d056154a2415854a8e0561c22281597f28c0561d6a2015879e8ff961592121697f2c3a446fcb0b6113f2c25a477cb0a2907824af96140233e5859888f96090a3de59ac88b796098635e585e2897960a1239e587b88a79675ca31e5852088796154a3ee597748bb96142a36e584ca89b9623422ae49d72c431414012ae587d28cb9609da22e5829483c1279cb0a011672c263469cb0fc51272c28945dd138e585008a396166230e584c6883961d223f659b328bd961d12376586c489d9617123b6587138ad9609023365852688d963be63d6597348b5966b22356586f489596154a3965854a8a5961c2231658778885961fb23e6584ac8b9960a720ae69b32c26344ccb0ecd1d32ce19454cb22651932cd64448c9226582428f19668ca2c6587228919268cb20c91232c5a840985386582428a196168a306597348819609863fa5855e849425f4b0b311bd2c12144f4b3d851dd2cfa94574b19cf19d2c2f74474b0f091ed2c12245b4b0dbb1ad2c2bcc4b4b044b1cd2cc694534b214507b84c696140221a5940c82cc27d4b04851752c92946d4b04c51352c2cc4754b34a51552ca484654b0eb11152c36c4794b1be71652cb2e4338134a5965c8131a494b30a51c52c151c514b0ea71d9c4c296724a20a586c38fc961c4e2f2593928dc96631231209392c2c0c764b2e691592c112c664b0d4b1192c2bcc7a4b0a0b1692c36ec6a4b0ffb1292c53ec1bb939259d628a49646f23125858188496478a3e2582218b89613f6362587fd8989615e63a2585058a8961bd6322587ad888961b763c2586a58b0961bba3425872e89096098e382585d38a09616623025824288096778a3fc589758bf16091a37c5828489f1659420bc49de2c1214578b0f0919e2c1224338123c582428f71614ba2dc586ee8d7161b7625c585798e716089629c599c28c7164d8a21c587848fb1609122ec5900c8db16686219c09362cf28433013ac584c68ab16160632c58da588b1617e63cc587ed8b31615f634c58df3893161d9a38c585ee8a3161b7630c585dd8831608f63f4585798bd1613e6374587f989d1608b63b4584fd8ad161b36334587f588d161db63d4582218b516748a35459622895161c06394582968a5167c8a3145900c8851609720b269f22c28045c8b0b311b22c3d844c8b0ee1078a4e916090a2a4585818c916091a224585118f11677120bc49622c2804688b0b311222c1214708b0f091422c1224608b33851022c80647f0b0f6117c2c3b846f0b049513c2c2834770b19c115c2c257430413385859388e1615720b669ec2c28045b0b0b311ac2c3ca44b0b24b91cc2c3e04530b044118c2c1144430b0e511f42c29c45d0b0f011b42c3a044d0b0eb11d42c36c4550b1f4b1942c2634450b0b031e42c89e4590b09a71a42c95e4490b2b791c42ccbe4510b2a051842c8414410b0ecd1f82c2f745e0b0dbb1b82c3eec4e0b0af31d82c2fcc560b051b1982c27ec460b0a9b1e82c2bec5a0b04431a82cac244a0b0a031c82c2f0c520b0dc31882c706414c9210585818f8161bb62e0587ed8d81615e6260585f98e8164c323bc09502c2634640b3c051e6048816165204689e02c1214580b0b031a02c3a44480b0bdd1c02c36ec500b0bbb1802c3eec400b0af31ffcc27cc5ff30bf31bfcc146c4ff30e9b1dfcc27ec57f30f0b19fcc39ac47f3053b1efcc39ec5bf30a9b1afcc110c4bf32b091cfccabe453f30b4518fccdbe443f30e111f7cc6bec5df322b9050a4dbe6583226f986a48ebe612b209bc957ccb2e414c932f9824288be6131a3cf9823c8b3e61f7234f98da5893e617e638f9854d8a3e61fb630f9859d883e612f63f7987668bde6137a3779859289de6095a3b7985d482f9256f30fd919bccc28446f30b031ebccaae45af30a5d1abcc39f478f1257982428e5e612ea29798ce78c5e617ba217985a28f9e617762e7984f98d9e6140e267982618e9e61d722a7985b38c9e61e7a1250913cc399468f13c7986ee8b1e62c4e0a029a3cc121448f3098d1c3cc3a4450f30ba7183cc8ae440f33ab91fdcc25d45f7319cf1bdcc2f744f7304c51ddcc36ec57730bbb19dcc3eec47730af31edcc27cc5b730bf31adcc376c4b730f0b1cdcc366c53730a0718dcc142c43730b611f5cc35a45d7309691b5cc6e6c4d73335107664eae616062ab982218cae627ce09fa915cc257479730df50e0c4b2e6160634b99b9082f7249730fd91c5cc28045173098d185cc732c41733e391f9cc3f145e730a251b9cc151c4e732ee91d9cccce456732e6913044cce61606233982258f4e61a962d3985798d4e61416253986dd8e4e61ff6293986ee8c4e60886213984ae82c3a7c731f4b171cc9f646c7319cf131cc6d2c74733e59151cc2fcc64730fdb111cca48478730a01161cc2cc46873098d121cc3d8470730ee1141cc2c0460730a81101ccbf647fb33ca107664bf6635f637d997ac82d1a4fb30a011decc2cc457b3048519ecc263447b30f091eecc29145bb320191aecc3d844bb30ee11cecc2c0453b30a8118ecc4a2c43b33e591f6ccbd645db30b471b6cc6bec4db33cc11d6cc836455b30bdd196cc2c0c45b30dbb1e6cc2bcc59b30b8b1a6cc35ac49b309fb1c6cc110c51b30a31186cc46cc7eb120d985148fd6614720a4697acc3a446eb30e6513acc2d8476b30d6915accb0c466b3098d11acc2f747ab30dbb16acc2eec6ab30af312acc27cc72b30ddb14acc366c62b30ecd10acc3cb41e293e598ba58142a5cb30a011b2cca6644cb30f811d2cc110454b31f4b192ccf16460b12259853082c9a78b30e611da84b166131a345987b68916612da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164a9ff6c10045fdb0d651bf6c2d944fdb05211df6c15041c012bed82428cfb617fe23ed87ec8f7b65eda2ded84cc8d7b679da25ed8abb8e7b617fe29ed9d7a8c7b617ba21ed87dd8fbb617e62eed857d8dbb6147226ed86bb8ebb616722aed85db8cbb6156a17d69176c85b414813ced85ff8b3b615aa34ed8a80893b63e9638ed8e8c8a3b6147230ed859c883b61aee3f6d892582eda5edb0bff12d84ddb60802276d87518edb612a62b6d8f958380266db053d021a48db61cba3d6d86ee8b5b61b76356d8579895b60916396d822d86e2252db0eb905074c5b61d720bae90b6c700c14013e6d85008b9b61c52366d8276899b61d4209689d36c3dd475c92a6d85008c9b658da0a409136c626478db111d04b44b1b6099222049a36c280448db04651c36c3a8450db0fa104b44c1b6342e0bba9036c12147f5b0ef717d6c39746f5b0ddd13d6c7f0c775b047b15d6c3834419933ad851c829da475b0e5d0dc44f6b617ba2dad85008d6b61d2225ad85dd8e6b6321229ad84f98c6b60a0221ad87858fab61b362ead8708812526d5b04851356c2634755b1c1b1556c36ec655b0bbb1156c11ec795b0af31656c27cc695b0ff31256c122c715b0eab1456c116c615b0ddb1056c2eac7e5b0d9b1796c3b6c6e5b0b151396c3c34765b0b451596c3da4665b1b891196c37a47a5b0e5d1696c3cb41d99352d825c82f5a4a5b0d4906f44e4b617ba292d86dd8c4b6605a0fba9096c7d2c7c5b1def1716c54046c5b1ba11316c2aa444313a2d85928452a545b044b1916c392c445b0af31e16c2fcc585b0b2b1a16c126c485b0df311a04e0b61eb6282d856d8c0b615e6202d85f98ff3609e62fcd82558df361536234093e6c2cc4779b0dbb15e6c11ec679b0af311e6c3fcc7b9b044b16e6c3fac6b9b0edb12e6ca734739b31cd02464a7367d9a048498e6c2a34439b05090db54fb3672120bc49766c3b14403136cd824289b361df23acd84ba84fca559b0b2507664cb361fb622cd8a208f33617e62ccd87258b9a2699b0f591266c2fcc12d538cd9da68be92519b04851866c26e423ad20cd87f98fd361fd60bc497a6c54046e9b0fd91a8849d3613c20d909da6c2634569b3a5519a6c98d4469b2e0d1ea6c35345a9b0b4d1aa6c3e344a9b37911ca6c7d2c529b388d1f264c536090a214d86dc82f627c9b04c71726c80646c9b098d1326c2c0c749b0fd91526cba34649b04431126c27ec789b0dfb1626c557c689b0af31226c27cc709b0dbb1426c29ec609b0f7b1026c2dac7f1b0ddd17c6c29b46f1b0eb913c6c2804771b0f2f15c6c12e4671b0ffd11c6c375c7b1b0bbd16c6c25a46b1b046912c6c28e4731b0ec114c6c2964631b097710c6c29047d1b04a106ec4ba3614ba368d86ee89a361f763a8d85f98aa3615f6328d9e4688a3609720dd69e46c1214591b0f291a46c83a4491b0b8510084e2361662288d82428c2361606208d9a188fc361cba2f0d86ee8dc361b76270d87dd8ec3608f62b0d85798cc3617e6230d87f98f43608962d0d84fd8d4361ab6250d876d8e4360886290d86fa8c4363f62210d87b88f836160a33a09706c28046c1b098d1306c2c0c741b36f51506c1094641b0a251106c97d455713c0d82788b03615ea340d8873812c2481b0ff11c06c2fd4501b04551806c1444401b0b191ffac4e8c5feb09531bfac354c4feb0fa31dfac268c57eb0da319fac2e8c47eb0ae31efac3b8c5beb0e131afac46ec1b2125f585878e7d612ba29f586fa8c7d61bba21f587ca8fbd61b762ef585798116a6deb22f5137ac3ad475eb174b06ad4abd615e632f5856582c2245eb0fd9127a4f3d6097204e6967ac257469eb0df51b2a493d6160638f5935a8a3d61bba30f586dd883d617763f7587dd8bdd608f63775857989dd613e63b7585f98add61fe63375822588dd60a363d75822d8b5d61bb6357584fd895d6160e3975829d8a5d60a1631758255885d61fd63e75876d8b9d60886367584c6899d66d6a3a7587668a9d609723275851c889d6736a3c75859c8b1d65cd23475983a891d61bae3875898f8a1d61e920db6983ac121440eb0df51fdac7ec45f6b0f0d1bdac84d44f6b0b051ddac388c576b0bc519dac2bf4476b097d1edac68445b6b0d571adac38544b6b394102564e6d6140229b585988c6d609c221b587708fad615022eb58f308131a6d6b04b90ef949ad614023ab584c68aad6796a32b5874488ad6097210ca9e5ac2c0c596b32b91a5ac110c496b095d1c5ac370c516b098d185acf4d4798120b582008fcd61bc62f358cd18dcd61346273585888645a766b0401159ac2e8c666b0ae3119ac2c841c013d3585ee8b4d61f76353585f9894d615f6393587fe8a4d6097a3135859c836da426b0b311f1ac6f9c5c6b0f711b1ac6fac3f61263585008e8d616622a3585818c8d60882223585388f0d61d022c3587588d0d61b62243593aa8e0d67faa2835995c8c0d60886203584ae82e9a7fab048517eac2c0c6fab0ddd13eac36ec77ab0fbb15eac11ec67ab0af311eac2fcc7bab0ff316eac122c6bab044b12eac146c73ab045b14eac27ec63ab0d5b10eac3fac7dab0443176accb546dab0f85136ac3ad475ab09fd156acec246ca932d5946a88b5649aa3cd598aa8b3561d6a34d584be88d4249ab04851c6ac8324178928d585818c3561d2220d585118fd5615222f5582328dd5612aa0ba693aac2c0c76ab2e5515aac377466ab0dbb11aac2bcc7aab09fb16aac2c1c6aab044312aac2e9c72ab0df514aac422c46a13155824288556148a3e5587068d9525cab0e5d05d34d9561bba26558dd5844ca74ab0a01152ac121464ab098d112ac2c0c78ab0483162ac25d468ab31a5122ac7d2c70ab0bdd142ac36ec60ab0bbb102ac3eec7f2b047b17cac2bcc6f2b09f313cac2fcc772b0ff315cac13cc672b044b11cac3aac7b2b0eeb16cac3a6c6b2b0ddb12cac3cec732b0f0b14cac3d2c632b0fcb10cac2eac7d2b0e6b174ac386c6d2b0d9b134ac281c752b050b154ac356c652b0feb114ac3b6c792b) (ReplayFast.packedGroup 6 0x38e387c48a38e72c630e385218838e5ec63f6394d18b30a5ec70b031bb1c35d44ec7040d1db1cb40c56c71c4b19b1c110c46c70b091eb1c25f45ac70dcb1ab1c388c4ac70a0b07434e58e17fe296387ff8c58e1cea336c90b1c10047cc70e011731c2c446cc70bd11331c2f2476693a6382008a98e1d1a326382818898e16063c6385c68b18e1c4a346395518918e13c2386385f08a18e1c02306385e88818e134a3fa387188be8e12ca37a384a889e8e15da3ba385e68ae8e1b9a33a39f5188e8e08ea3da384ba8b68e0a8635a387818968e158639a382218a68e13f631a385798868e1b760adc9f51cb30c5d4709fb1b51ca48c4d470af31d51c2d2c17e12aa382008ca8e1b2222a385888f28e1c022ca387a88e88a694705031251c13c471470fe11451c2d4461470e311051c27447e470bd11791ca08c6e473a231391c3e8c76470a931591c39cc66470af11191c11d47a470a751691c3c0c6a470ac31291ca48c724734bd16614a48e1662312384fd8848e1ff63e2385798b88e1416362387ad8988e1a9639a09d11c100454470e8d1911c2e8c44470b631e11c3ccc58470e011a11c2e34484705251c11c29241e81282382008c08e1606202385568ff0e1d4a2fc390618df0e1f4627c385d18ef0e16c62bc385698cf0e17a623c387008f70e1c822dc382928d70e1e8225c384b28e70e1f1229c385768c70e5a0621c396618fb0e08ea2ec384ba8db0e081a26c3821a8eb0e08862ac3871e8cb0e12fa22c387fe8f30e35d611329661c2c0c698733031261c110c71870df51461c25f4618736fd07864830e16623f4382818bd0e15263743873989d0e1ee63b4389d18ad0e15e23343828888d0e08ea3d43853a8b50e1e06354385618950e08ba3943823e8a50e13863143857a8850e1e1a3e4388f98b90e1eb63643957a83dc24c8705311d21c3a34548705031921c2c0c44870de31e21c2f8c58870fe31a21c104c488709a31c21c368c50870fa31821c118c40870ea31fc1c3d8c5f070a131bc1c3a4c4f0705331dc1c29cc57070d6319c1c124c47070b931ec1c394c5b0709b31ac1c278c4b070ed31cc1c6cac53073afd18c1c980c430720b51f41c12c45d070e411b41c14944d070be11d41c3544550704f11941c2bc445070f411e41c11d459070a751a41c3e24490704491c41c292451070f031841c255c41070b8d1f81c2b0c5e070aad1b81cc3f44e070aed1d81cb40c560704431981c3cf446070add1e81cc1b409852d0384c68d40e13f6250385fd8e40e15e6290385f98c40e1d16210385358f80e1fb62e0385688d80e27f60f589301c100474070e8d1501c2634640705031101c3a4478070ff11601c3c4468070dd11201c3644700704091401c2f84600711bb1001c2bd47ffb0ef517fec38046ffb0bc913fec637477fb121515fec78f467fb0f0311fec38847bfb0b8d16fec6e5c6bfb0a4312fec2a4473fb09cd14fec712c63fb095510fec3b347dfb1fb1177ec35b46dfb159707ad49bf6097204d69d7ec14c455fb0503197ec2a1445fb0b791e7ec3de459fb04b11a7ec3c0c49fb0f111c7ec374451fb0ef502044c3f6080220fd87468fdf61b1a2f7d87528ddf612ca277d82928edf61c022b7d87248cdf617921e7a91becdaf46af93d7d87308e7225afb04b907b34d5f60972397c92bec3cf40985397d9f5e8a5f642fa317d973e8cc4242fb38cd1f3ec3ae469392e7d82428d9f6131a267d85818e9f62de22a7d854e8c9f6425a227d86ee8f1f640322c7d96a08d1f63e96247d8a808e1f61f0a287d86dc8c1f61b76207d85dd8fef65e9a2fbd8e8c8def615e627bd84f98eef665722bbd874d8cef61bb623bd86bd8f6f61b362dbd87668d6f61efa25bd85928e6f613ca29bd98b48c6f612ea21bd967a8110a7d7b04b5175eca274719936bd858189af612ba3abd872e8aaf6497a32bd9bce88af608863cbd84ba8b2f6667a34bd9ece86e5a497b0b031c5ececf4517b0443185ec2fec417b32b91f9ec2fcc5e7b0fdb1b9ec76044e7b04b919884ecf612ea2b3d909e8ccf6131a233d85ee8f4f66cba2d3d86dd8d4f6563a253d85798e4f6132a293d86ed8c4f6745a0ecc909ecb7747c7b2e69171ecd0f46c7b1a41131ec2b94747b0ddb151ec2bcc647b099b111ec3d6c787b0b15161ec26541e19343d84c6890f64eba383d87868a0f61eb6303d826d880f615e63fdd84f98bf761bb637dd850389f761d9a3bdd9b668cf7257bb04b905ab4cf7675ba23dd829c8f7761572047696eec26346bbb044b12eec392c73bb0af314eec2fcc63bb099b10eec3f6c7dbb0ecd176ec28b46dbb1cbd136ec265416293add84c68ab765cd232dd93ae88b761e1a3cdd87ad8b37609b634dd85798937613e638dd86ed8a376140e30dd8766883763b023f5d9b668bd76096e375d879c8255a4ebb0b311daec121456bb098d19aec2fd446bb09951eaec3dc45abb0df91aaece5744abb391d07664e576131a295d85168c576286a215d858a8f9760a0e2e5d87f983e6a6cbb098d132ec2f7474bb2019152ecd64464bb0dbb112ec2eec78bb2b1d162ec2bcc68bb09f3122ec2fd470bb0995142ec386c60bb0d9b102ec281c7f3b134b17cec9c747439379d85fd89e7665723b9d85f98ae761fb61b9699cec2cc4473b0e91170e4f67616062d9d86ed8d6761fb6259d99668e67615e6299d85f98c6761bfa219d87ad8fa76080e2e9d87258da7617f6269d97348ea7608862a9d84ba8ca76474204c2914ec109c793b0f87164ec12747199349d984e89276096e389d82738a2762f121b96984ec2634413b049d1f8ec2fb45e3b051d1b8ec295c7639271d82968130a763b178907664ac761b76331d823d88c7615e63d1d87f98b4760896351d876d894765cd20f0c9c8ec376c523b0af3188ec286c423b099b1d0e4f87613f204c2970ec3bc41c21361d86dd89876483219809d0ec2804543b0b15190ec1254443b0bc105524f076142604b0960ec1214683b0f23120ec2ffc703b2bed140ec12744b61301d8788880761622))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x296b82738c5ae153a1cca90b5c271c7cd70fc71735c3e1c6cd70a9d14cc499ae5cd23a6b82258a9ae1c96326b8579889ae17e63c6b86dd8b1ae1fb6346b9835891ae5f56386b879b8a1ae153a2a2c9835c263440d70b031fd5c3a7413b92fab8d20880626f57048513d5c37fc775704a315d5c2a8c15dd33ab85f288eae67822acc9ed5c37fc5b570fff1ad5c27544b5704d506e74e6ae090a29ab91be8c6ae1e3221ab87628faae088a2eab82a28daae1e8a26ab84cc8eaae1d322aab94558caae096a273c9155c2c0c79570d4b1655c47cc69570a0b1255c25d471570ffb02214a2ae7afa30ab9f95882ae09720a369f95cb5f45e572bdd1b95cecac4e5704b9059b4ecae66562b2b825c8149a6657352d1195cc14c7a5720531695c3e746a5704dd1295c257472570e5d1495c9bf4625704b91095c3b5c7c570e571715c3ae46c572a0b1315c12dc7457230b1515c27346457284b1115c3a947857334b1615ca72c685705251215c2f84705709651415c3d4c605704d31015c268c7f970da317e5c284c6f970e9313e5c29cc77970d6315e5c124c67970dd311e5c28cc7b970bb316e5cebf46b970f4112e5c11247397217304ab4a72e0a6231cb91098872e1f463ecb82898bb2e1b2636cb85a989b2e1ce63acb9d7e8ab2e619632cb825888b2e416a3ccb82788b32e1fc234cb87188932e1b0a38cb87428a32e13a220c29865c100441970f111fa5c10145e970dd11ba5c2c644e970e311da5c2f24569714e706f14cd2e0a62234b84a88f52e16a22d4b87a88d52e4426254b87d18e52e13c6294b82898c52e1b26214b82588f92e1fe22e4b87888d92e080a264b86e88e92e1b222a4b82048c92e13c2224b857a8f12e38962c4b86ba8d12e17e2244b8fd88e12e23560f4a9425c100460970e8d1025c2e347f17053317c5c2ccc6f170f3313c5c12cc771709a315c5c368c67170fa311c5c398c7b17096316c5c378c6b170f1312c5c294c73170f5314c5c274c6317043310c5c36cc7d1709931745c3f4c6d1704731345c144c75170e731545c298c65170a391145cebf479171b2b1645c2ce4691709571245c85cc71170e011445c2c44611709a51045c2f447e1713a31785c25946e170e311385c102476170bd51585c3bd466170a7d029a48c2e131a3d0b85818b42e1d9a350b86ed8942e1fb6390b85798a42e17e6310b850d8842e13363e0b87ad8b82e17f6360b82218982e12ea3a0b961e8e8725417098d1905c2c0c44170eb91e05c12dc581729331a05c361448170e851c05c261450170b391805c255c40173ef31ff9c97cc5fe709cd1bf9c3b344fe70ddb1df9c3f6c57e70af319f9c2fcc47e704071ef9c2fec5be704431af9c25d44af925f387468e7ce1bfe29f387768c7ce171a21f38b9582aca7de70e8d1779c36346de70ea51379c36b475e709ad1579ca3cc65e70f111179c374479e70b191679c38c469e70b531279c3d4471e70fa311094a3ce0a6230f398d9883ce13463f7384b18bdce1e26377384e989dce08663b7386d98adce42e63373910988dce1f463d7382898b5ce096235738278895ce1fc2397385a88a5ce4186317384e8838c242e7098d1f39c2c0c5ce70e411b39c14944ce70be11d39c3d4454e70f411939c3e2444e729b31e39ce58c58e70a431a39c110c48e709fb1c39c2fec50e72d031839c2bcc40e70bf31fd9c35d45f670b0b1bd9c29ac4f67099b1dd9c3d6c57670fdb19d9cf0f447670f0d1ed9c3b345b67052d1ad9c26544b670f591cd9cce74092929b3996982c0a6367053110d9c140c7d670b031759c3a8c6d670f631359c284c75670a731559c2dcc6567376d1159c46ec796704b11659c3904696705251259c3d44716704f11459c38c4616709d11059c830c7e670fa31799c2d8c6e670bd31399c3ecc76670f411599c3e2466672d031199c110c7a670a431699c3c0c6a67053d1299c270c72670a3507ea4a4ce080231338298884ce1d1a3e3385818b8ce1bfe363386f1898ce17c63a3387f18a8ce0826323384d1888ce1b463c3387d18b0ce08c634338751890ce1ec6383385098a0ce1d26303384a9880ce0a663fd385398bf4e092637d3872989f4e13663bd384f18af4e365633d3875988f4e75fa3dd39ba98b74e1dda35d386d68974e3cf639d388dd8a74e163231d39bb68874e1f123ed385a08bb4e3d5636d3878889b4e1c823ad384ab8ab4e096232d3827888b4e15e23cd396818b34e08ea34d382218934e1e7a38d382618a34e1c0e30d385f98834e1b163f5384b58bd4e15a20f589ba9c10044ea70a011da9c2cc456a70e8d19a9c263446a709cd1ea9c3f345aa70dcd1aa9c3b344aa709e91ca9c376c52a70fdb18a9c28ec42a70be11f29c2bcc5ca70bf31b29c282c4ca70e011d29c82d454a70b4b1929c266c44a70e4b1e29c102c58a70e211a29c3fc448a70f711c29c290450a70d751d724c14e09720b869029cbe4c7f2704b9072b4be4e4dfa3793825c89e4e1dae3b93875c8ae4e08023393850088e4e096e3d9393218b64e1472359386ab8964e1b0a399387428a64e130a3193859c8864e12ae3e939e098ba4e1fe23693878889a4e1ba23a9387188aa4e12a2329387a888a4e52263c9387d18b24e1746349385718924e1c02389387108a24e134a309385908824e3ce63f1385768bc4e5a263713966189c4e7d463b1385fd8ac4e52463313820888c4e17e63d1386f9829025a270b311a89c35d44a270f711c89cc68c0895291384f18c44e1b26211386c88f84e08122e1384f08d84e15ea26138c6e8e84e372e2a139f518c84e1aea1c4a9109c2e8c42c53c1382988b04e1d1a34139a518904e0962381385098a04e0a26301385898804e13463fe387d18bf8e1cc637e384b189f8e1dc63be387a98af8e13a633e3821988f8e1b663de386b98b78e174635e387998978e12e639e39d318a78e155a31e386c68878e1d4a3ee390b18bb8e1c8236e3829289b8e17c23ae387a88ab8e12ca32e386c888b8e1c623ce387a08b38e15da34e382888938e13a2) (ReplayFast.packedGroup 6 0x38cd10d3c3f747d4f043d1753cdd041ff936a7915389a9e09720e369d53c1214554f0ec51953c6d845cd122a79e7a8f29e414e2ca7825c83cda694f0f7b1253c2bcc714f044b1453cb9a4614f3f8705974829e1ffe3f278e6b8bc9e1daa37279a638ec9a4e4f2ecd02424ec9e1d722b27825c8cc9e096e232785938f49e15ae2d2787ab8d49e1f0e252786eb8e49e090a2927875c8c49e4c4e21279b0e8f89e659a2e278dcb8d89e738e2fa49313c2cc4744f098d1513c2c0c644f0db51113c2ed4784f0fb51613c26c4684f04711213ca51c704f0f5b1413c136c604f0edb1013c2bcc7f8f09f317e3c3fcc6f8f048b13e3c116c778f0ddb15e3c3c2c678f0d9b11e3c11ec7b8f1b9716e3c706c6b8f32c712e3c8eb41d9939c787628a71e088a31c787a28871e36363ec78fbd8bb1e7f0e36c785f989b1e1eb63ac785798ab1e13f635869963c3a44458f0b151e63c1254598f04a507084d31e718e24c7825c83f5a718f30c71463c12e41f0d30c79fa38831e09720ad69fa3c12e45e8f0b271ba3c3d5c4e8f2d4706eb4ed1e40322b4786ee8cd1e339e234795048385a7a8f0e1716a3c3cd47355354787ce8951e172a394786ca89032528f0b3118a3c2c0c428f0db51f23c2ed416192e4799668d91e3b0236189323c2e44748f3c4707c84a91e152a3247859d8891e17e60b9a9e23c1004588f301d02984d11e1bfe244785ff8e11e1aaa284785aa811ba608f0f911023cffb417213f8785988be1e1ef63787857d89e1e15e63b8785f98ae1e08963387856d88e1e091a3d8785468b61e17ea1b6a9ac3c26344b0f0e031cc3c746c530f2a0918c3c72ec430f31a109fd4fa1e16062e8782218da1e1bea11329343c25d428693a8782308aa1e090a3287853088a1e420e3c8799838b21e2a1234878c9f8921e760e38879ebe8a21e5e0e308785518821e6a0e3f0792838dc1a5e0f0dff0a2a4dc1e090a270784cc8ac1a760f0fff09734ac1e1daa2e589983cf5f4460f0dff1e83c51545a0f049d1c834d41e1cc2094e9283c398409ed390787308a41e1d720f4e9883ce6ac1e5d210785988f81e090a2e0786ff8d81e1ffe260787328e81e7b562a07937d8c81e096a22079bfd8f01e1ce22c0784b88d01e1b4e240785338e01e12ce280786b38c01e44b2200785518ffee73f62ffb84cc8b9626ff70fff13fdcafec77f70eb907e74afee090a33fb9b7d88fee15463dfb9cfd8b7ee4bf635fb8dbf8a7ea4bf70eb905b74e7ee153a331094fdccc4463f7048510fdc26647df7296d177dcc5b4533136fb86ff852124df704851d7dc263455f70b03197dc37fc45f70fff1e7dc8a6c59f7267b1a7dc2b1449f709c51c7dc2a8c51f70b23187dc148c41f704ef1fbdc2f1c5ef709671bbdc2e5c4ef70ff71dbdc263c56f709af19bdc35bc46f70dcf1ebdc14dc5af704431abdc27ec4af70bfb1cbdc2bcc52f70bf318bdc2cac42f7049b1f3dc37cc5cf70fdb1b3dcb5ac4681267b84c68e9ee1bfe2a7b87ff8c9ee5b36227b9edd8f1ee09de2c7b85e38d1ee172e247b87fb8e1ee131e287b84d78c1ee1ade207b86e78feee0a6e2fbb99668deee363627bb85f98eeee1be62bbb854d8ceee5ad623bb99d5826327b77048516ddc3ffc6b772f3b12ddcdaec737709cf14ddc2f3c63770af710ddc275c7d770999175dc2a742bcd36bb824289aee56763abb87238aaee1bce32bb87bb88aee1bee3cbb82078b2ee1eae34bb84cc892ee153a38bb8ce58a2ee15e630bb8279882ee1bb63f3b96a088e6a5e7704851b9dc3f5c4e7709991d9dc2a7471e12b3b84c68ccee78b6233b949d8f4ee151e2d3b86c78d4ee1a9a253b998c8e4ee659a1ac0949dc2cc462770485109dc26347c770b03171dcd76c6c77395b131dc2b347477094d151dc3a0c64770f37111dc266478770a9d161dc7d2c687719cb121dc2bcc707704f3141dc112c60770fd9101dc8d047fb7382d17edcf1046fb70a9b13edc123477b70a8d15edc2fcc67b70d7511edc2fac7bb70f7116edc1424178935db82428976e131a39db85818a76e099a31db86ce8876e089a3edb871b8bb6e133236db854e89b6e60d63adb8fa58ab6e339632db85dd88b6e1f763cdb823d8b36e525a34db85798936e13e638db85f98a36e1fe630db87228836e1f723f5b82798bd6e1f96375b85d589d6e15363b5b876d8ad6e5702335b85f288d6e151a3d5b85348b56e1e4a355b828a8956e1fd20ec89cadc121452b7098d18adc916c42b732cd1f2dc6c6c5cb70f451b2dc2fcc4cb70df31d2dc2a6c54b7239b192dc2d3444b71ac1172c4f16e090a2c5b87c38d16e1332216a922dc280470b7098d142dccb3460b71b1b102dc2fcc7f370df317cdc12ac6f370a9b13cdc8e6c77370e8915cdc2d3467371ac10e0548e6e131a3d9b8d208ceaa5b370a011acdc12144b370dff1ccdc3ffc53370f8118cdc110443370da71f4dc299c5d3709671b4dc359c4d370b271d4dc266455370a9d194dc7d2c60b1229b85988f26e090a2c9b86ff8d26e1ffe249b86e28e26e098a289b87628c26e4636209b87388fc6e12e22f1b86d38dc6e14ce271b84b38ec6e1ace2b1b85938cc6e153a2e58918dc26347a370dff168dc3ffc6a37201b128dc2b3c723709cf148dc373c62370bcf108dc3d1c7c370a17170dc2bdc6c37050f130dc275c74371017150dc665c64370e4b110dc646478372d41160dc7d2c68370bf3120dcb16470370be5140dc35a460370fdb16964806e1bfe3feb9ef58bfae1eee37eb878789fae151e3beb84c78afae1b1e33eb856b88fae153a33189ef5c37fc5bd73ceb1af5ce7ac4bd709af18754e7ae166229eb90f58c7ae16e2216a90f5c2cc47dd70b031775c95ac6dd70db51375c2ed475d70f171575c3f5c65d70b0d1175c2a7470593ceb86ff8b3ae1c8e34eb86f3893ae1fee38eb87ab8a3ae153a392c9875c263441d70dff1fb5c95ac5ed704ef1bb5c2f1c4ed70b971db5c35bc56d7053719b5cb9a446d732cd1eb5ca8b45ad70f1d1ab5c10741d99256b90b58e5ae4cd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b2f85f98acbe1fe6332f828d88cbe08b63d2f84fd8b4be0a76352f856d894be1df6392f82218a4be1bea312f8bb9884be1e1a3e2f99e78b8be1606362f8256898be1ffa3a2f870a8a8be1b861a109917c2804445f04691e17c35a4585f0aa11a17ce0bc485f0af318174e0be1bfe282f99e788c3a605f0a011017c37fc7f9f04f317e7c28ac6f9f0a4113e7ca9b4779f09c115e7c578c679f04bd1d7b48f3e090a3dcf84c68b73e160635cf87488973e148a39cf85a28a73e091231cf87848873e5cd23ecf87068bb3e0a1a36cf9ebb89b3e08963acf84a58ab3e1a9632cf8bb988b3e31ba3ccf85798b33e1fe634cf85058933e161638cf86d58a33e1bd630cf84cd8833e1ef63f4f84d58bd3e1ff6374f87b489d3e08863b4f86e18ad3e1aba334f87fe88d3e1d9a3d4f82968b53e4a5a354f85968953e34c214209ca7c1214529f098d18a7c2c0c429f04831f27c25d45c9f2b8f1b27c3c244c9f2e691d27c3834549f3d771927c112c449f17dd1e27c5dcc589f18dd1a27c2bcc489f0ecd1c27c2f2c509f0f7b1827c25b4409f0a6d1fc7c11a45f1f216d1bc7c3ff44f1f36f71dc7c3cf41d912b8f957b8963a671f053111c7c378c7b1f149516c7c268c6b1f0f111e0e4963e131a398f96478a63e1656318f87958863e09563e8f85798ba3e13e6368f85f989a3e08963a8f86ed8aa3e140e328f856d88a3e1d9a3c8f91d085372591f0a011a47cc43c491f0b3d1c47ce43c511f04691847c35a4411f0aa11f87c8c3c5e1f0af31b87c13cc4e1f0a411d87c2704561f04c11987ca91c0959230f85008f43e1d222d0f87058d43e1c76250f8baf82d82721f0dff1487c3d2475ed310f85008843e16623e0f82428b83e131a360f87668983e1bb63a0f85ed8a83e1fb6320f851d8883e15e63c0f84f98b03e17e6340f85058903e1696380f85e58a03e1bd6300f850d8803e13363ff787ad8bfde080e37f784f589fde1c963bf782058afde1e1a33f791d088fde09863df785fa8b7de178a35f7879e897de1ee239f787828a7de74da31f7885a887de14823ef785088bbde085221369b7bc37fc4def09491d7bc2ce41f6d2af782428cbde1bfe22f7851c8f3de16722cf785bb8d3de1f6e24f786be8e3de1df228f7879e8c3de1ffa20f782618fdde342e04fa97bbc28e416ed3777824289dde17963b7785958adde080e3377909b88dde1df2257c9ebbc12145aef0f091abbc38343005257782428e5de1ffe29779b538c5de1e52217784cc8f9de6cee2e77876a8575a6cef0b31133bc3ffc74ef0eb9153bcf35c64ef3077113bc8edc78ef0d71163bc2dc468ef0f47123bc271c70ef0fc7143bc975c084d30778598881de1ffe3fb7875c8bede1ce237b784b889ede1b4e3bb785338aede1ace33b792eb82d9a476f0fff1edbc3ae45b6f3eb71adbc82dc4b6f0f771cdbc143c536f0f0f18dbc363c436f25d705c74fade090a2eb784c68dade160626b787ff8eade1d722ab782668cade1d3a22b786c18f2de17062cb784e78d2de16de24b798358e2de754e28b7823c8c2de093a27cc905bc2cc47e6f0485179bc2c0c6e6f0eb9139bc9b5c766f3037159bc29e4666f0979119bc379c7a6f040f169bc283c6a6f0479129bc1274726f2e3711b34a4de14823137872083802426f216d1f1bc3b2408d12e37877b8d8de1cba263786ee8e8de1b762a3787dd8c8de15e6223785f98f0de09e62c3786ed8d0de1e76243782558e0de15f628379acb8ceb2606f0485101bc2c0c7faf0eb917ebc8f5c6faf098313ebc3bbc77af047915ebc127467af34a709f548f5e1d723dd79ceb8b75e1e2e35d7852b8975e093a3d849cebc3ae453af2ed718ebc127443af1d811f6bc2ebc65992ed797238db5e37d62946936bc3ffc75af0acf156bc2f3c65af0a17116bc2bdc3dad3cd782428b35e1ffe34d7875c8935e1e6a38d7924b8a35e159e30d784e78835e179e3f5787a38bd5e1b4e3757850b89d5e15ee3b5782878ad5e1f9e3357823c88d5e093a3d57825a8b55e1ffe355782678955e2a02395784c68a55e1ffe315785ee8855e1b763e5785dd8b95e1f763657823d8995e15e63a5784f98a95e17e6325787f98895e08963c57828d8b15e1d36345786ed8915e1e76385786bd8a15e13f6305785038815e09563f97857d8be5e1fd63797876d89e5e202e3b97820a8ae5e532e3397876688e5e1cba3d97851c8b65e1cee359786be8965e145239978e9083ff2532f048518cbc2634432f0b031f4bc3e345d2f346d1b4bce7d44d2f04431d4bc2cf4552f23a1194bc130c452f0ffd1e4bc2f14592f0b751a4bc4f5c09f9249785988e25e16062897875c8c25e5c2e209786da8fc5e176a2f1787da8dc5e1f06271785638ec5e1f4e2b17878b8cc5e1e1e231785578f45e1b5e2d1784d88d45e08e2251785d78e45e093a29179f0b8c45e085e211791b68f6b27c2f36ad02174b85e16623617875c8985e582e3a1786b88a85e138e321787e38885e084e3c17825a88a72582f04851a0bc2634482f0b031c0bc3ae4502f22e7180bc3d34402f0e9d1ff3c26745fcf044d1bf3c39344fcf0b6f1df3cc1ac57cf047919f3c127447cf04b51ef3c36ec5bcf0bbb1af3c3eec4bcf0af31cf3c27cc53cf0bf318f3c146c43cf045b1f73c386c5dcf0d9b1b73c12ac4dcf346d1d73ce87455cf040d1973c3e541c5d22e785988f39e090a2ce785818d39e1d7224e794338e39e14f228e7873c8c39e12f220e786f38fd9e1eee2f6782078dd9e1f62276785078ed9e08f22b67824e8cd9e40da23679b3382f727acf040116b3c3a346acf30fd12b3c2e3472cf0e2514b3c259462cf09a510b3c38047ccf0be11733c3d447045366784c68999e1b763a6785dd8a99e15e6326784f98899e1bb63c6787358b19e1d9a34678c818919e097a386787a48356250cf0eb91833c9e9c40cf0d671fd3c2d9c5f4f049d1bd3c12d4719927a7875c8ee9e7b4e2ba785c78ce9e1dde23a7852b8c41a7b4f048516d3c26346b4f0b0312d3c11e4734f049d14d3c12d4634f) (ReplayFast.packedGroup 6 0xe233420c3fc490830f9d3820dde04a08304b13020d9a0480830b513fc0c2724bf030e3137c0cd51c9f0309d105845de0608025781850099e061c26478182899ee061b465b8187d19ae061aa64b8185d19ce063ce653819aa398e061632438185849f60616225d8182188a4dadb03053126c0c378ceb030be32ac0c268ccb030da322c0c3a8cf3030a132cc0c114cd303095324c0c14cce303049328c0c12c4c3030b5120c0c2bc4fd0309912f40c3f84dd030de12740c2da4ed0313412b40c6ecc0a316681829891a06090a7a8186fa96a060a0a6a818c6e92a06629a728187f894a0613a26281825890a0616a20e30be40c1214b9030b033640d180499033cbf14665d206ee025481b840992061ea6448185699e2061346588187d19a2061d46488184f18991ae10304012840c3a34c1030d652040c2d94fe030ea52f80c2694de030e252780c149437957701850995c060a26670184d191c061f467b01877196c061ea66b0185d18c11a96030dff3980c3ffca6030a893180c261c86030a273e80c279cba030be73680c105c9a030b173a80c3a5caa030d973280c3b547a8d450186ff9e4064aee04eeac80c37fcd20371012480c95dc1add710186ff944064aee6101953f90406178e7e0184b397806172e6e0187fb93806131e760184d7958066dfe6601972f968028c0304853d00c25d47c395a0199669a80642be4a0182429c8061bfe5201a1009880617722f76a100c1214f803098d2e00c2c0cd8030dff2600c380ce80304032a00c3eb4c8030ecd2200c2c74f00305372c00c9ffcd0030b452400cb9a4e003044b2800c352cc0030af32000c282c7fff040717ffc3fec6fff26871b1f49ffe090a3bff86ff8affe6bfe33ff84ba88ffe222e3dff877c8b7fe0a720fb69affc2c0c4bff0dff1cffcbbfc53ff1f7b18ffc3d6c43ff0af31f7fc27ec6c7d2eff86ff814ba6dff0485137fc37fc75ff0bff157fc3ae465ff217f117fc2a2479ff0987167fc289c69ff09e7127fc2f9c71ff0497147fc365c61ff0457107fc3b547eff215f17bfccb346eff361d13bfc6e5c76ff272715bfc6c6c66ff3b4711bfc2fcc7aff0f4516bfc26646aff1d1b12bfc3d9c72ff1cbb14bfc5f5c62ff04390773485fe17fe3e7f953f8b9fe4cfe367f92bb8c1fa4cff0dff1d3fc3a3c68fd2a7f86ff8c9fe17fe227f875c8f1fe15de2c7f92bb839ba68ff0dff123fc2ffc70ff27bf143fc11bc60ff0ec7103fc119c7f7f0a9717dfc27dc6f7f048f160e49efe131a3bbf86ff8aefe4aee33bf86e388efe178e3dbf87338b6fe12ce35bf85cb896fe17ee39bf87fb8a6fe131e31bf8757886fe597e3ebf82168bafe131a36bf86ff89afe09723abf829b8aafe1fda32bf876688afe44be32cc9e5fc141408852cbf86ff8d2fe6a7e24bf912f8e2fe42be28bf99668c2fe1fb220bf85818fcfe1bfe2f3f85018dcfe0a5e273f8fbd8ecfe1eb62b3f85798ccfe13f6233f971f8f4fe131a2d3f86ff8f8fa6a7f0485129fc1314727f0ec5149fc37fc627f3a3f109fc12e40a6d3e3f9e4f83b325c7f0b3d1b1fc110c4c7f097d17bb4e8fe14022a3f84c68c8fe1606223f86ff8f0fe6cbe2c3f972f8d0fe659a243f90af8e0fe1c06283f85018c0fe0a5e203f966f8ff7e36362fdf8fbd8df7e17e627df87ad8ef7e08562bdf82958cf7e095623df85798f77e13f62ddf976f8d77e1f1a25df859e8e77e165a29df82218c77e08d221df86b48fb7e12fa1fd6976fc26346dbf0b03136fc3b3475bf0e7d156fc2db465bf0443116fc11a479bf216d13c74b37e090a34df84c68937e160638df87848a37e5cd230df82258837e1a963f5f85798bd7e1416375f859589d7e1ff63b5f9caf8ad7e0886335f84ba88d7e167a3d5f87668b57e16da355f82348957e6dee37769cafc2c0c52bf0bc318afc370c3005215f87bd8f97e62320afa972fc37fc44bd365f86ff8997e1e6a3a5f825a8a97e0932325f9e2f8897e688e052e9e2fc263458bf0b031a2fc37fc48bf052f1c2fce53c50bf23cf182fccbbc40bf0f8d1fcfce87c5f3f04431bcfc27ec4f3f0dfb1dcfc2fec573f0ffb19cfc2bcc473f09f31ecfc2fcc5b3f0a0b1acfc2cac4b3f0deb1ccfc286c533f099b18cfc3d6c433f0a7b1f4fc3dec5d3f09eb1b4fc12ec4d3f0df31d4fc3f6c553f0d4b194fcb27c453f0ffd1e4fc35f45eed2c9f82428d27e177a249f998f8e27e081a289f85fa8c27e5246209f857c8fc7e178a2f1f87828dc7e1452271f9acb8ec7e42da2b1f84ca85d82663f0b31118fc12147a3f0dff168fc7ec46a3f0f71128fc847c723f0e59148fc2f14623f0e0517bb4847e131a3e1f82348b87e1ad2361f84b68987e246617629d0fc1214543f0df5190fc3574443f0e7d1e0fc600c583f0b051a0fc44cc483f0e231c0fc7ccc503f0af3180fc3c1c403f04871ff7c2a1c5fdf0deb1bf7c3d6c4fdf0a7b1df7c3dec57df09f319f7c2fcc47df0ff31ef7c2f145bdf0f0d1af7c3ff44bdf0ef31cf7c2f6c53df0abb18f7c396c43df0bbd1f77c39645ddf35971b77c74844ddf3e6d1d77c588c55df0e1509294cbbe140222ef82428f3be131a2cef85818d3be695e24ef87668e3be1bb628ef85ed8c3be1fb620ef851d8fdbe15e62f6f84f98ddbe17e6276f85058edbe16562b6f86f58cdbe14f6236f87bd8f5be1c562d6f85b58d5be14b6256f87838e5be17f6296f82058c5be0886216f86fa8f9be31ba2e6f87f88d9be160a266f85e28e9be58de2a6f87fe8c9be1b86226f91368f1be20a622ec9637c100468df0a011237c14c470df04851437c37fc60df0afd1037c2ef47f5f0e5917d7c388c6f5f04f913d7c1164775f046915d7c35a4675f0f9d11d7c2adc7b5f09c916d7c2a846b5f0a4112d7c2ca4735f0e4114d7c2764635f20b510d7c27447d5f0e851757c38c46d5f0b511357c12c4755f0e131557c144c655f0da31157c3e8c795f0d531657c2e8c56d934af8581892be1bfe38af9c878a2be645e30af8595882be1e563f2f82558bcbe1556372f857989cbe13e6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x679185c691e4616ee7b9184e685beab7230dff35c8c3ff4972343911d7b5ce461662539187bd98e463ae60afaa1c8c2cc4fb23098d2ec8c2c0cdb2304bd26c8c3cf4eb230ecd2ac8d2644cb2322ab22c8c110cf3230f712cc8c27ecd3231a330fd8526461662719186ae946461c466191889990646302a0f06bf48c14c4bd230b313748c26349d230dff3b48c3fc4ad230ab13348c2fd48d236ca13d48dbf84b52304b13548c2d4495230fe13948df044a5234d113148c28e485230e313e48c2ddcb9230e853648c2ce4992309d13a48c2f44a9230fb73248ddc4489230ffd3c48c12f4b1230ecd3448c2ab491230a293848ce88ca123314d3048c3e8c81230f6b3f88c4e8cbe230bf33788c14449e2309cb05845dc461ef65711857d99c4615e6471185f99ec4615965b1186b59ac4608b64b1184fd9cc4615b65311858498c4617b2431187869f44613925d1184ba9b4466a8e3e86a688c140cea230b032a88c37fcca230de32288c2f8cf22320b52c88df084d22309a32488c368ce2230e412888c1494c22304752088c29d4fc230a732f08c358cdc230f0d2708ca48cec230f032b08c3d04cc2304db2308c2b0cf4230f892d08c1124d42309f32508c110ce4230fb72908c262cc4230e6b2108c3cf45ea57c11857e97046131a6c118581930461bfe7411851c9504616ee6411859c9104612fa781186be960461f6e68118766920461e927011bff0940463dc660118221900462dda2d02bff0c25d4bfc31e1707865bf861d1a4fe184c69df86160657e186ff99f861d7247e185099ef861c265be182899af8613464be186d19cf861f4653e1877198f861bc643e187899f78614a65de184e99b78608664de186d99d78609c655e187e9997861c6645e182399e786174659e187999a786147249e185bb9c786130a51e1859c987861f6e41e1be709fb8612fa5ee186be9bb861d9a4ee184e69db861e9256e185c699b861d4a46e190b19eb861c825ae182929ab861ea24ae185f09cb865a0652e1822198b86148642e194d98e58af9c30a012e70c2cc4d9c30e8d2670c2634e9c305032a70c2c0cc9c34ea12270c38c4f1c309512c70c3d44d1c313412470c3884e1c309a52870c2c44c1c321632070c2c84fec30b8d2fb0c2724dec31e7327b0c2734eec30e252bb0c3734cec30fcd23b0c3b34f6c30ee92db0c1064d6c359a125b0c3cf4e6c355a129b0c2b0cc6c3044321b0c7accfac30dfb2eb0c2fecdac309f326b0c2fcceac30b6b2ab0c37cccac30bd922b0c3b64f2c30a412cb0c2c7cd2c30a0924b0c2964e2c30d7f28b0c37bcc2c30e6920b0c2fbcfcc30a7f2f30c267cdcc309c12730c2e7cecc3041f2b30c3e7cccc30a5f2330c257cf4c30d5f2d30c2d7cd4c304df2530c3b7ce4c30ddf2930c3f7cc4c30a3f2130c14fcf8c30f3f2e30c3afcd8c30fbf2630c39fce8c347a12a30c147cc8c30ec32230c2a7cf0c309ff2c30c2bfcd0c30f7f2430c2dfce0c3097f2830c3c7cc0c3047f2030c39b4ff430dbf2fd0c287cdf430abf27d0c277cef430b3f2bd0c2f7ccf430e3f021f51e86131a7ba185df96e86137e6ba1855f92e8608fe73a1859f94e8612fe63a1871f90e8609fe7da1821f976861e3e6da185ef936861cda75a184ef8287aab430bff32d0c3ae48b4309f53cd0c29f4166959a185009a6861ffa49a187bd9c68609f651a185799868613e641a182799fa861cd65ea185209ba8616920f58a750c1004ed43098d2b50c2744cd430bd12350c3804f5430be12d50caa8cd5430d912550c2ab4e54305112950c3b34c5430b092150c12f4f9430acb2e50c6bac1ff96ca18746932860a0674a18581952861bfe64a185ff912861bb678a185ed962861fb668a1851d9228615e670a184f99428617e660a18505902861eb67f2187bd97c861d966f2185b593c8614b67721878395c8617f66721820591c861e1a7b21823a96c8612ea6b21822192c8615867321be1094c861472632185bb90c861b0a7d21874297486130a6d2184be93486e882752187fe954861c466521871e91486844279218509964861c2669218289924861626712184d1944861b46612187d1904861cc67e2186b9978861fa66e218719938861e66762184b99588613ea66218781918860a867a2186e696886171a6a218752928861b5a722184d6948866a8e6221a7c082cd28443504102985f0861bc65c2185f19b08633464c21905a9d0861346542186d1990861622442187a89e08617c2582185099a0861d26482185399c0860926502199c79808675fa0af0a010c2634ff830dff2fe0c2bb4df830dfd27e0c3bf4ef830b1d2be0c3fb4cf830ecd23e0c376cf7830bdb2de0c3f6cd783043b25e0c28ece7830af329e0c27ccc7830bf321e0c3fccfb830a0b2ee0c29acdb830deb26e0c3d6ceb8304072ae0c3b2ccb830b6b22e0c296cf3830f072ce0c392cd3830bfb24e0c11ace383040b28e0cb9a4c383748120e0c14bcfd8345412f60c378cdd830be32760c3f8ced8304132b60c268ccd830da32360c3e8cf58304632d60c3a8cd5830f632560c284ce5830e932960c14ccc5830a732160c358cf98304932e60c2e4cd9830e532660c26cce98309e32a60c3b4cc9832f772260c14c4f1830b312c60c1214d18353412460dfd04e1830ff92860c3814c1830f712060cf03431b97f41824297d0616066f4185e293d061af2774191d095d060886674186fa91d0631ba7b41878696d061c466b4187f892d0608ea734187ce9b602a683048531a0c37fc868304453ea0c2a64ba8309a936a0c2adc9a830ed93aa0cebf4aa833d6732a0c2e641b31454182429e5061bfe5941851c9a50616ee494187429c5061672514187db985068c82414182229f9060a8a5e4184d49b9061b524e4198a69d9061eb2564184e89990612a20e30a320c37fcf4837c812d20c2adcd48374411ece529061ba27241878894906081262418718909061d267c4184a89710613466c4185f8931061dc6274cba20c14c4a88304853220c37d4888305053c20c6374b083) (ReplayFast.packedGroup 5 0xa9939d8c2adca763052f31d8dfa44876372513ed8c2bd4bb63040d36d8c37d49b634e313ad8dacc4ab637ab132d8c2ce48b630fb73cd8c12f4b3630f3d34d8c110c936309fb38d8c37eca3630bfb30d8ca48c83630af33f58c27ccbd630bf33758c13c49d630b4b3b58c3e2cad630b6b3358c3f6c8d636d3107665eac60a625ab185819aac61bfe4ab186f19cac617c652b187f198ac6134642b186d19f2c61f465cb187519b2c614264cb187499d2c614e654b186b1992c6092644b187299e2c6365658b1ab989a2c61e6248b182789c2c616a250b187f0982c6416a40b194919fcc60a4a5f3182219bcc61e824f31879e9dcc608920fb6ab98c14c4ce63338f2398c12c4f6630b112d98c2f4408116b31858192cc61ffa733187bd94cc609f66331857990cc613e67d3184fd974c6140e5230b698c14c49a630dff3a98c28e4aa630b773298c3a148a630a293c98d2904b2630bd93498c12c4926309d13898c28c4a26305133098c38c482630e213f18c3e8cbc630f513718c2e8c26814e3185819d8c61f7a5631857e998c6c462463186ed9e8c61fb65a3185799a8c617e64a3182039c8c617f6523182618110ac46305312118de0c4f8630de32e18c268cd8630f632618c284ce86305332a18da144c86304b12218c13c4d7a1783184c6960c61bfe6831851c920c616ee70318742940c61672603186be900c61f6e7fd1876697f46139a6fd187a493f46d7a277d1b6e895f461ba267d1a52091f461c627bd1826596f4612a234ccb5e8c2cc497a30b0339e8c3dc4a7a3292331e8c112c87a304433ee8c2bccbba3040702615b74614024dd182989d746166255d1874699746160645d1875c9e74609e259d182589a746142649d187099c7460a2651d184d1987461b4641d187d19fb4612c65ed187a99bb4613a64ed182199db461b6656d186a999b461fa646d185d19eb461e665ad185c69ab461d4a4ad190b19cb461c6a52d1872098b460a4a42d187a89f34617c25cd184b29b34672c64cd187a09d3461b5a54d1875699346148644d1870c9e346088658d182749a34613f648d186fd9c34617f650d185799834613e640d185f99fd4616565f5185359bd4613764f5186f99dd4648ce575187ac99d4616ba475185209ed4609b25b5187789ad461e3e4b5187349cd461fde535184f798d4609fe435187509f5461d3e5d51850f9b5461b3e4d5185cf9d5461f3e5551822f995461cbe455186af9e54616be595187af9a54615be495186ef9c5461fbe5151851f985460a7e4151879f9f9461d7e5e5187df9b946163e4e5184bf9d9461cfe5651823f9994616fe465186df9e9461dfe5a51825f9a946093e4a5186ea8387ae4a30b032928c37fcc4a318dd2128dce44f8a35b912e28c2bf4d8a30a392628d7044e8a30b772a28c7ec4c8a3097d2228c3d6cf0a30af32c28dff8438a568518298921461d1a705184c6941461bfe60518798901461ba27f91878897e46671e6f9184d293e461642779185e495e461b92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdff31b8c2ffc86e304af3eb8c95dc135d5d7186ff9b5c617fe4d7187ff9d5c61d725571a0b8995c61f5e457182379e5c614de597187639a5c608ce4971854b9c5c6091e51718767985c6583a0e6ea0b8c37fcfce30fff2f38d1404dce33a872738dc9c4ece325772b38c371ccce30bc72338c399cf4e309672d38c35bcd4e30dcf2538c897c84e1727187ff949c6082e6271a5809640284e304853e38c2634b8e30b033638c37fc98e30fff3a38c95dca8e32a7f3238c3dbc88e30b973c38c2fdcb0e30e8f3438c263c90e30eaf3838c25bca0e30dcf3038d640480e30f353fd8c12d4bf630d4f37d8c12649f6304b93bd8c14dcaf63047933d8d00848f63293f3dd8cd4fcb763044535d8c15149763) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfaf2078c11bcfee30a6f2fb8c3b1cdee3046727b8c2a5ceee309f72bb8c123ccee304af28b851dc61bfe7b7185ff96dc6a6e26b71aeb892dc613ee737192bb83fdaa6e3) (ReplayFast.packedGroup 0 0xf1e30dff2c78c2ffcd1e30fff2478c3ae4e1e347712878cdeacc1e3))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| pos 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 15 (by decide))⟩⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩, ⟨⟨(sz.scStep1C 2 (by decide)), (sz.scPropC 2 0 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩, ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨⟨(sz.scIncC 10 3 (by decide)), (sz.scPropC 11 2 (by decide))⟩, ⟨(sz.scPropC 11 3 (by decide)), (sz.scPropC 12 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 15 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 2 (by decide))⟩⟩, ⟨⟨(sz.scIncC 16 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩, ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩, ⟨⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩, ⟨(sz.scIncC 19 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 19 (by decide)), ⟨(sz.scPropC 20 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨⟨(sz.scCapC 21 (by decide)), extraU0⟩, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b28 : f 28 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = false) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 57, 65, 78, 85, 87, 152, 174, 212, 214, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 47 ||| 2 ^ 57 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 212 ||| 2 ^ 214 ||| 2 ^ 236).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h57 : (2 ^ 57 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h236 : (2 ^ 236 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h47, h57, h65, h78, h85, h87, h152, h174, h212, h214, h236]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b28 b32 b39 b42 b43 b76 b87 b106 b107 b118
