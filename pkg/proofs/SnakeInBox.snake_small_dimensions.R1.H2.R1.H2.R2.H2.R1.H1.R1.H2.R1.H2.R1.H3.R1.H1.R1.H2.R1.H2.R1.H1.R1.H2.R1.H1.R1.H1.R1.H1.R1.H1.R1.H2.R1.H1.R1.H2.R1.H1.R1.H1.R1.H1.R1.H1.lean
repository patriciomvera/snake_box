import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 40133315338247) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (leaf 44531361898505))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 47830836387863) (leaf 47830433718279))) (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 3959660571)) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (.fork (leaf 6107160603) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 14698127515)) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 34636696870935) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 55528088969221) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 97318121824393) (leaf 128104984289447))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 128104447385737)))))) (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770743823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105872015)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622097) (leaf 35737416605713))) (.fork (.fork (leaf 106114751783081) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 65425170161715) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)) (.fork (leaf 1630279) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 118211393167559)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729796874311) (.fork (leaf 57729796874309) (leaf 57729796874249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 128107668906181) (leaf 137826103698209809360273604)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 130306960629957) (leaf 130306960629901)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (leaf 122609439695047))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (.fork (leaf 1712209) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 132506252353741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 64327672045651) (leaf 64327135158341))) (.fork (.fork (leaf 64327672045637) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 1761367) (leaf 65427317907539))) (.fork (.fork (leaf 65426781003847) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804653084887)) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 1826911) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 144476007398866557538582686)) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))) (.fork (.fork (leaf 123710025179297) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 6913040483)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (.fork (leaf 65427989127267) (leaf 65427854876711)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 1941613))) (.fork (.fork (leaf 68726792429613) (leaf 110016824881924623630630988)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361578709332567638062) (leaf 132507192058063)) (.fork (leaf 140203907735759) (.fork (leaf 132507191861423) (leaf 131407143362735))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 136905775440087) (leaf 151729562424653919393988822))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562424653919393857718)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 70926621139061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440393785)) (.fork (leaf 70926621139049) (leaf 66528440295481))) (.fork (.fork (leaf 70926621122665) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554777) (leaf 136905641107641))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615675) (leaf 8255135803))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 16846119099) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 68727732019261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (leaf 141304224686273))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (leaf 4260103))) (.fork (.fork (leaf 4276487) (leaf 4309255)) (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4227349) (leaf 4276501))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (leaf 4227357))) (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (leaf 4325683))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4358455)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4227397))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (leaf 4243797))) (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (leaf 4260191))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (leaf 4276583))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4211071))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4440469) (leaf 4407703))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4424093))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4522399)) (.fork (leaf 4424101) (leaf 4440485))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (leaf 4407727))) (.fork (.fork (leaf 4456879) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473271))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473289) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4538831)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4407767) (leaf 4456919))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (leaf 4407775)))) (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (leaf 4407783))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (leaf 4440565))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (leaf 1597579))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (leaf 1138779))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 1925131) (leaf 1138795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 1990667))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (leaf 1204315))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16644202616) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (leaf 1794083))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 131953475846196) (leaf 16308928564))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (.fork (leaf 15033917536) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 16644530296) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362894422)) (.fork (leaf 745539) (leaf 1794115))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16644595832) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 16309190740))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 123159664394326) (leaf 15772336214))) (.fork (.fork (leaf 131955757547606) (leaf 16309207126)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (leaf 131956428636256))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca91c78c5cdc51e308911878c369441e31f391fb8c38ec5ee30d3b1bb8c2fac4ee3091b1db8c321c56e3174719b8c7fec46e30b6d1eb8c240c5ae30ab5057a4d5c664e2257193388e5c617d6297185c38c5c65c02217186818f9c6198e2e71850d8d9c6130e33809338c33ec74e317471538caf441a0532718fb8889c6112e21b09e38c5dc458e31f711a38c3bc448e309f11c38c2d2450e31fc91838cdf8440e317dd1fd8c7cf45f630bbd1bd8c36f44f630ebd1dd8c8cc457630b8119d8c22a447630ca91ed8c3a9c5b6308971ad8c5cdc4b6309b71cd8c7edc53630d0118d8cd2c443633e111f58c2fac5d63085b1b58c2a244d630d291d58c7cb455630b6d1958c261c45631f7d1e58c286c59630cc704814d2c61cda24b18fbe8e2c6120628b18ba38c2c63e8e20b185f58fcc63fd62f31871d8dcc61cf62731857d8ecc62e722b3186ba8ccc618aa0bb49198ca8447a6326311698c9f446a630cfb1298c2bec72630beb1498c7fac62630b871098c7d1c7c632e011718c240c6c631f7d05b7498c63ee23a3184318a8c6118a32318662888c6145e3c3185078b0c65c02343185c3890c62f0e383185f58a0c63fd6303185dd880c612763fd19fb08bf46133237d1859485c524fa32d911de8ca34457a33ad119e8cf74447a3311117004f7463ee22dd1864a8d746152a25d1852b8e7463eea29d194888c7461bf621d185448fb4617d62ed186948db463e5a26d1864382db275a30e6d1568c7df465a309031168c5d1c79a30beb1668c2e1c69a32e011268c225471a30a9505da4a3463ee230d18fd1883461b3e3f518fcf8bd4612ae375185b789d46121e3b51862f8ad465c02335185c388d462f0e3d518fc38b54617d635518ff5895461836395186438a54612763151852d8854614763e5185448b9465b0236518556899461b5a3a51864f8a9461bc632518bac8894616723c518b9c8b1461c4a3451855289146142238518fa78a146130a305186988814619863f9186648be4616e637918bb989e4611a63b9185698ae4610d6339185b588e4611463d9186298258a5b231f711ac8c26644b232b111cc8c255c53230b6f18c8c243c43232e011f48c7fa45d230b871b48c5e1c4d231f871d48c2fac55231feb1948c306c45230bbb1e48c321c59230b7b1a48c2fec49230a5b1c48c23ec51230a891848c7cd441230d291f88cb6045e230dad1b88c33544e230cf51d88c28947a412b118fb88cc466222231197008f446112a2d11854a8d44614ae251194888e44645420a889488c844410b5311185c38844617d63e118ba38b8463efa09029b08c2a244c230d291d08c7cb416d92a118fb88c8461d02221185708f04613c22c1187808d0465c0224118bc38e0463fd6281185bd8c04617f6201192c08ff8619ea2fe186d6833526fc30d0313f0c5d1c77c31f4715f0c231c67c30cc711f0c2fac7bc31feb16f0c306c6bc30a1b12f0c37ac73c3085b14f0c30ec63c30e3b10f0c26ec7dc30d7b1770c7dec6dc30dfb1370c2e1c75c30e471570c371c65c31f1b1170c39ec79c30afb1670c249c69c31fdb1270c21ec71c309871470c218c61c31f631070c3b3456c13f618fb88bd8610c63761866289d86158a0b389db0c294c12c52b618fb88cd865842236193d08f5861c1e2d6184d38d586192e256184878e5861512296186948c5863e5a216196c08f9862f5a2e6185128d9863efa26618b898e98668c22a6185228c98614b2226184ac8f1862e822c61853085e0268c328611230c5e9470c30a450b8a4a18614323061860c88186163a3fa18bc08be863f3a37a18408829d24f431f711dd0c868457430e8119d0c2b8447430ee11ed0c27845b430f011ad0c96044b4317391cd0c33d453430dad18d0c206419a921a18fb88fa8654422ea185448da861a5226a196508ea86112a2aa1854a8ca8616de22a18f968f2863efa0bb49650cb60469430dad1250c39b4714317ad1450c289461432d211050c7fa47e4308191790c2c746e430cd51390c2df4764320211590c7cd466430cf51190c29147a430d390b8a4b4866302352186f28948614b2392184ac8a486704231218ba0884862e263e218bc08b8863efa36218f88898862e423a218f9a833d254431f711910c3604444308091e10c9e0453812c218f948d08611522421852282962704317151410caf0460430aa51ce0480863fd23fc1840c8bf062f0237c1858e89f0610223bc1842a829d257830a5919e0c25644783085d1ee0c5d045b830b1d1ae0c5e044b8308d505ee4e70615460dc294e0c7dc46383218110e0c2a247d8309811760c7c5c6d830c971360c315c75831fd71560c24dc658309011160c2ca4798308cd1660c273469830a451260c235c71830b371460cd50461830b1d1060c31547e83081917a0cc6046e830aa513a0c2e9476830dc315a0c7df46683172d11a0c2f747a830b6d16a0c39d4176935418548895062e3a39418bbe8a5066c823141852c8850618ba3e4186088b9062e5a0a749b20c23b44c830d691d20c5fa454830d971920c261444830d251e20c330c58830d311a20c7fe44883178b1c20c7e2c50830ad31820c7f4c40830d2b1fc0c20ac5f030aed1bc0c39541099278185568ee065b022b8190c08ce0616523d8091c0c304414e93d818b9682db25b030d291ac0c22b416d925818fb88e60615c2298184f082bd263031759059c486063ee23e8186b38ba0612ae0a889b40c5cdc4d0317fd063b4ea063ede2a818bfe8383a650308011140c5ffc79030af71640c287c180134819b0089206610238009c40c2af45103173d058e4c206170e208185f58fc06190e2a009780c20046e0317711380c7ffc76030b771580c3abc66030bef1180c2cfc7a0317f11680c30046a030c731280c274c1da5390184768a4061daa310184ca88406109a3e018fa182bb25c031f3d10004d806198e2601850d8e806130e2a018b9687db264030deb1100c386c78030beb1600c246c680317471200c311c70030b031400c240c6003175d1000c3af41639) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d317dcc2b4c6f7309d313dcc7f4c77731f3315dcc312c677309f311dcc2f2c7b730e2b16dcc31cc6b7317d312dcc5fc47373373914dcc5f3c63730cc310dccd2e47d730c01175cc28846d730955135cc20847573084d155cc264465730b89115cc26b479730c53165cc2c941dc934b98fc0892e617c238b98bc08a2e6132230b98bf5882e614223f398ff58bce611b60bc89b9cc3be44e7309e91d9cc2fa4567309111f1c4cce62ee2233984768f4e610522d3996ac8d4e62fe225398fee8e4e6147a293986398c4e615da213984e982caa7c730801171cc5dc46c7308ed131cc7e8c747332d9151cc7f7464730a3d111cc2bb47873092b161cc34ac68730b2b121cc234c70730ad3141cc274c60731f33101cc312c7fb30acb17ecc27cc6fb30bcb13ecc31cc77b3176b15ecc2e4467b3099111ecc2fa47bb317f116ecc5f546bb30bd512ecc5e2473b30b8914ecc262463b30a2110ecc32347db30823176cc2e0c6db30923136cc213475b30963156cc2a4c1dc932d995cc88b6610023cd987698b3661be634d985a589366165638d997ac8a36617d230d98600883661caa3f5986ca830d25eb308ed1bacc25544eb30ae91dacc30d456b3099505764cd66179223599e2c87d6a7ab30beb13684b5662ee235598476895661052395985728a5662fe231598fd98856618e63e5984698b96613a6365984358996616563a5984518a966194632598fa1889663f060aec9e2cc2fac5de12c598fa98d1664e92245984698e16618a6285984358228a60b30a61062c481663fb63f99860d8be661d0e3d809bccc2ed44f332aa905434ee661a7a1f1895ccc274c4531339986f588e6612c217809eccc5db45b330d711accc3a1c4b330c1b05cd4e6662eda299985f58321a63330b8d10ccc258c7d3309ad174cc2dac6d330ad3071549a662eda3a9985d18aa661d0e3299860d8209a453317711e4cc32cc59330c73124c4d2663fc217f0924cc5fc471331fe104c84a266100230998bb8882663f623f198bd88bc663ea23719846889c661c623d009d8cc2c842f012b198bc08cc662e220bc8918cc7dc47a330863168cc5ffc6a333969128cc231472330cc5148cc219c62331f97108cc21bc7c333af1170cca8246c332609130cce02474330a45150cce7a464332fe9110ccfd8478332ce9160cc340c68331747120cc231c70330beb140cc306c60330deb100cc7f6c7fd3308904ac4bfa65a5237e9864c89fa61a063be98ba38afa617d633e986f588fa611363de985c38b7a62f0235e99294897a61cd20b1c9cf4c8ba453d32d2918f4ccda443d30d031f74c5d1c5dd308c71b74c2fac4dd30c1b1d74c37ac55d31fdb1974cb6a42f0122e99fb08f3a66ed22ce997008d3a6170e24e98bc38e3a617d628e98ff58c3a62e8e20e9864d8fda612062f69855a8ec226ed30d0313b4c296476d308c715b4c306c3fb53369970088da6170e3d6985f58b5a6177637d09ab4cdc244ad32d29062c4e5a62ffe296992048c5a6142e2169851b8f9a6137e2e6997248d9a64252266996948e9a62e5a2a699b948c9a6415222698bc08f1a671522c6992948d1a6163a246987348e1a610aa286985228c1a63ee220699ad48fea667522fa985448dea64c2227a987438eea618362ba98fed8b6a26753085b11d4c2fac7b530bdb16d4c25841ab135a98fb8896a61d3a39a997548a6a6151231a9842d886a617d63ea986438e0225d5326111b54c20444d530a871d54c29d455531feb057d4caa610b622a985f58f2a6190e2ca987138d2a616da24a9860a8912271531f711454c226c61533a49064d482a63ee23f2986f58bca65652081a9b94c7dc44e530b871d94c7e1c56530beb1994c306c46530c871e94c296c6c212d2984d08d4a611420ef49294c2a44725308191494c377462530c91077a484a647123e2998648b8a61a5236298f96898a64c223a2986438a8a6150e32298743888a61b0e3c2985f58b0a63fd63429860d890a61236382986f58a0a616763029865d880a613763fc985c38bf2612b637c9857d89f26124e3bc98fed8af2618f633c9852288f2673923dc985ce8b726729235c9862c897266e1217809ce4c218c53930b1d18e4c7d74439308dd1f64cee245d930ef51b64c7dd44d9309e51d64ce324559317811964cdc2445931f211e64c7c4459930c591a64c358c509124c9862a829d2719308111e244a326128617129864c7dc441930a891fa4c216c5e930beb1ba4c321c670127498fd18ed263ea62b4987698cd2611a6234984e98f52610d62d498bb58d5263e46254985c18258a72930b9d14a4c3a7462930d9d10a4c31647c930d41053a4b9263ee2364986fd8992617f63a4985f58a9263fd6324986438892618b636109e24cfc2458930d491a24c2d0418b12449874e8e126133a17129424c5e9460930c851024c7ee47f130d7917c4c25e46f13171313c4c3ad41a913b89851285c5257130b9d19c4c7d74163923898fb88f626148a2d8995448d6264c22258985448e62610b62989862d8c62614b6218985f58fa263fd62e89860d8da2617b6268985fd8ea26103638889544c321c65130e871144c2fac79130c1b1644c37ac69130dfb1244c7f6c711309591444c2964611337091044c5d042f013f0984088bc261d820d489b84c34844e131721077a4ec2615222b098fba8cc2615ea23098650832427a1317471684c7d1c6a130beb1284c7fac72130deb1484c2e1c62130afb1084c5e047c130b1d1704c5df46c13085505da498261bf63a09997882fea54130c871904c261c44130beb1e04c286c58130b871a04c331c69e1240991e8885c270130b2905b64a02667e23009864a88026152a3ff187078bfc67ba237f18fba89fc66de23bf18ffd8afc612360d3a99f8cd5c447e30e291ef8c93c45be32ef11af8c2fac4be30b871cf8cb80453e30d0318f8c331c43e30a1b1f78c261c7b012ef186438f6026de308911378c369411713af1871d8abc6127632f185f588bc63fd63cf18ba38b3c62f0e34f197008340a49e3) (ReplayFast.packedGroup 6 0x2994915ac35a47c693cb584e98b2d6169634b585958ed62496b17711c5ac7e8c516b0cb3185ac292c416b176b1f9ac2e445e6b09631b9ac294c4e6b0b831d9ac7f14566b0ca3199ac3b94466b086b1e9ac39ac5a6b08c91a9ac234c4a6b0bd31c9ac372c526b092b189ac5d2c426b3901061a4f8d62ffe2e358baf8d8d612c2263584dc8e8d646322a35862c8c8d63ffa25e8911ac5f74786b0961161ac26e412b134358fb8890d617b638358fed8a0d617d63035860d880d610b63fd587438d8425fab08011beac23b44fab1fa31deace15457ab1fc919eac5c9447ab0d111eeacd3545bab1fdd1aeac28f44bab0aed1ceac24ac53ab0d2b18eac2cac43ab1f2b1f6ac234c5dab0ad31b6ac274c4dab1fd31d6ac312c55ab1773196ac5dac45ab17d31e6ac300459ab0a21112a4d356100224d584768e35652aa28d586008c3563ea620d586698fd562fa62f55962c8dd5611a6275585698ed563fa62b5586618cd563e86235585f98f55613e62d558f958d55617d2255585768e5561b52089894aac200462ab1fa310aac23a47cab0b69172ac28846cab22d9132ac274c74ab1f73152ac292c64ab176b112ac332478ab0ead162ac258c68ab0a53122ac7f141dc9385584008a15666723055964a881564f2a3f95962c8be56752a37958574830024f2b08011dcac7e8c572b0cc319cac5d0c472b2e951ecac30045b2b1f531acac3b4c4b2b08d31ccac274c532b086b18cac5dac432b09631f4ac294c7bf12e9585b48da56122232d8934ac2fac17b53a9584008aa5658b23295902288a5618023c9584e98dd12592b08011a4ac23b4492b1fdd1c4ac28f4512b0aed184ac2cac412b1f2b1f8ac274c5e2b1fd31b8ac5f4c4e2b374506004ec5610022b158bb88cc5611da23158fd18f4562ffe2d1585a48d4566672251595928e4561062291584588c45618e221158be78f85619862e159fb28d8562fba26158fee8e856147a2a1585768c8561256221586958f05616562c158b958d0563e56241584698e05615a6281584e98c05617a620158fe98ff961ce62fe586258df9610d627e58bc58ef9618e62be58bb58cf961d1623e58be98f7962fe22de592728d7961ad225e591728e796124a29e584748c79617f221e586008fb9617722ee585f08db9619a226e586e28eb963f122ae587728cb961a5a3d909172c5ffc79cb1f0f1672c26e469cb205904ac493963ff238e58bfc8a3961cca30e585dc88396188617229fb2c5dc45ecb1fa31bb2c5ffc4ecb2c591db2ce29456cb2ca519b2c7c3c46cb2fa51eb2c7fe45acb17f91ab2c7e944acb0e651cb2c2c9452cb08a318b2c21ac42cb0c6b1f32c234c5ccb0ad31b32c7ecc4ccb0c8b1d32c35ac54cb09731932c362c44cb0aeb1e32c5fc458cb0bb91a32c258c48cb0ad11c32c310c50cb0d2d1832c304c40cb0e791fd2c33643f112fa584008de961ad227a593528ee961cba2ba587748ce96180223a584dc8f6963f022da58bc08d6961bd625a5870d8e69617d629a5848d8c69617b621a586238fa9618b22ea584ac8da96173a0b1c9352c8114754b09d31552c5ccc654b22991152c2004794b082105884b296100234a58492892964af21ff89c52c7e8c514b0b8b1852c5e2c414b08d31f92c2b4c5e4b086b1b92c2dac4e4b08a31d92c314c76c12b258bff8cc966b8a232586b48f496678a2d258baf8d4966cf225258f878e496424a29258fa18c49658b225449092c23b47c4b17ff1712caf146c4b22991312c274c744b0b4b1512c272c644b0b2b1112c8114784b0aed1612c330c684b171d1212c7e0c704b09951412c5f3c604b0c351012c28647f8b098d17e2c2c746f8b0d0d13e2c2e1c778b092d1eac4af161422335899e2c2004478b17711ee2c23b45b8b17ff1f624d716100225c58bb88e71611da29c58bff8c7164c0a21c593a28fb163fba2ec5851e8db1615da26c584958eb1616562ac58f958cb1611a622c584e98f3163fa62cc58f998d31618e624c58be98e3162fe228c59a5c8c316180220c58baf8fd166cf22f458f878dd161222229893a2c5ffc768b175f15a2cde14668b17cf11a2c330c7a8b2c5916a2c95146a8b36790f8749516100239458bb88a516548a3145872a88516550a3e459e428b9161222364584e98991618023a4586598f9e2548b08011922c5dc4448b20f91e22c5fc4588b20451a22c274c488b0cb31c22c8a64508b34b91822c24441801204584768fe1616562f8585358cde26f0b080113c2c23b4770b17ff15c2ccd64670b0a1111c2c22447b0b1f0f16c2caa146b0b229912c2c274c730b0ed314c2c2d2c630b0b2b10c2c29ac7d0b0aed1742ccc146d0b09951342c3004750b0955061a4aa161caa32858fa188a1657323c858fd18b2163ffe348585a5892162f96388587558a21614d63085861a8821616ba3f0584518bc163e463705867e89c1614a63b0587068c662560b1f4305ae4cc1611da23058fc08f4161b2a2d058bc08d416186a25058bf58e4161caa29058ff58c41615da2105855d8f8163f062e0585428d8161a861f229302c5ffc740b26791502c5d7c640b28f91102cd9e4780b1f0f1602cb7e4680b0b691202c5da4700b23591402c2f24600b0a111002cae647ff3080117fcc23b46ff30ed313fcc5fcc77f30b2b15fcc300467f3089911fcc2ea415d93df985c18328a5bf317711afcc23b44bf317ff1cfcc8b6453f309d318fcc31cc43f30d0b1f7cc292c5df30bab1b7cc5fc44df322991d7cc7f8455f317c5197cc5f6445f30c391e7cc276459f30ad91a7cc3b9449f31f1d1c7cc294c1af928f986618c3e658b22378907cc23b47ef31fb317bcc31cc6ef308d313bcc274c76f3086b15bcc2cac66f322590f9148de610023d798bff8b5e66cf235798f87895e611d2397986008a5e63f0231798bc0885e678b20dea9f3cc31cc5cf334b90bf84d9e611223358933cc200474f31771153cc23b464f317ff113cc7ffc78f30d3d163cc7f7468f30a3d123cc2bb470f3092b143cc34ac60f30b2b103cc7cac7f73))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde106a4498f6547a17709d1ec90f42ee12a3d85a48c8f61162223d87528f0f617922c3d8bf88d0f61422243d85c88e0f61322283d8bea8c0f62f12203d84c4832327fbb1f7117eec36e46fbb2fed13eec987477bb28dd15eecd17467bb095111eec35447bbb1f2716eec5e5c6bbb095712eec3b5c73bb0d9714eec3a5c63bb0b2910eecd3747dbb0a59176ec3aa46dbb0a69136ecd57475bb0beb156ec32ec65bb0b87116ec321479bb0b1d166ec2b745be134dd86b4893762fd238dd97ae8325a51bb1f71186ec338441bb09e11faecad741acd2f5d92d68dd761a22275d849c8ed7611fa240895aec7df466bb172d11aec2c0c7abb087516aecaaa43e8d355d8bb8895763f46395d86438a5762e8e315d85b68857616063e5d86818b976125a365d873e8997611fa3a5d86098a9761bb2325d84b1889763fc23c5d87498b1761d5a17f09a2ec7dc448bb08631c2eca67450bb0c2d182ec3a7c40bb09cf1fcec2ca45f3b0b6d1bcec321c4f3b09871dcec2fac573b0a1b19cec37ac473b0b871ecec331c5b3b3fed1acec2c0c4b3b09591ccec5df46c39299d934e8c67616523d6c90cec34447d3b0c01174ec25546d3b0931049049a7616523a9d984e8aa7614c2329d84ac88a7618323c9d870c8b2763e9e349d86a789276191e389d9b948a27614d20b1c984ec7dc4413b08631f8ecb4745e3b08c51b8ec33144e3b0e8f1d8ec5c54563b0c69198ec2eec463b17811e8ec2fac1bd52d1d9d368d4766ada251d9ff68e4762f02291d86478c476171e211d84ac8f8761cd22e1d9b948d87614320b1c930ec218c743b08e3150ec338c643b0d17110ec34dc783b085f160ec393c683b1fcf120ec82a4703b3fed140ec3564603b0959100ec31a477993fed853088e625fdb1f711bf6c218c4fdb0a091df6c382457db0b4919f6c38a447db2f6d1ef6c320c5bdb0e831af6c217c4bdb0e4f1cf6c7f3c53db366d18f6c22c443db0ea51f76c22145ddb0cbb1b76c2aec4ddb0beb1d76c7fac55db0d1b1976c321c45db17471e76c5fac59db0b6d1a76c2c0c49db17811c76c26d451db0db51876c258441db0c691fb6c5f4417812f6d9b368ddb67ada276d9d368edb66ada2b6d8bc08cdb612c2236d9cb6825627adb0d5916b6c258448d9356d9d36895b618d217809cb6c323c52db0da718b6c2a3c42db1f8f1f36c5fa45cdb25ad04074d9b614c2266d95368256274db206d04314a9b63fd2326d860c889b6181e3c6d85d38b1b6129e346d8767896b248db08631c36c356450db0a611836c5e0440db0deb1fd6cc8045f5b0beb1bd6c321c4f5b091305b64eeb610022bad8bb88ceb610a223ad86288f6b614a22dad8fc68d6b613aa088c92d6c2004735b177114d6c5fc4635b0e8910d6cdd147d5b0c011756c5cc46d5b1f811356c3654755b0be11556c3344655b09911156c5e44795b09411656c3234695b0a111256c27d4715b0bd51456c3aa4615b092d1056c21347e5b0aad1796c9cb44b19372d85308df324e5b20cd1d96ca734565b17531996ce8b4465b362d1e96c88b45a5b0c951a96c2a544a5b0e671c96c295c525b0a2f1896c2dbc425b1f6f1f16c37bc5c5b2e49047a4d8b61152262d86dc82962745b1fdb1516c306c645b0e871c04488b6485a3c2d93e68b0b610ce342d8fcb8a0b2485b09e71c16c275c505b0db91816c3564405b0b291fe6c29845f9b0b6d1be6ca664673127cd85948af32779b0c190bc04af3616da33cd9b8688f36130e3dcd90c08b736143635cd8663897363efa39cd86dc82c0a539b1f7118e6c7ffc439b0be71f66c2f5c5d9b17771b66c26bc4d9b17ef1d66c5cfc559b0a891966c36e4459b085b1e66c296c599b0beb1a66c306c499b0bdb1c66c206c519b0d591866cec6414b120cd8fb88fd363ffe2f4d85048dd361c12274d9f268ed362eee2b4d8bf78cd361b9e234d85148f53611622d4d86dc8d5361d4a254d9a5c8e5361792294d85308c5363eb6214d934a835627c9b0a911726c5d4c6c9b0e291326c2db4749b0c871526c2a1c649b0e871126c2fac789b1feb1626c306c689b0deb1226c7d6c709b1f1b1426c2bec609b1fdb1026c30447f1b338d17c6c9e346f1b238d0bc049e36112a3b8d854a8ae362f6a0b6e99c6c36e45841238d8f988f63617922d8d85f28d63614c20d5892c6c7dc4731b17ff14c6c7ffc631b0a1710c6c28dc7d1b0ef71746c21bc6d1b0e1f1346c26fc751b0e7f1546c5f3c651b0b291146cdc34791b0a891646c22c4691b0ea51246c2f24711b34b91446c7d6c611b0a611046c30647e1b0beb1786c2f6c1cb1370d842d89c3617d63b0d86438ac3612a60b6c9986c2004461b08ed1e86cec545a1b37291a86c82a44a1b17811c86c7e04521b34351886ca7d4421b2fd51f06cdfd45c1b1fdd1b06c28f44c1b0aed1d06c34ac541b0b2b1906c7cac441b0ad31e06c274c581b1fd31a06c38cc481b17d31c06c3004501b09551806c2444401b09211ffac24c45feb33391ba24dfd6100227f59f5a8efd618022bf584aa8cfd6122223f596fa8f7d63f922c7496fac23b46beb333912facaa1473eb3cb51ba24a7d6100231f58bff887d63e1e3ef5933a8bbd67d6a36f5860089bd612aa3af5997a8abd63f922d58997ac5ffc45eb36751e7ac5d7c59eb36351a7ac5dc449eb1f711c7ac35a451eb3775187ac5fc441eb0e891fbac2a245eeb3c59042d4ddd611da27758fd98edd610e62b7586398cdd611a6237585698f5d613a62d7584a58d5d61556257585958e5d6186a297584ca8c5d613722175918c8f9d615da2e75847e8ac126ceb22b5163a499d62fba3a75911a8a9d61032327584b0889d613723c7592f48356258eb08011a3acfad448eb0c011c3ac255450eb0931183ac384440eb09211fdac28cc5f6b0e331bdac24cc4f6b0d331ddac234c576b0ad319dac274c476b0bd31edac7ccc5b6b094b1adac34ac4b6b24b51cdac7f2c536b0b9118dac30d4436b0ead1c804fad63f462eb58fa98dad61da626b5962c8ead611a62ab584e98cad62e86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcf18e9c5d3c43a70c8f1f69ced8c5da73fed1b69c233c4da70dad1d69c2b3c55a731931969c356445a709591e69c31a459a717811a69c5f0449a72a6d1c69c7fa451a70c011869c303c41a717e11fa9c344413212f5393a98dd4e105e285293a9ca14c76a7089515a9c2a5466a70a2f11a9c7dbc7aa70dad16a9c7eb46aa70cef12a9cc94c72a70beb14a9c5d1c62a70d0310a9c23f47ca73a811729c96b46ca70d111329c332474a709391529c24c417d132538fb88894e10b63c5385448b14e3e5a34538fbe8914e1606385396ae82ed250a727931829ca64c40a70e8f1fc9c96f45f270bbb1bc9cb64c3f75279384318ee4e10fa2b9386278ce4e160623938ba38f64e118e2d9385f58d64e1836259386f58e64e3fb6381c94c9cba4c63271fdb10c9c306c7d2708c71c814ba4e10023693930989a4e6e263a939db18aa4e7fda32939c0e88a4e12b23c938bc78b24e183234938bf48924e72da38938bc08a24e101e30938fc08824e1a223f1386008bc4e12620cc89b89c7dc44e2708631d89c220c56270e831989c393c462708df1e89ce0745a271fad1a89c37ac4a27081b1c89c2fac52270c1b1889c5cec42270a5b1f09c2a245c2708251b09c2f4411f1261384668e84e1b5a2a13846f8c84e3efa34809109c5ffc78271fff1609c375c68270c371209ceeb470271f571409c2ca4602717531009ce18c7fc70dad06ab4bf8e7bc637e38bff89f8e67c63be38bcf8af8e1bea175e99f1c5fd447c71ff50f8f4f78e2ffe2de38fff8d78e1cfe25e384cf8e78e17ea095e94f1c5ffc63c71fff10f1ce18c7dc70a7f1771c39fc6dc70d7f1371c2f9c75c70dd71571c2f5c65c717771171c3abc79c709af1671c5fbc69c70b3f1271c5cfc71c7099f1471c213c61c70dcf1071c36e47ec7316317b1c26c46ec72b6313b1ce07476c71f7d19004ad8e17b63363841d88d8e17d63d63850d8b58e1bd6356397a18958e2f3639639ff68a58e17a20e7098b1cd18c42c70beb1f31c37ac5cc72f431b31cffb44cc70bd11d31ca07454c7083b1931c286c44c7179b1e31c2c1c58c70dcd05b84d18e2e8e39029231c2ac42f0138638bb88a18e2ffe306394118818e4b863fa384ff8be8e142e37a3851b89e8e1dee3ba38fd78ae8e10de33a3870f88e8e1d7e3da384df8b68e3efe35a38bcf8968e2f9e39a385278a68e684631a3849f8868e6e463ea399918ba8e102a36a384dc89a8e3e1e3aa3919e8aa8e5e8632a385f588a8e190e3ca385b68b28e125a34a392d68928e11e238a386888a28e172230a384c88828e2faa3f238bf08bc8e13a20c8c9b91c2f6c4e4734351d91c2fac56471f5b131e4cc8e483a232384008f48e2ee22d238bff8d48e1692252387528e48e11622923931e8c48e2fe221239b368f88e11b62e239d1e8d88e697226238ff58e88e18022a238bf58c88e2f0e222384888f08e2f022c23933a87c3a684708cd1211cf20c7047372d0bb64a08e100230238bb88808e3f223fc384288bf0e14a237c3845389f0e2e2e3bc384cb8af0e10ae33c39dd688f0e1e1a3dc38fab8b70e125a35c39fe68f20a4b8717711ce1c7e8c53873ebd18e1cbb0c43873f431f61c5f3477792ec38fb88db0e10c626c384628eb0e198a2ac384338cb0e136e22c384978f30e1b722cc38b8a8d30e41fa24c3863d8e30e115e28c3848d8c30e119a20c386c385db27e870db91da14bd0e3ee23743842d89d0e3eb621bc9da1c5dc456871fa319a1c7ffc46872e431ea1cbe0c5a871fa71aa1c3adc4a870e2f1ca1c33c452870a6318a1c83f442870b2d1f21c20347b792e438fb88d90e10c6264386168e90e13ce2a4384eb8c90e1aee224386f78f10e1d3e2c4384e78d10e16da2443907e8e10e190e2843861f8c10e17d620439e418fe0e1bd63fec97c1cd20c6f070d6713c1c255c77071fb715c1c2dbc67071f4f11c1cc60c7b070beb16c1c2f6c6b070c8712c1c5db4730708cd14c1cff74193d318386f58860e10b63e838fad8ba0e7fda3683931e89a0e43023a839e418aa0e193e32839fee88a0e115a3a2c9e41c2334590709b11ecc4d20e3ee2248398418e20e19c2288384f08ad72610708631041ca40c7e070d1d1781c320c6e070a831381c7f3c760720fd1581c34fc660708cd1181c26c47a070e4d1681c5db46a07299905034940e6c0239038fbe82c0a52071f711881c800c42070a091f01ce00c5c0726031b01c900c196d2603907e8e80e48062a0385678c80e119a220386588f00e2eda2c039b968f66268073d1d1ff64900e46b2263c9c01c325450070a951801cf1f42e9d200392fe8fff641fa2ffd98fe8dff6192a27fd874a8eff619de2bfd8ba78cff65de223fd84668f7f613622dfd85f58d7f6140e0a4c92fec7ca473fb089714fecd0d46c5931fd8fb8887f645fa3efd87288bbf612a236fd907e89bf611ae3afd84668abf62eda32fd9acc825c245fb34351e7ec82a459fb3fed1a7ec9a741ab124fd84008e3f62ee228fd8bb08c3f63ec20990907ec7dc47efb37bd17becff746efb0c9513bec2a5476fb0a5715bec20bc66fb0a2f11bec27bc7afb0def16bec5d3c6afb0d8f12becf1f472fb2ef114bec2fac62fb085b10bec2a247cfb2611173ec20946cfb0d87133ec8cf474fb091b153ec383c64fb0c7b113ec2a942e293c7d8bb88b1f61692347d931e891f62fe2387d866d8a1f6747a307d850d881f614223fbd8bfd8bef611ea1f6e9bdec5cb4745927bd8bf0821a2777b177115dec7e8c677b082d11dec2bc47b7b0f0d16dec34346b7b0d9504e8496f63ee239bd84318a6f6118a31bd866285c52437b263d05444faf63ee22ebd84318daf610fa26bd863e8eaf615c62abd87718caf62fce22bd840b8f2f6106e2cbd86d78d2f6117e24bd85cf8e2f6179e28bd85018c2f6165220bd8ba38fcf6198e2f3d85f58dcf61436273d842d8ecf63eb62b3d84c38ccf64c7a3610919ec5dc47a7b0e89169ec2f446a7b2611129ec7cb4727b17f1149ec2a1c627b0d11109ec7fac7c7b0991171ec256c6c7b) (ReplayFast.packedGroup 6 0x98b19adc3a2c46b717b9063c4f56e2ee22d5b8fd18d56e3e8a255b863c8e56e78b6295b84c58c56e11a6092a90adc5dc47cb71fa3172dc896c6cb71f45132dc37e474b70c79152dc2e2c64b708d304c54896e58b63c5b9d4d823b258b708011a2dc24ac48b70d2b1c2dc2cac50b71f2b182dc234c40b70ad31fcdc274c5f371fd31bcdc262c4f37178b1dcdc5dac573717d319cdc39e447371ff91ecdc93ac5b370ed11acdc20fc4b370b3106004e66e11da299b8bff8c66e3f5e219b875f8fa6e49d62e9b8bb58da6e13a6269b85958ea6e3fba2a9b851e82bb2653708ed114dc28f47937202b164dc2bb46937092b124dc2cac71371f2b144dc234c613709d3104dc7f4c7e370e73178dc382c6e370c73138dc5dac763717d31ff54ac6e1002331b8bb888c6e3f463d1b8fff8b46e7fd6351b87728946e7dd6391b8be28a46e3f8a311b8bf88846e12c63e1b85968b86e1a22361b85c88986e13223a1b85ea8a86e2faa321b8bf08886e3eb23c1b86008b06e13a2341b851c8906e1c72381b85868a06e1442301b86498806e109a080c9ff5c20045fd717711bf5c7e8c4fd717251df5c7e9457d71f2519f5c8a6447d717f11ef5c258c5bd709111af5c7f644bd70d2d1cf5c7f8453d70c0118f5c2b6443d70c410fc44fbae2ee22eeb8fd18dbae1dca26eb8be28ebae3f8a2aeb8bf88cbae12c622eb86888f3ae3e262ceb84c88d3ae3eb20e389275cec943f4538eb8bff8a3ae1d0a30eb85c2883ae2eca3f6b8fb28bdae11ca376b843289dae12ca3b6b8bc28adae130a336b86c288dae1a463d6b87118b5ae4c96356b90b5895ae182e396b861b8a5ae15ee22aa98b5c306c14b5216b8fff8f9ae60d62e6b93d58d9ae2ea6266b86dc8ceaa74d71f711535c216c64d72a011135c3a1c78d70c1b1635c2e6c68d70d711235c2dc470d708b11435c2f441511306b9bd5881ae3fea3fab84b38beae1cae32aa9bd5c7ffc4f570de71dd5c375c57570b7711554ceae6b5623ab85b08f6ae114e2dab855388aaa6b570b2912d5ceaac73571f9114d5c5c5c63570a9710d5c265c7d5708571755c395c6d5717d71355c38dc50e53aab9f958aaae12ce32ab8bdb88aae4056314a9e55ce07459570d591a55c256449570e1b1c55c29a451570a191855c246c41570c47058e4fcae3ee22f2b99158dcae1302272b86c08ecae1ca22b2b84a88ccae3e2e232b841b8f4ae1a6e2d2b86cb8d4ae1d2e252b98c98e4ae6256292b85d08c52a62570e711095c35647c5709591715c266c6c570a691315c286474570beb1515c2e1c1639322b9ee9888ae61963c2b92158b0ae18ce342b86db880aa4857282b1c15cfd2c5b95282b870b8c0ae13ee202b84008ff2e11da2fcb8fee8df2e147a27cb8bd08ef2e3f422bcb85768cf2e180223cb8f958f72e3fa617d296e5c20046b97177112e5c23b47397319314e5ced8c63972e4b10e5c7f747d970a3d1765c5e846d971fa11365c7f5475970aed1565c24ac65971f2b1165c234c79971fd31665c7ccc699717d31265c3004719717611465c7d841b2130cb97a58832e143a3f4b93c982f3a5e97274b1ba5c36dc6295274b95a58ed2e13ee314a95a5ced8c6697319311a5cb92c62953d4b9b008b52e6902354b98408952e1a06394b8bbe8a52e1dba0b1c98a5c2b5442971fdd1f25c28f44f152e4b845b8d92e703a1f369325c5ffc74971fff1525c7c5464970a671125c315c78970bb71625c35bc68970bef1225c7fbc70970a1f1425c247c60970b4f1025c263c7f171ff517c5c5d4c6f170db9143949e2e11da3b8b8bff8ae2e3ffe338b857688e2e12563d8b86958b62e1656358b8b958962e3e56398b84698a62e15a6318b84e98862e17a63e8b8fe98ba2e1066368b8f9989a2e15663a8b87058aa2e1596328b861588a2e19d63c8b86d98b22e2ee6348b84f98922e1e16388b85e58a22e3f56308b84f58822e18e63f0b8bb58bc2e1996370b8be989c2e49fa3b0b97f18ac2e4426330b9fd988c2e7ce63d0b850b8b42e146e350b877b8942e3f5e390b84378a42e1c3e310b84df8842e1cfe3e0b8bcf8b82e2f9e360b85278982e16523a0b8baf8a82e46e6320b84a98882e2ee23c0b8fb88b02e3f46340b8bff8902e53c6380b85568a02e3f5a300b9b798802e17d63ff386f58bfce10b637f39c0e89fce15123bf38bed8afce1d1233f3841288fce17a23df38f968b7ce1bc635f38ff5897ce2fe239f384b18a7ce12b631f38749887ce1a923ef3877e8bbce1bc23f529b79c5dc44de71f711d79c5ffc55e70e5b1979c2f6c45e70bbb1e79ce07459e7081b1a79c306c49e70a5b1c79c2a2451e70e891879c209441e70bd11fb9c7cb45ee717f11bb9c5c544ee70d491db9c2a9456e70de119b9cfd4c3e1d237384008f5ce2ffe2d73858a8d5ce1372257394f18e5ce3e1e297385568c5ce1b5a21739e99824fa7ce70db91739c394c6ce71fff1339cdecc74e70a7f1539c35fc64e70be71139c2f5c78e717771639c5fbc68e7099f1239c213c70e70dcf1439ced8c60e731931c0e481ce118e0d029fd9c5dc45f673ec30fd14dece3ee227b39ed98eece19c22bb384f08cece1ace23b386dc8ad727b670b2916d9c7dc46b671fa312d9c218c7367386314d9c28b463670aad10d9c84cc7d6709571759c7edc6d670e2f1359c2dbc75671f4f1559c2e3c65670db91159cc2cc79670beb1659c5d1c69670d031259c23f471670e931459c378c12c530b38fd1882ce1bd63f339c0e8bcce3fb6373386f189cce18363b3384b18acce118e3333874988cce11fa0d029e99c96b45a670d111a99c26444a670cc91c99c5f845267093106004c4ce17d634629099c7dc47c670a911719c36e46c673dd31319cd74c74670d811519c394464670d511119c2404786708091619c3a5c68671f7d1219c5cb470670c251419c2c0c60671f471019c7fac7fa71f1b17e9c7cec6fa70e7b13e9c2bec77a708f915e9c5de467a7085d11e9c315447013dd38f948b74e6326362c9ae9c20044ba72f531ce9c2f3c53a7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b9787438ce5e17d623978ff58f65e18362d9786f58d65e1db6259785cd8e65e3fb6299784138c65e7d2e2197964b837fa7d2f0ba3174bc5e8c6d2f0a43134bc2c74752f09dd154bcffb4652f0e59114bc2dc4792f0ec104b44b25e1b72203a9a4bc5ffc492f09cd1c4bc37fc512f0b17184bc7fdc412f171f1f8bc2bfc5e2f0bff1b8bc317c4e2f0db91d8bced8c562f22bb198bcc64c462f3fed1e8bc25645a2f172d1a8bc7df44a2f0b031c8bc5d1c522f1f47188bc2fac422f1feb1f0bc2e1c5c2f1f1b1b0bc2bec4c2f09271d0bcd05c542f0b1d190bc3864442f17811e0bc3304582f0dc1053a4d05e1522241787348e05e10ba2817862e8c05e2e262017853a8ff9e144a0c1097f3c238c6fcf0ce313f3caf9c10bd3be78bb18218a57cf1f7119f3c218c47cf0c831ef3c345c5bcf0bff1af3cd19c4bcf26991cf3c5f1c53cf1fc718f3c209c43cf0a271f73c2fac5dcf1feb1b73c306c4dcf091b1d73c216c55cf0a9b1973c3a1c45cf1f9b1e73c7db459cf1f2d1a73ca39c151124e7860d8e39e1d0e2a009473c3b2461cf09711073c35c47ecf0b410fe84bd9e1486376794b38280a4ecf25671db3c306c56cf082719b3c5e8c46cf2e671eb3c2c0c5acf0d031ab3c5e7452cd256787438e59e7c0e1f6c94b3c7e1c62cf082710b3c2c747ccf0add05d14b99e10c6366784638999e198e3a67860d8a99e1436326784138899e130e3c678bd18b19e1c261f6c9a33c218c48cf08831c33c5e8c17fd286784318c19e10fa2067863e8280a7f4f0add058e4be9e1b0a37a7945d8a69a4f4f0d11049c4ee9e1b922ba7845688602674f0b13043148e9e10b63da784c38b69e151235a78f9687db24b4f0d611cd3c7e542e6929a78bb88c69e3f4621a78b8c8fa9e454e2ea785a28da9e2e8a26a787728ea9e18962aa784698ca9e12563c5a9153c5dc4794f17ff1653cd31c694f0c671253c2dbc714f09ef1453c37bc614f0c1f1053c387c7e4f0b1f1793c36e46e4f3c271393cd804764f0b031593c340c664f0e7d1193c27147a4f3c5b1693c80ac6a4f092b1293c2cac724f08d31493c274c624f0e0b1093c312c7c4f0c731713c3b946c4f3a811313c5c94744f17f11513c8a64644f1fe11113c7f6413b13c278bb88b09e3f46342786a68909e119a382786778a09e11de30279e2d8809e18863fc784958bf1e165637c78b9589f1e11a63bc784e98af1e17a633c784c588f1e18963dc784358b71e18e635c78bb58971e1d1639c78b918a71e2e8631c786618871e3ede3ec784b18bb1e2f7236c785e289b1e1dca3ac7853c8ab1e15a232c78bf888b1e16923cc78b928b31e750237e09a63c7dc4498f17ff1c63cbd1c518f0ce11863c2784418f0d671fa3c8ecc142d2f478bff8dd1e7176274790238ed1e182e2b47875f8cd1e2f3e234791238f51e54022d479b038d51e137225478f878e51e138a214694a3c2a24628f1f310bc04851e2ffe3e478bef8b91e3fba36479e2d8991e65363a4784958a91e1dca324784698312a448f08011e23c5dc4588f1fa31a23c5ffc488f0d4d1c23c2334508f093f1823cae1c2fbd204784318fe1e1b722f879dc38de1e2ec6270693c3c5d0c12c53b8785b18218a570f1fdd19c3cf16c470f202b1ec3c310c5b0f092b1ac3c34ac4b0f0b2b1cc3c5cac530f1f2b18c3c234c430f0ad31f43c274c5d0f0bd31b43c7f4c4d0f098b1d43c312c550f086b1943c38cc450f09f31e43c31cc590f176b1a43c3a2c490f17d31c43c5c8c510f17431843c330c410f09631f83c5ee45e0f0bc51b83cb6ec1dc9270794fd8ec1e6c0e2b078fb68cc1e67f623079ffd8f41e7fda2d0784ac8d41e1ab225079f038e41e1836290785cd8c41e16e221079803835c27c0f08631703c231c73f5360786438981e1d0e3a0785f58a81e1836320786f58881e17363c078fed8b01e7fda340785b88901e1ae2380784ac8a01e1ab2300787608801e154217809ffdc218c5ff70deb1bfdcc8044ff70beb1dfdc321c57f709130fb64cfee10c623fb8fed8f7ee18362dfb87438d7ee118e25fb8fb68e7ee12260b0294fdc7e8c63f70d4d10fdc23347df736db177dcadec6df70c43137dc5e0c75f70edf157dc227c65f70963117dcf16c79f73193167dced8c69f7092b127dcffb471f708d3147dc256461f70c4b107dcbdec7ef709c507724bdee164a377b8f9289dee199e3b7b8bf48343a56f709c519bdcf16c46f708011ebdc5dc45af708ed1abdc24ac4af70d2b1cbdc2cac52f7172b18bdc7cac42f708d31f3dc2b4c5cf709d31b3dc2f4c4cf71fd31d3dc262c54f70c4b193dc21ac44f70e331e3dc27cc58f70c731a3dc3a2c48f717d31c3dc3b9450f71723183dc257440f734bb1fddc3aa45f7722bb1bddc2a7c4f7709671dddc227c57770c9f19ddc80ac47770cc31eddc5ee45b770a791addc3b444b770ad11cddc3004537717f118ddc24c4437709551f5dc38445d77329b1b5dc27a4124126bb85f58eaee18362abb86f58caee3fb62cba915dcc64c79773b63165dcffb41ab134bb97ad892ee13f20c789c5dc5ffc667528bb8bff8c2ee1cca20bb85b28fcee14462f3b84918dcee6c76273b909d8ecee4a762b3b9c9d8ccee3e52233b8fdb8f4ee1dee2d3b9b168d4ee1b723192929dc27bc5db5393b951d8a4ee1dce2eda989dc306c40e5213b8fd38f8ee1d6e2e3b84178a8ea6c771771131dc37c474770bf1176d4a8ee6fb6323b9e2d888ee16563c3b84e98b0ee2ed6343b8b97890ee1dbe24ea9c1dc31bc50770bbf12754c0ee1d920a88901dced8c7fb7319317edcf52c64c137db96ed89f6e1b5e3bdb845f8bb6a57b708ed19edc20f447b70e3d05764f76e6272176a96edce76c6bb70c6f12edc2efc5db539db9ccd8a76e1b7231db956d8876e153e3edb87178bb6e49d636db8bb589b6e13a63adb85958f16a55b73b63196dcc64c45b73fed1e6dc356459b709591a6dc3aa449b70d691c6dcf52c51b708cd186dc856c41b73d5b1fadcf16c5eb7092b1badc5cac4eb708d31dadc2f4c56b7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c9f8fd58d27e13d6249f86398e27e1816289f8bb58c27e1996209f8be98fc7e70762f1f8fef8dc7e11be271f8fa68ec7e71d62b1f86d68cc7e685e0d3e918fc5ffc7a3f221f168fce87c6a3f361f128fcf87c723f211f148fc305c623f321f06ff4847e541e2c969f0fc2d845c3f321f058b4d87e2fce261f990f82bfa743f0c67150fc5c7c643f202b180f4887e2ffe3c1f8fd38b07e1d6e341f84178907e1b5e381f8fd78a07e1b723d6e980fc5ffc403f22571ff7c285c5fdf0ef71bf7c21bc4fdf0e1f1df7c3afc57df09bf19f7c37fc47df0a4f1ef7cf16c5bdf092b1af7c2cac4bdf1f2b1cf7c234c53df09d318f7c7f4c43df1f331f77c39cc5ddf0e0b1b77c312c4ddf0c731d77c5dac55df17d31977c93ac45df2a011e77c321c59df0a871a77cd81c49df0beb1c77c7fac51df08151877c26e441df0deb1fb7c216c5edf095b1bb7c7c3c4edf3fed1db7ce9ac56df17cf19b7c261446df3b770bef4f5be67f63e7696b7c321c2ed9356f86a6895be119a396f84e68a5be6cee316f93d7885be6cde3e6f8b8c8a9ba5cdf0d3d05ff4d9be2ffe266f84ff8e9be5b5e179e9537ce1bc64df0a9f1137c259c78df0e2f1637c317c68df089f1237cdabc193d386f9ae78a1be1c2e306f8637881be177e3faf85ff8bebe3fbe37af9b57834fa4f5f17e71dd7c36bc575f08bf19d7c2bfc475f0bdf1ed7cbabc1c7d2daf8bff8d6be6b9e25af860b8e6be3f5e29af875f8c6be1bfe21af8bef8fabe127e2eaf869e8dabe3fba26af851e8eabe78b62aaf90158cabe71d622af84958f2be1a562caf85958d2be2e5624af8f958e2be11a628af85698c2be13a620af85e98fcbe3fa62f2f8f998dcbe1566272f87398ecbe11e62b2f87058ccbe1896232f85658f4be18562d2f84d58d4be10d6252f87198e4be13e6292f87858c4be1096212f85e58f8be3f562e2f84f58d8be18e6262f86058e8be2ed62a2f86658c8be2fa6222f92758d0ba785f17471617c9aec118d342f8bb8890be3f46382f958d8a0be16b2302f9407880be1dca3fcf99078bf3e18c637cf85c189f3e2e463bcf86618af3e194a33cf84f488f3e3e923dcf9efb8b73e4f7a09909ae7ca83c4b9f32cf1ce7c36e4539f36cf18e7ce83c439f0b611f67c3b9c5d9f2acf058b4db3e18ce26cf84f78eb3e2e3e2acf90158f33a659f1fa71167c20bc741d3ccf8fb88b33e789e34cf9d078933e191238cf8fee8a33e78b630cf84958833e1a563f4f85958bd3e2e56374f8f9589d3e11a63b4f85698ad3e13a6334f85e988d3e3fa63d4f8f998b53e1566354f87398953e1c16394f86258a53e1596314f86158853e1e163e4f85e58b93e3f56364f84f58993e18e63a4f8bb58a93e1996324f8be98893e49d62a8e9e27c37bc589f253b1a27c7f74489f3c5b1c27c24ac509f0d2b1827c2cac409f172b1fc7c7cac5f1f08d31bc7c2b4c4f1f09d31dc7c2f4c571f1fd319c7c7ccc471f0ab31ec7c39cc5b1f0e0b1ac7c312c4b1f0acb1cc7c30ac531f0f0b18c7c2f2c431f1fab1f47c27ac5d1f0c731b47c5dac4d1f0ccb1d47c5f4c551f1f711947cac3c451f0e811e47c2b84591f0ee11a47c7d9c491f08e71c47c5d9c511f38eb1847cac6c411f09a71f87ca03c5e1f17fd1b87c3b944e1f3af11d87c38943e712b0f9d078cc3e192a230f854a8f43e11de2d0f8fb78d43e71d6250f958d8e43e7502290f86818c43e78e2210f8ba38f83e45322e0f85f58d83e1422260f86fd833d2741f27171507c7ca45a75320f8bb88883e3f463c0f8bff8b03e12c6340f86be8903e114a380f9a4c82762501f17711807c7e8c401f17ff1ffbc7e945fef1fc51bfbc5f144fef09631dfbc5fc457ef174319fbc3ab447ef0efd07494f7de10022df78bb88d7de5dee25f785ac8e7de15b229f78ff08c7de2fc221f78bf88fbde66ae0c00977bc20046def1771137bc7e8c75ef17ff157bc83dc65ef0991117bc376479ef0d11167bc244469ef0d7d127bc5f8c71ef17f1147bc300461ef0cd10fc4483de10023f778bb88bdde3fc237778bf089dde433a17f09dbbc5dc456ef1f7119bbcffac46ef0ee51ebbc5f145aef17f11abbc2d244aef0d111cbbc2a2452ef099118bbc2f4442ef1f2d1b1e4f9de76c62e77918b88aea6cef1f71133bc7e8c74ef17ff153bc394464ef0d51113bc7c9c78ef1797163bc3b5c68ef0a37123bc3a5c70ef08d7143bc5d5c60ef0b37103bc80ac7f6f3c5b17dbce3ac6f6f092b13dbc34ac776f0b2b15dbc5cac676f1f2b11dbc36e47b6f08d316dbc2b4c6b6f09d312dbc2f4c736f1fd314dbc7ccc636f0ab310dbc39cc7d6f0e0b175bc312c6d6f0acb135bc30ac756f086b155bc3c2c656f0bcb115bc31cc796f176b165bc332c696f17d3125bc93ac716f0b57145bc8cdc616f1f47105bc7fac7e6f1f3b179bc378c6e6f0c25139bc258c766f08f9159bc5d0c666f09830b9148cde1a063d378bfe8b4de56360c969a9bc20044a6f17711c9bc7dc4526f1fa3189bc5ffc426f08791f1bcb55c5c6f0e511b1bc25444c6f1f271d1bc5e5c546f0957191bc3b5c446f0a371e1bc8d5c586f0d4d1a1bc2334486f09cd1c1bc235c506f1757181bc2cdc406f202b1febc36145faf0c431bebcf16c4faf092b1debc34ac57af0b2b19ebc5cac47af1f2b1eebc36e45baf08d31aebc2b4c4baf09d31cebc2f4c53af1fd318ebcc64c43af098b1f6bc21ac5daf0e331b6bc31cc4daf176b1d6bc3a2c55af17d3196bc93ac45af17231e6bc5d0c59af0cc31a6bc258c49af17b91c6bc2f1451af0c79186bc29e441af0ea91fabc3b445eaf0ad11babc29644eaf0c011dabc5fc456af0d6919abc38445d39235784b88f55e49ce0b9a96abc218c6aaf2fa712abcd25c72af3be714abcbf9c62af17ff10abce95c7caf179f172bc7edc6caf0b6f132bca15c18bd3a578bff8a95e78ae3257870f8895e6c0225cc9e2bc5ffc58af30571a2bc2a0448af0a171c2bc2c5c50af0db913b34c15e2ffe20579c5d8fe5e2e5a2f9798408de5e3eda279786438ee5e150e) (ReplayFast.packedGroup 6 0x482184ee82f0ae04308632810c35c4c0430b712010dcf04ff830eed2fe0ce01cdf831fdb27e0c20ecef830c1b2be0c286ccf831fbb23e0c309cf78317152de0c2e8cd783090525e0c2e4c178573c1b16094f06163a63c186ac90f0612b27dc18760977061c321780b6e0c266c9b830bdb1a035d7061dda55c1856199706c58245c185d19e7062f8e59c185139a70617d649c1848d9c7061bd651c18fcd987067fda41c185b89fb061ab25ec186b89bb061d826ac0a760c2d0c12c576c184cd95b062f3666c185f591b0614367ac186f596b061076381cb560c3ac42f014ac1875483162e5831f4d044f54b062f8a17f0b160c218c85830bdb3e60c7f6cb983083b3660c2fac99830c1b3a60c286ca9830b873260c231c89830c273c60c2c74b1830ba33460c5e8c91830add3860c284c1c0550c1bfa0881fac183303f047650306193a0aecbfa0c5fd43e3d5f418fd19bd0617664f418bd99dd0611a657418fe999d061ad6474184b59ed0649d63f3eada0c5d54d6830dfd0fba52d06c682307eb9a0ca264a6830a310bd858d062f864341a8409f5069a825d4184319b5061a267f00a6a0c3ae4ea832e012aa0c2ef4ca831f3d22a0c2e1cf28317872ca0c7e1cd2830c4724a0c2face2831feb28a0c306cc283091b20a0c266cfc83173b2f20c2eecdc830c872720c36ecec8308872b20c296ccc830e1b2320c5c54f4830e252d20c7dc4d48308632520c358ce4837f012920c300cc48309132120c2db4f8830dc92e20c8604d8830e892620d1c04e8830dad2a20c327cc88355812220c5e94f0830ef92c20cffb4d083367f2420c227ce0830b8f2820c2714c0830c432020d5e04ff030d6b2fc0dae04df0308d327c0c7d0cef03086b0f9155e0649d66781877291e06497e7b81852596e0613a60a6ab5c0c23b497030d6b39c0c5daca70308d331c0c274c8703098b3ec0c2a2cbb030b2b36c0c5ee49b030aed3ac0c5ea418f155818bb89960617b2458185529e606466259818fa79a6062fe2498186619c6063f66518185399860611a641818fe99fa0610d65e8184759ba0649d608a2a740c5c54ed030d872b40c246c18f56681847691a0610d67a81873596a0611a66a8185e992a06125672818ff989552a50308ed3140c7e8c85030bf33e40c7fccb90308d33640c2f4c9903092b3a40c35aca9030e6b3240c2bb4890324eb3c40c258cb1030d8306515a20613a6488186519c2062ed624eaa840c7f24c10308cd2040d1804193d7f01843197c061ac66f01bd8093c06120677018ba395c0617d6670185c38b8028e0308cd05365ec062eba6b00ad80c2334193d6b01970092c06177a7301875e94c066402630185c390c062f0e7d018fc39740617d66d018ff5934061836750184cd9540617b6650185dd91406190e79018563964061c4e690186dd9240616f6710185fd94406110e610185a39040614b67e01847d978063e6a6e01843193806f4027601858995806144a66019a6f82db28c032d59044f5e8062e2a5a0184009a8063ee24a0184669c8067fda5201864f98806113e42019f5a9f0067bfe5c0185b69b006115a4c0190c09d0061b4a54018564990061392440184019e0061ce25801847a9a00616a24801852a9c00619aa50018be09800613424001982c8fffe18022fff87548dffe1b2a27ff861a8effe2fc22bff86a58cffe128223ff8569830ca7bff1f7116ffc39b46bff0dc912ffc5c4c73ff218114ffc29b463ff094310ffc2f447dff17fd177fc39c46dff217f0bd249bfe1d0a3aff97008abfe1b7232ff86de88bfe170e3cff8fc38b3fe188e34ff862f893fe17d638ff860d8a3fe123630ff84c2883fe1b0a3f7f84cd8bdfe17b6377f85dd89dfe14b63b7f870d8adfe3e9e337f85c788dfe7a7e3d7f9ff68b5fe184a357f8b8a895fe1d4a397f90c08a5fe17a2317f8738885fe140a3e7f85588b9fe4ada0c589b3fc7dc44cff08631d3fc344c54ff0913193fc284c44ff17151e3fc2db458ff0dc91a3fc860448ff0bd11c3fc39c450ff0805047c4c1fe139a0c5e903fcb6fc7f7f23bf17dfc2ca46f7f256713dfc306c777f1f8715dfcd0fc677f213f0f8f48efe1a2a3dbf850a8e37a5b7f0a451cdf4d6fe197a25bf859e82c72737f2e0114dfc36e4637f0b8710dfc7e1c7d7f0beb175fc306c6d7f0bbb135fc321c757f0a5b155fcf4fc657f176d115fc7db4797f33a7165fc8cfc2e2934bf85f58216a497f1fa31c5fc36b4517f0c9f185fc378c417f174d1f9fc258c5e7f174304514dcfe3eda273f8b898ecfe150e2b3f8ff58249a667f0beb05c348cfe774e1f709e9fc38a45a7f0d2910c04d4fe1a6a253f859a8e4fe3e82293f873085e02627f24eb0651484fe1bfa3e3f86818b8fe2e8e363f8663898fe17d63a3f850d8a8fe10b6323f84c3888fe2eda3c3f8fb68b0fe3f5a2ba69a1fc2c74487f0b7d1c1fcbb7c1605283f927583b92607f0c3d101fc24f415d93fdf858e8bf7e148617a29befc234c3ea527df85be82c7277bf080115efc24ac67bf0b2b11efc7cac7bbf08d316efc274c6bbf1fd312efc2ecc73bf17d314efc5ec463bf0c0110efc7f047dbf0c31114c4bb7e2e8e36df866389b7e17d63adf850d8ab7e10b632df84c388b7e2eda3cdf8fb68b37e115a34df90c08937e3f5a1f1e9c6fc36e4760d28df8be882dc261bf0801106fc3b4c7ebf17f317afc2cac6ebf3d5f13afcaf6c76bf089915afc7c6466bf09a911afc7da418013d5f84768b57e2fe6355f85958957e57b625549cafc5dc452bf1fc918afc20a42fe1215f8bff8f97e463e2e5f848e8d97e1a3a265f870b8e97e1a2e2a5f86378c97e177e225f85ff8f17e13fe2c5f90158d17e78b6245f8fee8e17e147a285f86dc8c17e1256205f86958fe7e16562f9f8b958de7e3e56279f9b038ee7e11a62b9f85698ce7e13a6239f85e98f67e3fa62d9f8bb68d67e3e66259f85598e67e1ce6299f84798c67e1c16219f86258fa7e15962e9f86158da7e1356269f84358ea7e1c662a9f84f98ca7e1e16229f84258f27e1796))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d1860e9eb461dda5ad185949ab4616da4ad1be689cb463fca52d18b8998b461d4642d186228250af9a31f712e68d5344d9a309012668c2024e9a30a9111e9553463ee264d1b130913462e2678d18b8a963461b9268d18544923468ea270d18bc09434618aa60d1aac890346d3227f51845a97d461aea6f5184ba93d461b5a7751b5a895d46738267519ff698d428ea308113da8c29d4b6a309c106a45ad4611aa4b5185ee9cd4612325351868c85e92c6a30d1921a8c2f74faa3090506d057546671a6d51858e93546165275519a0b95546148a65518fb891546152279519e17965461202695184049254698a271518b89945463f3a2380b0a8ce20c3ee141518fb89f94619c25e5184f087ed2dca30b19052c5394617426650bb28cc64caca30a451f3b599463ee24651b5c89e94613025a5186c09a9461ca24a5184a89c946632652518522989461652425184ac9f1461ce25c5185cd9b146ed427c90a628c2794dd217451a9c88940aa8a31f4d0fb35914617d64451860d9e14610b65851a8c88e39ad0a30b291281521464056705192759414658b2605186519014611da7f918fd197e4617066f918fc191e429f2308ed3bc8c7e8caf2370e133c8c5e0c8f234ec105765ee4616525b9184a28c55ad7230a4531c852e4617d67391842d94642a7237e9128c858e46fb2243919c5d91642fb2308952ec8c2a54ab216d91841293646110a7591845882a22ab231f7d32c8c5cb448a5459198c99e6463ee259919c418f9dad3230bb524c8c2db4e3230e75045a546463ee261918714906461a520a88bf48cc4cc10b55e91989982e1add231f712748c2604ed230d812b48c2544cd230d512348c3424f52309572d48c20dcd5230d372548c2404e52308812948c2024c5230a092148cc64cc9217c9184cd9724617366c9185f5932461836749185c395246118e43e0b248c218c892362a13c48c5d1cb1231f473448c331c91230beb3848c7faca1230a1b3048c276c81230c3b3f88c38ecbe230cbb3788c3c1c9e230b873b88c371cae231f1b3388c2bec8e2309273d88c261cb6230b1d3588c5df4962351113988c2964a62308cd3188c2734862308633e88c2a44ba230d633688c2c4c9a230ec33a88c5d64aa230c113288c2db48a2308753c88c2214b2230a6d3488c35d4922309753888c7ce41631511184319844616263416a088d7844fc2347210fdb578463ee26e11a15093846ce427611b308958468e420b6eb308d2844d42146118fa687f7af42309d32d08dc20411456a1185cf9928294231ff53908d5284a4231f713108ca19c842317473e08c331cb8230beb3608c286c9823085b3a08c261ca8231f6d3208c5db4882309493c08c2a24b0231fad05af5a0466c024811984090f82e0231f712808c218cc0231fff2008c30b4ffc30a2d2ff0c35dcdfc30def27f0c5cfcefc30abf2bf0c7efccfc30e9f23f0c7fd4f7c30b6d2df0c321cd7c3098725f0c2face7c30a1b29f0c2e1cc7c30cc721f0c2c74fbc3177d0581577863ee26de18431937863ffe75e18bf6957863fda65e1840e91786183a79e1877696786adc269e1861692786145a71e18b9f947861d3e61e18ffa9078616da7ee184c397b8614366ee1866393b861a0676e186fe8397aadc31fff3370dd6848dc37f613d70c2f9cb5c30bd73570d4b84133d4ae187609cb861b620e70a970c7df4c5c30c252170c7ffcf9c3095f2e70c37f4d9c30bf52670c380ce9c31f472a70c7facc9c30edb2270c2becf1c322bb2c70c25a4d1c30cc12470c3704954170e19e2d9438649d660e18421903861b0a0ca2bfb0c7dc4bec3676137b0c33849ec309e13bb0c359caec31ff515ae59d863ee2476184319ed8615225b61b7309ad8612ae4b6184809cd86101253618ffa98d863efa436185899f58616065d618fa39b5863fd64d618f8d9d5861cf65561857d9958618224561853a9e5861d9a0c54acb0c2004d2c3092b24b0c7cace2c308d328b0c7f4cc2c30bb320b0c5f4cfcc317b12f30c38c418016e61b330939863e3e766186fe959862fea47a0b330c7fd4c4c14661864e830d2f4c30ae52d30ce57cd4c308a32530c7ecce4c308d304355498616920a88b130c218c84c30a913e30c7df4b8c30b133630c289498c30b033a30c5d1ca8c31f473230c331c88c30beb3c30c7facb0c30a1b3430c216c90c31f7b3830c7c6ca0c30afb3030c261c80c363a13fd0c22d4bf432b5d37d0c2ed49f430ac106085de86175a0a88abd0c2564cf430edd068151e861a067ba18ba396e86198e6ba185f592e86143673a1842d94e86130e63a18fb890e8610c67da1858997686144a6da185b6936863f5a0a88bad0dc684ab43672122d05968613a6088aa2d0c7dc4f34342a12cd0d1c84f64169a18ffa926866c020d02b8d0c7ffca3430be730d0c2f5c834356a104cf5fa863ee25ea185b89ba861ae24ea186248c0eaed430edd189d55a863ffe66a1ad5091a8673c67aa1b1508218ab54317473550ce81c118d4aa184319ca863efa52a18589829d2c5430d13058150a861ca27ca184a89728612ae6ca18ffa932864ace74a1860d96c82a94347213250c217cf64144a184009e286e68258a18fd89a2862f6248a185209c2861c6250a185ca98286180240a19bef8392afe433feb141f57c8614366f2184c385db29e431fd104b85dc8613ba0ba2ab90c7d341bbd672186b391c863fea2502bd90dfd0471bd5b2185cd825c2d6430b872590c311ce6430beb2990c246cc6430e1b2190cffb4db817d218be397486184e6d2185139348617d67521850d954861236652186f591486107679218fcd8b01ab24308633490c37ac92430e1b3890c2faca243091b3090c5d1c824317c73f10c311cbc4317a33710c2e8c9c430a133b10c290cac433fa707015988610c646219ff69e886db825a2185f59a886170e4a2186e39c886e042522185cd988862f3642218fcd9f08618365c21850d9b08612364c218fdd9d086107654218513990862e2a442184ac9e0861746582187029a0861726) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b498fb896d263ffe6b49b6a492d261512734986e494d261392634984af90d261bfa7d49877a975261bba5548b6a4d71249a9317813aa4c386464c15549960c82962ca93084922a4c5de412857949be4896526ffa269498fbe92526160671498ba3945263e8e614985f5905263fd67e4986f59792610b66e4984ed93926100e7649850395926170e664986e3919263e367a4984ad9692615f66a49849392926163a7249856a9492610c66249a7c490926df127c4986b19b122b8930cad23a85b1263ee24c49a8249d126151254498752991261b4a444986e49e1261592584984e19a126ff1248498faa9c126181a094ca824c32b4c09347512024cd05c51997f89a84485e02bf131fff2b905be263ffe095ea7c4c7ffcef13095f2bc4c2c0ccf13174723c4c7d1cf7130beb2dc4c7facd7130deb25c4c216ce71309db29c4c35ecc7130dfb21c4c3c1cfb130b872ec4c7c6cdb130a9b26c4c256ceb130afb2ac4c291ccb13092722c4c2c74f313728928c45662611a6698985e9926261ad6718987359ba02a3131f7130c4d9c2483134e893f44c2a24bd130dc93744c27241de94e898fb89da263fe25689843199a261ac6468986569ea2618da5a89a3a89aa26682e4a899ab485e02e5131f712944c5ff4c5134c892144c2a24f9130cad2e44c5c4cd913085d1e17532263ee274898ff8952261d4a648986e4912261592788984e496226ce126889847a92226c11270898500942261cd26e50b044c218c811357093f84c384cbe130cb53784c37349e130a5d3b84c29a49e41570985489c542ce130cd52384c5c84f61309a104ac56c263ee26b09843192c2615aa7309abf894c26143a6309843e90c2618fa7d09853e9742615c66d0987719342613da75098bf69542650ce6509b8b8914262e8e79098fa396426198e690985f5924263fd67109850d9442610b6610986bd904261bf67e0984ad978261cf66e09857d9382610f6760984c395826f81266098b8a9182682227a09b7f896826119a6a0985449282616be72098fd6948263eea6209857a908262e220cd4be04c7dc4b81309e53604dd0249813700905445d0263ee2540986e499026c0120b5ea204c7dc4f01308cd2c04dc024d013176d2404c3724151170098f96940268ea23330b004c7dc4801326113ff8c2bd4bfe309c905445bfc63ee24ff18f969dfc61c920874abf8c7dc4cfe3086323f8dc7c4f7e308c52df8c3314d7e309b725f8c28bc87e173f185dd94fc697c2087ab1f8c2ca44b7943f185949f7c62e2a5df185dd9b7c610f64df185f59d7c6143655f185c3997c6198e45f185819e7c61a0659f18bbe9a7c6163a49f186fe82cbae3e31f7128f8c218cc3e3673120f8c30b4fde30a2d2f78c35dcdde30def2778d0bc4ede30d6d2b78c321ccde309872378c2facf5e30a1b2d78c2e1cd5e30cc72578c2c0ce5e30d032978c5df4c5e376e1058e50bc63ee27cf18431973c6f7a26cf18616933c6145a74f18716953c6121264f18594913c6e02278f185b6963c6190e68f185f5923c61cbe70f1844d943c61bf660f1b7b8903c61bfa3b08bfb8c3004bee30c310bf85bdc62ffa4f7186819ddc62e8e5771866399dc617d64771850d9edc618765b71871d9adc61bf64b7184c39cdc62eb25371a6b898dc63eea437185b69f5c67a125d718bf29b5c61bba0b38a6b8c5ff4eae31f11057a555c62ee265718fb8915c61bc279718ff0965c64f1a69718bf8925c63e5a5260b8b8c218ca2e30ae330b8c3b8c82e328673f38d4644bce334bf0ba35b9c62efa4e718bca8914aece31f712b38c5d1ccce30cc72338c2facf4e30a1b2d38c216cd4e3087b2538c261ce4e3176d2938c7db4c4e31f2d2138c2a24f8e30dc92e38dd8442e296c71868a94e4298e30e6d3a38c5eb4a8e308b505da591c63efa2f66a238c969cf0e317812c38c3984d0e30b552438c5cd4e0e31795058e541c6d0a26071876699cc280e308ed3fd8d4ec4bf6372b137d8c93ac9f630c533bd8c35acaf63176b33d8d4a048f6308d33dd8c274cb763089935d8c2b2c97630b2b39d8d03041a1953b1840098ec611da43b18fd19f6c63f065db185c19b6c615da4db184959d6c6165655b18f95996c611a645b184e99e6c63fa659b18f999a6c617e649b186259c6c6159651b18435986c618e641b18bb59fac62fa65eb18f8c9bac611324eb19caf9dac649d656b184b199ac6d16246b184519eac611265ab184109aac61dca4ab1846c82642e56308ed2958c328cc563086b2158c31acf9630e6b2e58c234cd9630ad32658c2f4ce963092b2a58c3b2cc9631ff32258c2bb4f1630d0d2c58c3274113168b18400922c6c16270b18600942c618820b0cb058c2004816308ed3f98c3904be630c9d15e55bcc63f0e4f3198409dcc618365731852d94642ce637bd1342851cc610260ee4bd98c93acb66308d306b55acc63f0a0a84a598c32142f497331b0288228aa6631fc93198c7d94866308cd3e98c33bcba63333904775b4c67ea617f0a698c8b64ea630cc32a98c33a4408965318b92914c61a22793184c8964c63e6669318659924c611a6713184e9944c616e661318585904c612567e31986f978c619926e31849c938c678b67631869888b62ac631fb33318c31cc8c630a733d18c234cb46309d33518c7f4c9463086b3918c2caca46308eb3118cf16c627d423193d385fc2f8630b492e18c7eb4d86308f52618c2844e86309392a18c8a64c8630b0b2218c3c2cf06309d32c18c234cd0630ad32418c3b4ce06309332818c7cccc06308732018c83dc13217fd1848397f46d9220d06b7e8c7dc49fa30ae13be8c2784afa30f0133e8c5d9c8fa30cd5067a5ef4610c65bd186b19af463efa4bd18b969cf46c2a253d198c998f46160643d18ba39f7463e8e5dd186639b74617d64dd18ff59d746143655d186f599746163645d1842d9e746137659d18fbd9a746170e49d187239c7461b8e51d18f8d9874612b641d1873d9fb4615f65ed187639bb46124e4ed1843d9db46130e56d1bec899b46baa2) (ReplayFast.packedGroup 6 0xdcd252cca37c2f0172598fb8949661ce262598be89096617a27c598bc09716615126c59860c931661d4a7459862c9516612f20b04b22cc3ac488b30cb13c2cc5e04b0b30dd105445a1663ffe4859b40c9c1663ea650598769981662fa6405984699fe6613a65f998fe99be6610d64f998bb59de663e565799a44c8377acf330a452dcc51e6688e27ac8bdccdae641dc95b99872995662d7330c4b25ccc292ce73308d329ccc274cc733092b21ccc35acfb330a6b2eccc328cdb334f910451536662fc275998ba89b4c2ab330db93ccc596662fa2459985e88a51af3334a992cccc3bb4d333177d24ccd63a4e333319328ccc2c0cc33373f120ccdc264fd3317472f4cc7d1cdd330beb274cc7faced33085b2b4cc7c6ccd330afb234cc249cf53322bb2d4cd4b24d53351110b8a52a663ffe72998fbe94a66f1326299be6490a6673c67c9998c99726616066c998ba393266198e749985f59526614366499842d9126610f66ac8bc4cc7ffcb1330b1d344cdf6a4170d48998fa692142e13309e534145426618aa0c74b04cc354c813350193f8cc2e84be330db9378cc39149e330dbd218c5dc662e8e5719846399c66785e471985f59ec6618365b1986f59ac66170e4b198fed9cc66163a531984ac98c661cd245e8a18cc218cfa3376192e8cda3a4da330ccd268cd63a4ea333b632a8cc8aecca333193228cce40cf23317472c8cc231cd2330beb248cc306ce2330b87288cc371cc2330827208cc2c74fc3357e92f0cc2174dc3309a3270cc358c178576198fff9586673c6661984319186676c67a19915d9686663266a198fbe9286612b2721985819486613ba6219870c908663e8e7c198463970662f026c198ff5930661836741986e09506619826419857d91066104e7819853a960661c2609a2b40cc200490331fa1380cc5e841801501986de957a2c0330c250b8a500662ffa2e10bff4c2004bfd30a3537f4c38d49fd30c213bf4c2104180157e99ff699fa6457647e984ac9efa61cd23bccadf4c5dc4d7d317ff25f4c334ce7d30ed329f4c2b4cc7d309d321f4c3c2cfbd31fab2ef4c31ccdbd30afd2118537a61a2275e987568d4caabd346a932f4c3ae4f3d145e98ff485e02f3d308632cf4c7ffcd3d3094524f4d1da4e3d30e5d28f4c36e4c3d368e920f4c3334fdd358e92f74cc64cddd322bb2774ced8cedd33fed2b74c2564cdd3095f2374ce40cf5d317472d74c231cd5d30beb2574c306ce5d30dfb2974c2e1cc5d30dc72174c209cf9d30b1d2e74c2174d9d30e692674c268ce9d317812a74c3064c9d344292274c2f0cf1d309931694563a63ffe39e2b474d36a491d359293874d4b24a1d3085b3074c296c81d30beb3fb4c306cbed30bdb37b4c5f1c9ed3081b3bb4c5e8caed33fed33b4c21741ab147698fff9eda6f7525b6986669ada6147e4b6986ef9cda612be536985fa98da61b724369915d9f5a676c65d6998c99b5a61d524d699ff69d5a612b2556986b4995a6c4d245699c819e5a62e8e596984639a5a6198e496985f59c5a618365169850d985a61d364169842d9f9a61bf65e6985c39b9a617364e69843d9d9a6a5925669858e999a6f992466986fe9e9a61bba5a69850c9a9a61c324a698b8a9c9a62f025269a56492b82c4d308ed2134c7ffcf8d3171d2e34c39a4d8d30a692634c2bb4e8d317812a34c213cc8d3092b2234c34acf0d30b2b2c34c7cacd0d31fe92434c2714e0d308d32834c2b4cc0d309d32034c7f4cff53170f2fd4c7cccdf530e7327d4c382cef5309ab2bd4c38cccf530c7323d4c5f4c5ded7ba98fff96ea61b726ba9a6d492ea61dda73a98bbe94ea6b25263a9a96490ea610b67da984af976a617d66da985fa99aa29b5362c13ad4dbaa4ab537cc932d4d66a48b5352c93cd4dd704a15159a9842d9a6a614b649a985f59c6a6183651a98be3986a6103641a985d19faa67fda5ea984ee82562dd5359292754c2c74ed5352c92b54cc5ac3f0d66a98ba382c0a8d5308ed3d54c5f24b5531fc93554c20a49553395f3954c7ecca55308733154c31cc855309453e54c234cb9530ad33654c274c995308333a54c38cca9530ed33254c2cac895379293c54c2bb4b153171d3454c7ffc91530db93854ce78cc15150a9ac9099882c1531fff2054ced8cfe5331932f94cffb4de5309592794c35a4ee5365292b94c3334ce530a3f2394d6ca4f6535e91058e56ca610026b298fff92ca610327329850c94ca61c3263298b8790ca61b9e7d298bc0974a63f026d298600934a61222752984aa954a616620920b294d64a48a537d213b905e4a61cba7128ac94c36e4d2534e292494df4847fbd71298fff944a6ec526129858e904a6170e7e2985f5978a62e8e6e299cf1897329c530db935905d8a63ffe56299cf1998a63ffe462986ef9e8a63ffe5a2986dc9a8a676c64a29915d9c8a61d5252298534988a61cd2422984279f0a62f025c298be09b0a65e024c298bf09d0a61b2a5429876882502c85317510bf8510a610c6782986c9960a6189a0bc2b414c5f94f291482984009c0a63f6650298639980a6e392402984699ff2613a65fc985f99bf2616564fc9b0609df267ff257c9871087c62cf93080123e4c23b4f7930da92de4c26a4d7930aed25e4c24ace7931f2b29e4c234cc7931fd321e4c2fccfb930e4b2ee4c252cdb9317d326e4c7c64eb930c012ae4c3884cb930c3522e4c2e54f3930e0d2ce4c243480e169c986889272619a217f0b8e4c23b4a3931fb330e4c31cc839308d33f64c274cbd930bf33764c252c9d930b2b3b64c2bb4ad9360c13364d1984113146c9840883522f593081b2d64c5dec6a7d6ac9a9649cb2295935e890fb85cb26c1921714a964c7dc4c59309292164c28a415117cc98ff297326182a5de0b664c2e84999363f13a64c7eeca993087b3264c306c89930a1b3c64c7f6cb1930cc72bd05a326541248c9876e9c326745a0958a864c2b4c121560c98581903262e8e7f498fa397d2617d66f498ff593d261bd67749842d95d261bf6674984ad91d2615f6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6d2bc2c2a1ccf0b1feb23c2c7c6cf70b0e7b2dc2c2becd70b2e1125c2c300c47a57385854894e16686a6385972490e1671527d858648976169d0a6d859d84936161dea7585b0c2956164352658586bd91616119a0cd4bcc2c5d1cb30b0cc734c2c2fac930b0a1b38c2c216ca30b09872442586163ee241858f969fa16156a5e8585449ba16bce20902a742c2ff4ed0b0c032b42c5cb4cd0b70852342c7dc4f50b0c592d42c2ca4d50b08cd2542c31c4e50b370d2942c2db4c50b0a892142c321cf90b0d872e42c2facd90b091b2642c32ece90b09bb2a42c371cc90b0c7b2242c3b0cf10b0c852c42c2894d10b17a50b8a52216a3220b6cb842c3854a10b1fe53042c2114810b0b6d3f82c2a1cbe0b1feb3782c3b1c9e0b092714645dc16da0a57058fcb99c16f60a4705852296c22f60b2e012d82c2e1cd60b0beb2582c2eece60b0b292982c29144b796305ad8490c164b7a7d05970097416667e0bbab682def449a0b0ebd3a82cb804aa0b0b873282c7e1c8a0b0beb3c82c306cb20b171b3482c29ec920b0cfb3882c321ca20b0a5b3082d7814820b3ad13f02de01446315e0585489b81618064e058b969d816aaf2560584ba9981616da460593089e816a3225a05848088f4ad40b1f712502c2a04e40b08892902def44c40b1f3d2102ca844f80b2e012e02c300cd80b0b872602c2face80b0cfb2a02c5cb4dbf164058454910166d022808bc02c38a45de158058fb89a0161aee480584849c016161e50058bfe88c62c00b0b2f2002c397ceff17ff985c397fe617d66ff9853d93fe619f65578bbfcdef44aff30ebd33fcc7dbc8ff317673dfcdc7e4b7f30b8735fcc7e1c97f30beb39fcc306ca7f30a7b31fcc33ec87f308fb3efcc22d4bbf31f7d3ebc5b7e63ee24df986709d7e613c20874aafcc360c12c565f986dc941c28bf36f313cfcdfde4b3f349f934fcc36e4d0a149f98fbe947e2e3f30c771700547e65c0261f98f94907e615527ef9868097be617da6ef985de93be62e5a76f9859495be671ce66f9950091be618367af9854396be611766af984bd92be6138e72f98ff594be63e3662f9852290be63ee27cf98548973e618aa6cf9853a933e6a9f274f9872483042a9f31f71327cc2a4489f3373f3c7cc250cb1f30c11347cc21242ef148f986009c3e652aa2c74a87cc2124182160f98ba3903e697223600bfbcc33ecbef30afb37bcc2fac9ef31feb3bbcc216caef30a8733bcd4644540147798fa99ede61da65b798be99ade611a64b7984e99cde63fa65379843598de62ed643798f959e9e2faf3172d2abc575e616f26d798634935e6628e0e70babcc22c4e4b1557985da995e610ea4579856083152f2f31fff2cbcc31fcd2f3097f24bcc379ce2f30dd728bcc2ddcc2f30eaf20bcc2fbcfcf317ef2f3cc2cfcdcf36099273cc2dfcecf30a452d3c559e62ee26679acb0919e614626428bd3cc93ace6615a798fff9a9e6e9b24a79b3cc9c9e62fba52799700989e6177a42798f9e9f1e61d7a5c7985c39b1e62f0e4c798fc39d1e6108e54798623991e617d644798ff59e1e618365879850d9a1e61236487984cd9c1e615b6507985ed981e61776407984839fee62e8e5fb986ed9bee61b764fb985fd9dee61c0e57b985e399ee614b647b986039eee61c365bb9a9649aee61ca64bb9afc49cee67fda53b99cf19d6e2c7731f7121dcc2804fb731f312edcc2a24db730a4926dcc2124a13175b98fb8956e610c665b98fff916e61d7279b9b85c966e6d1b269b9b55c926e61ce271b984af946e6f57261b98f90906e63e627eb9875097ae680326eb9854493ae6104a76b98b8a95ae62f4a66b98bc991ae63f260ef4bd5cc5e04b5730c69291c5aae63ee24ab984319cae63ffe52b98be898ae617a242b986069f2e62f025cb985449b2e63e624cb986b89d2e61b9a54b984af992e610da44b98faa9e2e62e2258b984a69a2e61dea48b984c98270ae1731fff285cc213cc17377d9205cc373cfe735b392f9cc35c4de730b71279cc7ffcee73095f2b9cd28e4ce730a01239cc2a84f6730969062c56ce62ee26b398fb892ce63ffe733984af94ce61bbe633986e690ce618867d398546974e6ac626d399caf934e6847275398651954e610d665398635914e611a679398569964e63ea669398fa5924e61d9671398406944e6ac7261398738904e619627e398544978e61d126e398bf8938e61a4a763984e29ee62ac730801331cc2d448c73088d3d1cc3654b4730c01351cc5f0494731781391cc3b04a4730c59311cd00641631423984769f0e63ffe5c3992759b0e614a64c3986b59d0e62ed654398469990e613a6443985659e0e61856583984359a0e61196483985959c0e63e4650398406980e61186403985769ff66132a5fd984469bf661a1a4fd9856882cb2efb30ef92becd1764cfb371d923ecc2d94f7b324eb2decc35acd7b3176b25ecc234ce7b309d329ecc262cc7b30a8b21ecc5ee4fbb31fff2eecc377cdbb30dcd26ecc310cebb309b12aecc29e4cbb30b510738517663ee279d986b89676616e269d985589276611627858b8ecc7ffca3b30ddf30ecc373483b30c433f6cc2a34bdb309b1376cc328c9db30e713b6cc21acadb30c6b336cc2d448db308d33d6cc2b4cb5b30c8b356cc7d2c95b30d8b396cc3b2ca5b30a2b316cc5ee485b3080d3e6cc3c34b9b30a79366cc371499b30bc505965d3663ffe54d984c2993661b0a44d986e79e366109e58d9adcc9a3665c0248d985de9c366170e50d98bc3983663f0e40d986239fd6617d65f598ff59bd6618364f59848d9dd661336575985ed99d66120e4759855d9ed6614b65b59870d9ad66a5924b599ff691962e6b31fff29acc2e84c6b3685921acc3a14fab309852eacc3614dab30dcf26acc213ceab30db92aacd6e64cab32e0122acc2ef4f2b30b872cacc5e1cd2b31f8724acc311ce2b30beb28acc7facc2b30c1b20acc246cfcb3099b2f2cc2f6cdcb30907272cc2aececb30a5b2b2cc386cccb352c9232cdc964f4b309b12d2cc2ac4d4b3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc333b4ac25ccad2b0cf3334ac242c8d2b0dab3d4ac32ccb52b174b354add254952b0aed394ac2654a52b0c35314ac2554852b0c013e4ac5f84b92b1fa9364ac2644992b69c904a05d2561002549584769925619da4495872a9e256186a589586ca9a2561802489584349c25615d23df6a84ac7d0cc12b1743204ac308cfe2b7e152f8ac2004de2b1771278ac23b4ee2b17ff2b8ac35acce2b0b6b238ac5dacf62b08eb2d8ac234cd62b0ad3258ac274ce62b1fd3298ac252cc62b0acb218ac3c2cfa2b1fab2e8ac3b4cda2b0b2b268ac8b64ea2b0a732a8ac2bf4ca2b0aed228ac24e4f22b09952c8ac3444d22b0911248ac30d4e22b17f1288ac3004c22b098d208ac334411197e15945987e8abc2b08ed370ac334c9c2b17d33b0ac2b4cac2b1fd3330ac27cc8c2b1f2b3d0ac2fa4b42b0aed350ac25f4942b5be9390ac34b4182552158bb89885611da42158fd19f0562ffe5c1585919b0563f064c1585c19d05615da54158434990561afa441584b19e05619fa61e4ac0ac7e8cd02b0de3240ac5cb4e02b1713280ac258cc02b098321d2500561a860b22bff2d9f94bfcb0ecd37f2d9cc49fcb5aa53bf2d22945c0157e5a3f285dc2cfcb0dfd20f251f9618e67be5a96096f962ee26be5863992f961a16380eb9f2c5dc4a7cb477931f2cb56487cb4de53ef2c274cbbcb0c7336f2d4b04b3c94de584769d796165655e5a6989979615da45e58fa19e7961caa3c84acf2c31ccd3cb0d7324f2c342ce3cb0a4b28f2c5dacfe4161e5912e8376283cb1f7d3f72c5cb4bdcb6ae53772ce40c9dcb53653b72c5d1cadcb79853372c2fac8dcb09753d72c2e1cb5cb6e71058e5ab96a9ca4ae5a8c89cb9681ca52e59c4098b96126a42e585c39f39617d65ce5867d9b396190e4ce585da9d39612ea0b6caa72c216cc9cb0a5b2272c2facf1cb0c1b2c72c33ecd1cb1f872472c2c74e1cb0d9d2872ccaa4c1cb097505da50396a3227f65a46297d963ee26f658fd693d9612ea7765854495d96144a6765bdb291d96fff20b1cbdb2c3674b6cb244935b2c2ed496cb0b2739b2c286c13f553659c8198d96a7224365b1309f5962e8e5d658fa39b596f30a4d6585f59d5963fd655658fd69959612ea4565873d9e59615f6596584939a59664a64965b532955e2e2cb1f7128b2c2a44a1f161658476905961caa7e6586ae87e32bccb0b173732c36f4ce614e658be19d996f14a5665bb529c692cccb1fa32332c228cf4cb0ca32d32c5d0cabf16a658fce85c4a94cb1f333932c32cca4cb08d33132c274c84cb0d6b3e32c29acdd015c6584009b1962ee24c658fd19d196974a54659eaf99196a74a44658ba19e19613a65865a9409a1961a1648658bb59c1961132506584b198196cf9240658fe29fe9617c65fa58bb09be9611c209d8a7d2c7e8cef4b0a4b2bd2c5dac58a967a5847691e963f467ba585c196e963f066ba59eed8258a974b668139d2de8447abd53a5b34098e96d1023d5ea1d2c5d0c16457da58fb89769615c26da584f093696ce6275a5bcd2956963fd665a5857d916963efa5404bcd2c2decb34b0bfb34d2dbf44934b08dd067a5c696834a51a5b398986963e7a44a4a0d2d1a94fd4b0ba12f52dd294dd4b5aa52752df2941a0576a58fed95a96183666a584638b8428d4b50a53d52d8a94b54b2e013552c2e1c954b6f313952c2faca54b0cfb1d6858a961a0642a598c99f29676c65ca585229b2967fda4ca59e8b8f0bae94b1f292a52c22a4c94b0a45062c5129615022a10bc52d0294b14b25813452c84441bf548a585c39c29617d67e04a852c329cc14b17173792502963efa7f25848197c962e5a7984b792d1c948bf14f258ff59dc9615f657258fbe99c962e5a0bb4a392c5c64f64b0db92d92d8014d64b0eb92592d4b14e64b08952992c3254c64b0a952192c399cfa4b0a572e92c28bcda4b0def2692c2c04ea4b0ded2a92d4cc4ca4b7bd12292c5f74f24b0a452c92c2ca4d24b08cd2492c23bce24b0cef2892c5cb4c24b41c52092c2ab4fc4b1fad2f12c5eb4dc4b56252712c2facec4b0cfb1e50558962ee266258fb89189610b67a2584dd9689615126a258744928961bc672258fbe94896144a622585da9089615f67c25877d9709613f66c258ff59309618367425850d950962f7664258fa391096138e782585ad96096164e68258b8a92096120670258b89940961c4a6025847e900962ffa7fc59d4097f1613066fc584a193f162f4a77c585e895f161df267c586a491f161bc27bc5b8e296f1611ca6bc5bae292f162fe273c5868894f16132263c58f9990f1619667dc584699771613a66dc585859371645b20938bae2c7e8cab8b1fb332e2c29cc8b8b08d33ce2c7f4cb38b086b34e2c23ac938b278705915c7162ee251c5ab1898716ca6217f0a0e2c2a44fd8b46c52f62c2facdd8b171b2762c33eced8b0c872b62c9e34cd8b2611060851b1610b67ac586fd96b16a3226ac58fba92b1616da72c586018de62a58b1f713162c218c858b6f453e62c30b4b98b0a2d3662c38b4998b09e73a62c275ca98b0d773262c9024898b0dfd3c62d8314b18b0e153462dc044918b0b6d3862cb804a18b333f064358316b61240c5875e9fd165c025f4586019ffe2de8b6a0527a2ddc14ee8b1f292ba2c22a4ce8b0aa923a2c225cf68b09b72da2c3404d68b0c8125a2c2fb4e68b0c1d29a2def44c68b484521a2c25b4fa8b1fad2ea2c36b4da8b0e6d26a2c5eb4ea8b1f712aa2c2914ca8b1f7d22a2d9114f28b0beb2ca2c216cd28b0cbb24a2c26ece28b0dc728a2c2a24c28b0ec320a2c2894fc8b4a452f22c240cdc8b1f472722c7facec8b1f3b2b22c39eccc8b0afb2322c3b1cf48b09272d22c9324d48b65490b89529162ffa724584ba94916e88a62458ff5909162fb67c458bdd9711618b26c458b8a9311618e24b30ba22c39eca88b0afb2abc5911614f64445867d9e1162e8e5845aabc9a11612ea0902a422c7dc4e08b64052822c2f64c08b73852022c7fc4ff0b0e292fc2c5cb4df0b0a9127c2de614ef0b) (ReplayFast.packedGroup 6 0x17d32c46c2facd11b1feb2446c306ce11b0a1b2846c2ca4c11b0a452046c234cfe1b0ad32f86c274cde1b0bd32786c7f4cee1b0deb2b86c3a6cce1b085b2386c32ecf61b095b2d86c39ecd61b0afb2586c2e6ce61b1fdb2986c21ecc61b09872186c2accfa1b098b2e86c2b2cda1b086b2686c2f2cea1b176b2a86c3a2cca1b1f2b2286db834f21b0d4d2c86c2334d21b77752486d55e4e21b0d852886c2614c21b1f2d2086c313cfc1b0bcf2f06dd5e415116e0d8fb8938362eda760d85b8958361ae2660da2ec91836fd427a0d876496836c7726a0d86d89283688121714b906d1034a41b0a813106c359c841b0e013e06c2c74b81b0b873606c2fac981b0a7b3a06c33eca81b0c553206c7df482a1440dacfa9e0361d3e580d8fcf9a03612ce480d8fdb9c036125e500d862f9803610c2400d8bd09ffd63f425ff5b40c9bfd63ea64ff586699dfd61da657f586e999fd62fa647f585229efd611a65bf585699afd613a64bf585e99cfd63fa653f59cdf98fd6156643f584c59f7d615965df584359b7d617964df58bb59d7d61d1655f58f95997d61a9a45f584669e7d64dfe7774acfadebd4d3eb0d7724fadd294e3eb0b2928fac2f6cc3eb17db20fac7f6cfdeb0beb2f7ac7facddeb0c1b277ac7decedeb0e7b2b7ac2beccdeb0e87237ac231ca1e97af5858e96bd6170e6af58fc392bd617d672f5860d94bd6177662f5853d90bd619f67cf58643973d62e8e6cf5852d933d611f674f5a27a953d6148a48f4b27add6d416cd44f58fb89e3d610c658f586169a3d6145a3808a47ad8fc4e1eb5191287ac7df4c1eb172d207ad55e4feeb09032fbac2db4deeb0975045a53dd6eb6a0cdebbbac5dc4aeeb1fa333badd5d48eeb48513dbade5d4b6eb17cd35bac20b496eb083f39bac310ca6eb0ca331bac7c8c86eb0d0d3ebac2d94baeb0cc336bac7d0c9aeb60b111ad5d5d61dbe55759a1d995d615be4575b6da8228af2eb17712cbac23b4d2eb1fa324bad2144e2eb17cd28bac7f34c2eb082d20bac2bc4fceb3bbd2f3ac20fcdceb09d1273ac7e0ceceb0b0d2b3ac2bb4cceb0dd5233ac7d0c17197a758fb8969d62ffe6a7584c0929d61b0272758728949d612a2627584ab909d6106e7c75851b971d61a6e6c758ba9931d63fea747586dc951d69ca264758594911d6148a78759700961d61ce2687585c3921d617d6099ab83ac36e4cca1507586f5981d61c36407585f59fed612365fb585ed9bed6188e4fb584ac9ded61ab257b5850c8a272cf6b086323dac21f4f76b0c7d048156ed63ee26bb5852d92ed61d0e73b58fb694ed62eda63b58f969de82876b17ff3edac2d4cbb6b175306ff5b6d611da4db5b3328f802eb6b0db93ff2556d6163a65b585c3916d617d679b5853d966d619f669b58643926d62e5a71b5ba72955e2a36b17b130dad59e43f6141b584009fad611da5eb5b19a9bad69e6a4eb58bd89dad63f6256b5851899ad61c6246b5b05a9ead611a65ab584a59aad610d64ab5a65a9cad677be52b5860098ad615da42b587699f2d613a65cb58bb59b2d649d66664a65ac2004e96b17712a5ac2904c96b1751225ac30d4f16b17f12c5ac3634d16b0a73245ac228ce16b1fd3285ac23ac49d560b58400902d62ee27f358fa997cd63f666f35b214830029e6b08ed3b9ac2eccae6b17b3339ad7d048e6b08d33d9ac7f4cb66b0a53359ac24ac966b0d6b399ac25aca66b6665057658cd611da433586769f4d61caa5d358fa19b4d6d26a4d35861a9d4d6894255358bd9994d6be8245358fe99e4d614a6593584b58228ad26b094b249ad66242e9571358bb8944d63ffe61358446904d61a1a7e3586c482cb2bc6b1fc9199c5b8d67d6a4e35afea9d8d6946a56358fd2998d614ca463587329e8d63e4a5a35acf29a8d6cf4a7434a51ad50d4e46b1743291ac330cc46b67a5211ad58c4f86b5f152e1ace57cd86b24eb261ad3e94e86b5b810651550d6100264358bb8910d6f4c27835a532960d641f268359022920d613a670358fb9940d6b3ca6035a7d2900d62f8a7fd5a6f485fc2bfab080137eac23b49fab0ced3beac7d0cafab73e533eade9848fab4a653deac3444b7ab172535eac264497ab17e1247c5cf56100253d58bb898f563f4643d58fb29f75611ca5dd584329b75612ca4dd584c29d7561b0a55d5a84a997569b2a45d585919e7563f0659d585c19a75682aa49d5872a9c756f6aa51d584b19875619fa41d5b3aa9fb56a9aa5ed584699bb563ea64ed584d99db563f6656d586e599b56195646d587759eb5618025ad585ae9ab561d264ad58bf09cb5645b252d5875698b5613a642d58b989f3562fe25cd586b99b3563f1a4cd586689d356141a1f88aa6ac2004c9ab08f3226ac382cf1ab094b2c6ac26acd1ab0c35246ac3654e1ab0c01286ac334cc1ab0ed3206ac5f4cfeab0ad32faac274cdeab1fd327aac27aceeab0c732baac7caca4296755848891d5615d27154bdaac35acb6ab0b6b35aac5dac96ab1f6b39aac23aca6ab08d331aac2b4c86ab09d33eaac2f4cbaab1fd336aac7ccc9aab0e733aaac23ccaaab0e0b32aac252c8aab09ab3caac38ccb2ab0ed334aac282c92ab0a733a4a5c55616ba5155849c98556cb420eaaa0aac23b4fcab17ff2f2ac2bb4dcab67a5272ac24acecab0d2b2b2ac2cacccab1f2b232ac234cf4ab0ad32d2ac274cd4ab1fd3252ac7ccce4ab0e73292ac382cc4ab094b212ac26acf8ab0e332e2ac5dccd8ab09f3262ac27ace8ab0c732a2ac5f4cc8ab0d7d222adc154f0ab09112c2ac8a64d0ab0931242ac3ab4199170558400941562ee2605586009015617d27f958bf097e561b2a6f95977b93e561322779584ec95e56186a6795862091e5614227b95868896e5610726b95852a92e562fe27395874994e563f126395855690e56125a7d95877a9765616da6d9594cc837ea9b2b08013acac5dc4ab2b08ed32cac21ac8b2b0c6b3ccac29acb32b0e6b34cac234c932b0ad338cac274ca32b0bd330cac7d4c832b0a333f4ac7eccbd2b080b374ac24ac9d2b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b1d8be992c761652731d852294c7611a6631d856990c7613a67d1d85e9974763fa66d1d85599347611e6751d8705954761316651d84a5914761596791d84d59647610d6691d8bb9924761796711d8fd59447613d6611d8639904762ed67e1d8745978763e566e1d9caf9387612a6761d8bff95876e43a661d86ff91876117a7a1d84de96876139a6a1d858e9287657c63080b90ec5ffca43b24eb310ed83b4843b61ed3e0ed9074b83b38e7360ec306c983b081b3a0ec2e6ca83b45d92076590762ffe441d86a69e076119a581dbbba9a076127e481d8bef9c0762ebe501d8bb29807610ca401d84b29ffb61b0a5fed84c29bfb6149e4fed8be79dfb6865a57ed8b9699fb63f4647ed8bff9efb69bda5bed87389afb613364bed86cd9cfb6173653ed85f598fb63fd643ed860d9f7b6170e5ded84939b7b61d0e4ceca6f6c7dc4ebdb0bd12af6c5f44cbdb0a8922f6c3a94f3db1fad2cf6c2db4d3db0c8724f6c2face3db0deb28f6c7d6c563161ed8fd1907b62ffe7eed842d97bb614b66eed85f593bb6183676ed864395bb61c4e66ed8fc391bb654027aed86a696bb6119a6aedbbba92bb6127e72ed8bef94bb62eca62ed843290bb612ca7ced86c2973b6149e6ced8b96933b616da74ed8556953b61bc664ed8612913b612c678ed9224963b62e8668ed858e923b61d2670ed872e943b6a42a0efcb076c5ffc57c540ed8be79fdb6130a5f6da56685f7adedb0c1b0fdd53db668d61f70bbb6c5d4caedb1f3d33b6c3af48edb0dbd3db6c36e4b6db726d35b6c7fd496db0a9f39b6c3a7ca6db0b9f31b6c7e7c86db085f3eb6c259cbadb0d6736b6c7edc9adb092f3ab6c2dbcaadb0c5f32b6cb8048adb68193cb6c2e1cb2db1f8734b6c311c92db0beb38b6c306ca2db091b30b6c2ca482db0a453f36c266cbcdb0bdb3736c2eec9cdb0a5b3b36c386cacdb4a6d3336c36148cdb09853d36c2e3cb4db1f4f3536d9634e7194a6da5668227ae4db682d2936c2254c4db0a952136c319cf8db0e672e36c28bcd8db0b6f2636c27bce8db0def2a36c347cc8db0b012236c5c7cf0db08612c36c5e84d0db1fa12436da064e0db1f532836c334cc0db0ed32036c374cff5b17d32fd6c2ca4df5b0a4527d6c234cef5b0ad32bd6c274ccf5b0bd323d6c7f4cf75b0ab32dd6c39ccd75b098b25d6c252ce75b0acb29d6c21acc75b0db321d6c5dccfb5b0bcb2ed6c31ccdb5b176b26d6c3a2ceb5b1f2b2ad6ce57ccb5b24eb22d6d10b4f35b08792cd6d46b4d35b085b24d6c2face35b0cfb2b92546b63ee261ada516906b61a9a7ead846697ab6eeea6ead867793ab611de76ad843295ab612ca66ad84c291ab62e9e7aada19696ab6995a6aad873892ab61b3672ad85cd94ab63fd662ad860d90ab615f67cad8fdd972b672226cad875298062995b17713a56c7dc4a95b0b513256c2f44895b0a893c56c2d24b15b17f13456c5cc4915b472d3856d82b4a15b1fe10fc4582b63f4640ad84969fcb61a5a5f2d85b69bcb612c64f2d85569dcb62e86572d8bc699cb6141a0b22a396c2a1cf65b1feb2d96c7c6cd65b0afb2596dc594e65b278d2996d55c4c65b092d0fc450cb62ee27d2d8fb8974b611da6d2d8fd1934b61062752d8458954b61512652d8744914b62fe2792d84e8964b6bc5a692d8611924b63f06712d85c1944b615da612d84b1904b61caa7e2d875682132bc5b08ed3716c2c8c9c5b1f433b16c2bb4ac5b09953316c22348c5b0e8d3d16c2634b45b0cc93516c3a4410694a2d8fb89c8b671ce522d860d988b61736422d85b89f0b61ae25c2d85e89b0b611de4c2d85449d0b6959a542d8458990b6130a174ea216c363cf05b0d852c16d2b3411dd682d8431920b6831a702db906940b61a3a602d8781900b611067fcd864197f361d066fcd847193f3619c677cd870b95f361a2e67cd85df91f3617fe7bcd843096f362f426bcd8fd092f36d03273cd8fa994f3619a663cd876990f361ba67dcd8be99773616526dcd85229373611a675cd85699573613a665cd85e9917363fa679cd855996736131669cd85659273610d671cd85e5947362ed661cd8745907363e567ecdbba697b36e99a6ecda36693b361c9e76cd86c29ab32ad9b174d3366c330c114546cda9669eb363f9e5acd84c29ab363fbe4acd8fa691de2e59b65990fb854b36d49a62cd85dd90b363f767ccd85f59733618366ccd86f593336173645d8ba66c216ca99b0a5b3266c2fac899b0c1b3c66c266cb19b081b3466c2dc4919b0d713866c7f7ca19b1f4d3066d1de4819b0d853fa6c2614be9b0e4f37a6c7f3c9e9b17d112315dd361a9a574d846699d36eeea474d86c29ed36130a5b4d87279ad363f9e4b4daca69cd3610b6534d862d98d3617d6434d8ff59f5362e765d4d855d9b536f29a4d4d84f29d53611f2554d8fbc9953610e2454d864c83212f29b464d044256536d49a694d85dd925362f76714d8fdd9453617d6614d8ff59053618367e4d86f59793619766e4d8f9d939361736764d8fed95936e09a664db92c919361e0a7a4d84389693619320cf8b526c7dc4949b4c4d3926dfe34a49b0deb3126c5fac849b0beb3e26c7facb89b173b3626c2aecd0994c4d8fb89d13617b6544d8bed9913617d6444d8ff59e1361976584d8f9d9a136e09a484db6c885c52e09b1f712826c2794c09b0ea52026ca1ac11f17f8db2c697e36e71a6f8d84cd93e361b36778d85f595e363fd6678d865d91e363e767b8d844296e36190a6b8d84f292e3619321f78b9c6c7dc4a71b0e7131c6c2f44871b17d13ec6c2a24bb1b178136c6c3a949b1b0c193ac6cc164ab1b5d790b8a596363ee2458d84589e6361562598d85449a6362f02498d84129c63618d2518d8b8a98636140a0c58a0c6c7dc4fd1b08632f46c3874dd1b087d2746c29f4ed1b0ae32b46c3b8ccd1b17e72346c205cf51b0cff2d46c2e7cd51b67b52546c2bfce51b08612946c5e84c51b1fa12146da064f91b17472e46c7d1cd91b08c72646c331ce91b1f532a46c334cc91b0ed32246c374cf11b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe652f01c328cdc07086b2701c31acec070a6b2b01c234ccc070ad32301c274cf407080b2d01c242cd4070b592501d5f94e40709d92901c7d24c40717492101c5f84f8070c012e01cb1d4d8070e21125a5300ef7327403a7d29500e49d6640384e99100e14d678038f919600e3e86680386619ae02900753fd3801c7fd4a00767fd3001d7ff4800709773ffec27bcf7f95ffda7fe9bff68e4a171ea7fedeff4effb08972bfed42943fed67fd877391ff68e4a5e64bdfed2ff4b7fb0ed735fedd6d414bd4bfda3929cff6166e4f74a9fec2a7cc7fb0d6721fec255cfbfb1fb72efec2dbcdbfb0c5f26fec327cebfb089f2afed47f4cbfb0ab922fec243cf3fb1f1f2cfec5fd4d3fb777d24fed23f4e3fb3fed3a7e547f63e3e61fd8bfa907f6eefa7efda47e97bf67fda6efdba7e93bf6121e76fdb17e95bf6dc6a66fd9e2d91bf616567afd84e996bf618e66afd8bb592bf672be72fd927594bf653f6356eb17ec361485fb09853e7ec2e3cb9fb1f4f367ed0d7499fb44bd1c0e5d3f62ffa54fd8681993f6118e44fdbb8c9e3f6183658fd840c9a3f63fb60958a47ec37ace1fb0e1b287ecc804c1fb0beb207ec246cfefb17472fbec311cdefb0d0327bec37f44fbd777d8bee95df64dfe4b40b3beda1d412e1477d8b9689122f6fb1f712dbec2dc4d6fb645906b852df63e9a1f2eb9bec2254a6fb0a953cbe58df61e06437d848b9f5f6126e5d7d86fb9b5f61a3e4d7dbada87d7aeafb3b992abec2264cafb080122beccd7cb8c9797d9500965f69e4a0a86b4bedd6d41abd497d8bff9c5f61742517dbc3e985f63f7a417d8ff39f9f63fae5e7d847b9b9f6103e4e7d865f9d9f62efe567d847f999f61b3e467d8ba99e9f63fea5a7d85949a9f61b724a7dbb289c9f6177a527d9700989f61d7a427d85c39f1f63f0e5c7d85f59b1f618364c7d853d9d1f619f6547d8643991f62e8e447d847d943d2f0fb0c612c3ec2b54d0fb7a75243edd274e0fb1f71283ec218cc0fb17ff203ec2ec4ff7b0b292fdedf6f4df7b0c2d27dec28b4ef7b0d772bdec37bccf7b0abf23dec26fcf77b1fbf2ddec3a7cd77b175325dec7fd4e77b0a4529dec36e4c77b0b6d21deda324e0217dbdb4ae976f612a66dbd8bff936f6be7a75bd854f956f6173e65bd8bcf916f63f3e79bd842f966f612ce69bd86b3926f63f6e71bd8497946f6d03261bdaf2e906f6148a7ebd86dc97af63ea66ebd876993af62fa676bd86a695af6139a66bd846991af613a67abd8fe996af618be6abd844f92af610d672bd8bb594af63e5662bda42890af61b0a7cbd84c2972f63e3e6cbd85c7932f63e9e74bd8bfa952f686ba64bd9e55912f6ed8278bd8bed962f63fb668bd8ff5922f6183670bd8f9d942f63f7660bd8743902f6118e7f3d9b3f82c0abe7b17ff379edecf49e7b09b73b9ec5ebcae7b086f339ec39bc8e7b1ff5352e5ecf6148a5b3d8fd19acf62ffe4b3da1ee9ccf61dfe533d84ff98cf6182e433d850b9f4f61dee5d3d875f9b4f63efe4d3db40c9d4f6bcba553d8bd0994f63f42453d8fa99e4f619a6593d87699a4f62fa6493d86a69c4f6139a513d8466984f611a6413d85699f8f613a65e3d8fe99b8f61bfe4e3d849f9d8f62fbe563d8559998f611e6463d87059e8f612965a3d85659a8f613564a3d84359c8f619d6523d8bb9988f61796423d84f59f0f618e65c3d8bb59b0f63e564c3d90159d0f672be543d9275990f690a2443d8bb29e0f610ca583d84b29a0f61b0a483d84c29c0f62ebe503d8527980f62f9e403d86fa9ff76f7ba5fdd84dc9bf763e1e4fdda90a9df76184657dd8fa199f762e8647ddaf0a8258af7bb435d2deeddb04d7bb3cab25eed0cb4e7bb0e7129eed37b4c7bb0e6d102c50f761b727ddd8ffa97776abba6ddda2ee9377619ee75dd85fb9ae42abbb081732eec345cd72145dd8bb89e7763ee259ddaf2e9a7761a9a49dd84e69c776119a51ddaaae98776d72241dd87819fb761c2e5edd85df9bb763fbe4edd85ff9db761a7e56ddb40c99b76405646dd8fd09eb763ea65add86699ab761da64add8be99cb76959a52dd846998b7615a642dd84e99f3763fa65cdd8fb29b37611ca4cdd84329d37612ca54dd86c299376130a44dd85599e3761ce658dd84a59a376159648dd84359c3762ee650dd85e59837618e640dd8bb59fd763e565f5d87279bd763f9e4f5dbb609dd7611be575da1ae99d76865a475d87389ed7616a25b5d85e89ad769bda4b5d85449cd76125a535d85a498d76a15a17f0a1aec216cfabb0a5b2eaec2facdabb0c1b26aec2f6ceabb081b140e555762fce655d867f9157613da795da0c69657640560afeb4aec5ffc92bb0b6f38aec307ca2bb0e1f30aec2c7c82bb1ff53f2ec5d4ce0e95e5d8bff9b976c4ba4e5d84db9d976125e565d8bd79997610de465d87379e9763fea5a5d8ba99a9761b724a5d85229c976a60a525db6649cfc2c4bb17ff212ed1174f8bb1fb72e2ec33dcd8bb0ef7262ec2fdce8bb1ff52a2ec5d4cc8bb0db935c8511762ffe785db02e96176173e685d8bcf9217610be705d8ba994176148a7b20b02ec291480bb09533fcec5ffcbf3b699d37cec3bfc9f3b09ff3bcec305caf3b0ebf33cec7dfc8f3b419d3dcec5e84b73b1fa135ced8e74973b081b39cec306ca73b2be31c7358e762ffe439d95f19f6762ffe5d9d9c739b67618364d9d85cd9d6761ae2559d85b899676e59a459d8bef9e67660ae599d901592a72d33b086324cec7fd4e33b0b6328cec218cc33b1763164b5067610b67e9d852d97a7617d66e9d860d93a76190e769d840d95a76b53a669d8bff91a76993a7a9d95f18a802b53b0915354ec2c54db814a9d8bff9ca76182e529d994098a76959a429d86c29f276130a5c9d85279b2769e9a17cea64ec7fd45401749d8bee952762ffe649dbbb6912761dfe789d84ff96276182e689d850b922761dee709d8437942761c3e609d875f90276137e7f1d8fbf97c762f3e6f1d843093c762f42771d8fd095c76d032671d8fa991c7619a67b1d876996c761ba6) (ReplayFast.packedGroup 6 0x6413aa519104eb0267813af1a85f7ab02708013409c23b490271fa33809c5ffca02779233009d538c802745e33ff1c5f7cbfc7750337f1c21ac9fc70c6b3bf1c39acafc708d333f1c2b4c8fc70bd33df1c32acb7c717ab35f1c35ac97c708ab39f1c5d2ca7c762e331f1c258c87c70aed3ef1d9e94bbc7099536f1c30d49bc709553af1c3004abc71fa932f1c25f4153945e384769e78e2ffe59e392759a78e14a649e386b59c78e16d651e38bb59878e2fbe41e384699fb8e15a65ee384e99bb8e12964ee385659db8e185656e3855599b8e3f5646e3b1719eb8e15da5ae390229ab8ecf4a4ae384ca9cb8ee26a52e384c6830d2c5c717ff2171c3954f9c71f432e71c30d4d9c746a32671c3654e9c737f504fe5538e100264e38bff9138eff4678e3b49a9638ee6c668e392759238e1ad670e385b59438e2ed660e38bef9038e11a67f63856997d8e13a66f63843593d8e17967763902295d8e3e466763872a91d8e186a7b6386ca96d8e1c1a6b63860092d8e14426164b9b1c2004a6c71fa331b1c5ffc86c708a33eb1c21acbac70c6b36b1c29ac9ac708d33ab1c2b4caac709d332b1c7ecc8ac70ef33cb1c372cb2c70d6b34b1c3b2c92c708ab38b1c292ca2c7096330b1d098c82c70e553f31c30d4bcc709533731c5f7c9cc70d953b31c3004acc717c13331cbd648cc70a213d31c3ba4b4c71f0f3531c213494c717cf3931c2ab4a4c77c433131c2a946619426384769f18e2ffe5c6385769b18e1b064c638bef9d18e100254638fd19918e132a4463bed19e18e186a5863bd519a18e12aa486386009c18e1bd2506386209818e124a4063a39883232ff4708ed2fd1c7d0cdf470cc327d1c2bb4ef4763a32bd1c5ffccf470e6523d1c93acf7471fc32dd1c2dacd74717df25d1c2b4ce7475f1529d1c27cc13d163a38bff90e8e2fbe7da3ba819768e132a6da384359368e1cd675a384699568e17a665a387799168e2e9656a2bcd1c2004b3470c2934d1d8cd493474f3538d1d810ca34717b130d1c7ec4834708d33f51c28c4bd470e313751c252c9d47086b3b51d32d4180156a3861a99a8e12aa0be8a351c395416b97aa3840096a8e2ee26aa38fd192a8e132a72a3854e94a8e186a62a38ff190a8e2fc67ca384aa9728e1dca6ca386469328e180274a3869292722a94717ff3251c24ac89470b2b3c51c234cb14709d33451c21ac91470c733851c5daca147395f3051c93ac8147792336915fc8eae465f23bc919bc8eeafa4f2385f99dc8ef6624d22ab91ce57cce477a612391c7d0c90517b238fa996c8e1da66b238be992c8e11a6732384e994c8e3fa66323843590c8e2ed67d238f959748e49d64574b691dd40c2fbd4d238ff99d48ea502552385e99948e3e86452387358228af2471fa32c91c318cd2470c532491c5d0ce2474a652891da4d4c24708a32091c21acfc470c6b2f11c29acdc4708d32711c2b4cec4709d32b11c7d4ccc470b332311c7eccf447080b2d11c372cd44717ab2511c35ace4470eeb2911c242cc4470dab2111c292cf84769832e11c27d4d84767c32611c2454e8470b153c115508e3f5a642384489108e11620bc8bc11c7ffcb04717193411d5f0c904717533811c29fca0470d7f3011c2f9c80470bd73fe1c5ddcbf8709af37e1c5fbc9f87173f3be1d69e4133d57c38bff9410acf8717ff23e1dcf0cf78717192de1c36e4d78709b925e1d610c3e1d73c38fb894f0e2ffe63c38fff90f0e2e327dc3af619770ed5866dc385409370e111275c386449570e1ace65c385f39170e102e79c3850b9670e1a2e69c38bb39270efb4a71c3b3989470e165261c386fe9070e18067ec3875e956d2bd8717ff3761c7ffc9d870b6f3b61c5fbcad870c1f3361c387c8d870b1f3d61d1c94b5870b2939be5ab0e148a4ac38fb89cb0e2ffe52c38fff98b0ea18642c384c09f30e1ca25cc384a89b30e16124cc387849d30e12ae54c385eb9930e106e44c3851b9e30e1a6e58c3a3929a30ece6248c385949c30ecefa2e00a861c5ffcc1871fff2061d210cfe871f252fa1c3b94de870ec527a1dc60cee8773432ba1c29fcce870e7f23a1c35fcf68717772da1c26bcd687173f25a1dd9e4133d73438f9794d0e113e63438fef90d0e10c67d43ac219750eb6126d43875e9350ef4867543843e9550e18fa6543853e9150e15c67943b3da9650e2e8e69438fa39250e198e714385949450e17d661438ff59050e14367e43842d9790e1bf66e4384ad9390e1cf67643857d9590e10f6664384c39190ef8121714bd21c7dc4b48708633521dbc94948747253921c30b4a4870a2d3121c35dc848770c506b65f10e54025c439c739b10e190e4c43860d9d10e17d65443840d9910e17364443842d9e10e7fda45d8ac21c5ffcd0876e350bef5210e2ffe7043b7c19410ee30617deb021c5ec480871fb13fc1c28c4bf070e31305a5be0e3ffe4f83b5c19de0e14fe578386bf99e0e2eee478384d79ee0e2e7e5b83bcbc8267ad707086325c1c7d8ce70741b529c1dc60cc7071fdf21c1c2f7cfb0755832ec1c3a7cdb071fb726c1c81fceb070b2924015560e3ee2658384319160ede4a798385169660eb00a0e5eb4c1c5e4493077fe905c85c60edc6a518385ac9860ecd06418387729fa0e641e5e8384529ba0e132a4e83914c9da0e186a568384aa82c42cd0708012341c5dc4f50717c52d41ca03cd50717f12541c3954e5070ead2941c30d4c507084d2141c365452657c8384769720e3ffe6c83a4819320e86067483a7d29520e13a6648387599120e15e6788384e59620e14d66883ba819220e16ca708392759420e14a6608386b59020e3ed67f03846997c0e17a66f03870593c0e18567703850595c0e16b2670384ec91c0e1db27b038bf096c0e3fc26b03843492c0e165a730384e894c0e113a6303864e8323286071fa53e81c3994ba0745033681c274c9a070a6b3a81c328caa0708a33281c7d0ccf49450384009e40e2ee2590386059a40e1a166a02a481c2004e20717712881c310cc20709c52081d300cfc07)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bf38bff92fce3ffe73f3a1f994fce1cfe63f386dc9e5e287e717ff3ef9dbcc4bbe745f936f9c24fc9be768f33af9c32e4abe70ce532f9c31948be70d653cf9d2dccb3e717ff34f9c5f7493e70b2938f9c2914a3e77c4330f9ce39c83e72a013f79c5f3cbde70c1b3779c321c9de717df3b79c330cade756cd3379c206c8de70b9b3d79c7f6cb5e70beb3579ce29495e70c6b3979cffb4a5e70b713179c216c85e70ad33e79c35c4b9e70b513679c362c99e708313a79dcb34a9e71ff93279c293c89e70d693c79c310cb1e74ac1073c5a3ced6e648f3868a9c3ce142a50f39c73983ce183640f3840d9fdce2ef65f73b1b99bdce8f324f73b0699ddce78b65773859599dce13a6477386399edce72be5b739a9b8c07ad6e7637325b9c2ca4e6e72a0129b9c29146c0d63738bee90dce15aa60d2beb9c5ffcbae71fff36b9c7dfc9ae70a7f3ab9c5d4caae7457332b9c36e4cf6945738fb89e5ce2e8e597386639a5cedce6497385f59c5ce143651738fd6985ce10b6417384c39f9ce15125e73a8c88d69adce717472739c331cece70beb2b39c286ccce7085b2339c261cf4e751910bb6569ce151a6a738bff929ce3ffe7273be39949ce1b5a6273853f909cedf660e7ebe39c218cb8e717ff3639c7ffc98e77fb33a39c31f4a8e70a7d3239c7dfc88e70a7f3c39c5d4cb0e751b33439c355490e71f753839c37eca0e72e493039c2fac80e70e2916b75feceef665fb3b1d99bececf324fb385de946caef6717ff2bd9c7ffccf6772b3073f51ece3f627bb38bd896ece2fbe6bb3840092ece2ee273b38fa894ece11a27f70b1d9c5d4c8bf143b38bff9f6ce3ffe5db385d09b6cef0fa4db3853f9d6ce1cfe55b386bf996ce17ce45b385eb9e6ce2eee59b384d79a6ce2fde49b38b9f9c6cee6b2099ea8d9c5ffcc3671fff20d9d72ccfd670a172f59c28dcdd670ef72759c21bced670e1f2b59c26fccd670e7f2359c5e7cf567093f2d59c5d7cd5670df52559c2334e56709532959c2ca4c5670a452159ca804f9677a331c73572ce1ca66cb38fff932cec96674b386bf952ce1b727c32b259c7dc4896708633c59c2a44b16745333459c30b491670a2d3859c38b4a16709e73059c35dc81670def3f99c2afcbe671fbf3799c30249e670e9f3b99c30fcae670e5f3399c7fd48e6708cd3d99c35b4b6670c873599c2a1c96670beb3999c7faca6670dfb3199c2e1c86671f1b3e99c2becba675b413699c2c749a67177d3a99c2ed4aa6708753299c21541821453384319e4ce84665933848e9a4ce1a3a493386719c4ce1a2e5133869b984ce10be4133869f9f8ce11be5e338ffa9b8ce1b5a4e3384669d8ce165256338522998ce2eda4633adda9e8ce190e5a33860d9a8ce17d64a33840d9c8ce17365233842d988ce7fda7b7ca119c36e48fa57c338fff970ce14fe6c3385f3930ce17ae6782ba19c7dc4a86708633219d1f4c88670a2d3c19c278cb06709e73419c275c90670d773819c37bca0670abf3019c242480670e9f3fe9c397cbfa74b1337e9c7fd49fa70e153be9c8c64afa77a4333e9c37f4e02147d3ae699ef4edba65bd385cf9af4e1ace4bd38fdb9cf4e125e53d385b798f4e193e43d38f8f9f74e119a5dd38bfa881fadba71ff526e9d7b0ceba771d32ae9c38fccba70b5f22e9d9ed4f3a708cd2ce9c36b4d3a70b2924e9d7c84198d71d38fb89474e10c661d3a3929074ef5a67ed3846297b4e198a6ed3845793b4e165e76d386d695b4e148a66d3859491b4e9d02176cbd69dbc94b5a767313569c2a0495a708e73969c5d9ca5a72e013169c2ca485a70dad3e69ce664170d5cd38fb89b34e13024cd386c09d34e1ca254d384a89934e161244d384ab9e34e106e58d385ab9a34e17ea48d3a8389c34ede8a50d385229230ac1a71f712069c5ffcfea71fff2fa9c2a34dea77b2327a9da064eea779a32ba9d654ccea7098123a9c3604f6a70e512da9c2544d6a70b0925a9c3c24e6a7095729a9c2f5cc6a7083721a9c28dcfaa70d372ea9c2d5cdaa70bf526a9c5d4ceaa70b292aa9d1c94caa70db922a9c2914f2a770c333985654e2ffe69538fff9254eeca6715385b79454e2fde6153860f9054e1c3e7e53858f9794e3ede6e5385fa9394e2ea67ac2bb29c5ffcaca71fff3329df14c8ca70a7f3d29c39fcb4a70d7f3529c2f9c94a717773929c26bca4a7173f3129c267c84a70db93b3c5f14e2ffe5c53a8299b14e10ce4c5384db9d14e125e54538bd79914e10de445387379e14e3fea58538ba99a14e1652485386dc9c14e148a6304a829da84cc0a717532029c7dc4ff2717192fc9c36e4df274b9327c9c2a04ef270c892bc9c359ccf27081723c9c345cf72717672dc9c7fd4d72771c3273252e4e148a7393847694e4ece2663938fef90e4ebc6a7d93bc919764ed5266d9392759364e14a6759386b59564e16d665938bb59164e11a6799385699664e13a6699384a59264e1596719386159464e10d6619385e59064e15567e938fd597a4e16566e93b34993a4e3e4676938fa195a4e95c60aecb349c20048d2767a53d49c3954b527476331715aa4e3f464a93ba819ca4e10d65293853598a4e1cd6429384699f24e13a65c9385e99b24e12564c9386559d24e2f56549386b59924e2e96449384b19e24e10025893b7899a24e1caa4893b1719c24e186a509386ca9824e1802409384109fc4e14425f13925a88a62de2708ed2789c2bb4ee276e352b89c25f4f9056713a58991c4e86267b138fdb96c4e19ee6b138ffa9bc9296270abf3989c3a7ca6271ff53189de90cb6114313a6899f44e173e5d138f8f9b44e2fea4d82a689c7dc4ea2708632a89c7fd4ca276f252289c21f4f2270c7d2c89c29f4d22709ed2489c5fb4e2270b5f2889d9ed4c22717472089c7d1cfc270beb2f09c7facdc27085b2709c35ecec270dfb2b09c39eccc270afb2309dc824f4270a892d09c7cb4aaf16a138bff9284e13fe7213850b9484e1dee621384df9084e3efe7c138bcf9704e2ebe6c13bf919304e1bea741385949504e148a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5252bb75c5ffcadd753ab3375df3ac8dd70e9f3d75c2e7cb5d7179f3575c217c95d70d673975c7edca5d7092f3175c2dbc85d7175328605f3ae2ffe5ceba8759b3ae15024ceb87409d3ae102e54eb850b993ae1a2e44eb8ffa9e3ae2ea658eb86dc9a3aed0a248eb85949c3ae61022e00a875c5ffcc1d72fe32075d9dacfed70b812fb5c26dcded70d7727b5c33dceed70ef72bb5c2fdcc765676b8bff91daefad67b6b843796dae1c3e6b6b84df92dae149e736b8be794dae1652636ba53590dae12a62a00beb5c7dc4bad7086336b5c5d4c9ad70db93ab5d31acaad7091d32b5c238c8ad70ce33cb5c393cb2d71fcf34b5c2ca492d708df38b5d29aca2d7176d30b5c7db482d71fad3f35c7cb4bcd70a893735c216c9cd70a5b3b35c2facacd70c1b3335c266c8cd7081b3d35cffb4b4d70b713535d3d341ae14a6b86439c9ae1d0e526b85f5989ae1836426b86f59f1ae10b65c6b85cd9b1ae7fda4f6ca635de1ace8d717a72a35c319cc8d70ae72235c5f9c9c55786b8431961aeb612686b85de921aeff56706b8571941ae1dc6606bb3da901ae8ae60b5ebfd5dbeacbf576b2b2f615beae5c024fab85c39deae17d657ab85dd99eae190e47abadd59eeaec7e263b2add5c7dc4d757086325d5c30b4e7570a2d06b654eae3ee263ab8bff90eae13027dab86c0976ae1ca26dab84a8936ae12ae75ab841b956ae146e65ab869b916ae5fc679ab8ba995caab35761ab2e955a6ae3ffe49ab85d09c6aef0fa51ab86f390ecac3575eab20d5c5ffcfd571f4d0bef57aaebf126eab843193aae2ea676abb45595aae15c666ab877191aae102e7aab841b96aae173e6aab8ffa92aaecae672ab8ba394aae17d662ab842d90aaea3227caba655972ae1c7e6cab85a682f7a99571f713a55c5d1ca9570cc73255db9cc89570beb3c55c286cb1570bad11d35a2aee15648ab8fa68277ae1571f712855d1cacc15709812055c3604fe570e512f95c2544de5709572795c34dcee571ff52b95c36e4ce5750d3342851caea8a27b2ba5be96cae96566b2b8fa6823ba965772c13995c7fd4a657461131d958caede62432b86dc9f4ae5c027450ae95c5ffcda571fff2695d68acea570b612a95c7c9cca570ca72295c5e9cf2570c672c95c259cd2570ae72495c379ce25717e72895c305cc2570e172095c5d4cfc571ff52f15c36e4dc5764f52715dbcc4ec572e012b15d4e44cc5769a12315da044f4570dfd05b3568ae3ffe6a2ba1d9928aedf96722b84af948ae2ffe622bbe15908ae2ea6175ebe15c5ffcb857175f3615c7c7c98571ff53a15d90aca8570ad53205590ae2fba442b846f9e0ae1b72582bb8159a0ae102e482b841b91c12e0577fcb2815d97e4c05708672015c7e5c8e097fcb84f397f2e13ae4704b7e5c5ffc9f971fff3be5d572caf970d6733e5c2f9c8f9708173de5c285cb7970d1735e5d002c9797175339e5c36e4a797615131e5c5f7487971f3d3ee5c2ef4bb9744a536e5c5ff49b975d0b3ae5c2ae4134d55cb8bff9972e3ffe45cbba659e72e1d3e59cb84cf9a72e173e49cb8bcf9c72e10be51cb84ab9872e3f6e41cb84979fb2e16de5ecb8bfa9bb2e2ea64ecb903f9db2e1d9a56cbb7a599b2e1a7a46cb9e2d9eb2e1b725acb84959ab2e16564acb84699cb2e13a652cb85d998b2e18e642cb9caf9f32eb6025ccb85469b32ea36a4ccb852299c4ae9971f712a65c5ffcc9971fff2265d002cf197574b2c65c2c24d1970f092465c2f5ce19708372865c28dcc1970d372065c5d4cfe970ad52fa5d3d2cde970eb92e8553d2e2fba774b86dc99cc2ae9717ff33a5c7ffc8e97594b3da5c28bcb6970def35a5c5fbc96970c1f39a5c387ca6970b1f31a5c5d4c86970ad53ea5c36e4ba97472536a5da1449a97737d3aa5c5f74aa97519132a5d742c8a9729113ca5c2ae47501594b8bff9a52e3ffe494bab259c52e136e514b86bb9852e2eee414b867b9f92e1dee5e4b85fb9b92e2ea64e4b856a94292ec970ecd28525592e2ffe664bbc059192ed9167a4b84ff9692e10de6a4b84df9292e9fe6724bb8c59492e10a6624b84669092e127e7c4b8b8c9712ea8166c4b8bff9312e2fbe744baf1a9512e78b6644b84959112e1a56784b85959612e2e56684b8f959212e11a6704b85699412e13a6604b85e99012e3fa67f8b8f9997e2e15666f8b85d993e2e1ce6778b847995e2e1c16678b862591e2e15967b8b861596e2e13566b8b843592e2e1c66738b84f994e2e1e16638b842590e2e17967d8b8fd59762e13d66d8b86399362e1816758b8bb59562e1996658b8be99162ea36a798b8fee9662e147a698b875c9262e448e342eb8c5c3ae4a3170ecd30c5d102c831717dd3f45c34f4bd173c5b3745c24ac9d170b2b3b45c7cacad1708d33345c274c8d171fd33d45c2eccb5170c733545c5dac951717d33945ce57ca51724eb3145df22c85170a452e455f22e2ffe47b2ae45c891c6add6c8b8fb89322e10c6748b8ba99522eae16648b85169122e13c6788b855f9622e3f7e688b856a9222e8116708bae859422e1972608b855c9560a811717dd3f85c36e4be1724093785d6c249e170dfd3b85c3854e021570ba98599c2e1cde470b856a9ec2e1d725b0b86dc9ac2ee6164b0b8bee91c12e61760d33a1954c2eb816630bb68590c2e1d727d0b856a9742ec1a664b2b685c5f749a172e6f3a85cf16caa170db93285c24ac8a170b2b3c85c234cb21709d33485c7ccc92170bb33885c31cca217395f3085c3ae4821717713f05d282cbc1745733705c340c9c1717fd3b05c223cac177a0b3305c7ec48c174d991def5e82e16525a0b85229a82e6a6e215ea505c2334e4170d3f2905d46d4c4170b292105c2914f81735371ab75702e9fe66c0b86dc9302e8e0a740b8bee9502e1d9a640b875c9102ec1a651b2bc05c5ffcb0171fff3405c29fc90170e7f3805c35fca01709af3005c5cfcc7e5400b8bff9ffce3ffe5ff386fa9bfce17ea0e7ea7f9d69ccefe77d732bf9dafcccfe7095323f9c5ffcf7e71fff2df9c394c1cfd) (ReplayFast.packedGroup 6 0xbeb227dc37acf1f7085b2c7ddec6cd1f70d5b247dc5d6ce1f70c1b287dc246cc1f708bb207dc5c9cdef57f7b8b9d97dee1c4e6f7ba96d82be29ef708633bbdd8decaef764bb33bddd2ec8ef70c5b3dbdc7facb6f70abb35bdc2f1c96f76b3139bdc7d74a6f77f9b076158dee1bd6437b8bf59f5ee10365d7b85f59b5ee3fd64d7b860d9d5ee1336557b846d995ee17f6457b852d9e5eed8f60e70acbdce3acd2f74d9524bdd76ece2f70deb28bdc5facc2f7081b20bdc2facfcf71feb2f3dc306cdcf7099b273dc396cecf7173b2b3dc389cccf708db233dc2aecf4f70bfb2d3dc296cd4f7787b253ddb1ece4f70e71293dc2e64c4f70a99213dc2be4f8f76b312e3dc260c80296c7b8fb8931ee17a2747ba6f6951ee1512647b8736911ee1692593abc3dc5dc4b0f71f71343dc20c490f708b1383dc21c4a0f70c71303dd7aec80f720a93fddc2a24bf770ea937ddc2ab49f770e6d3bddc3a24af770d4933ddc37848f7752db3dddc5c4cb7770e7d35ddc376497770e0b39ddc234ca7771fb331ddc2dcc877717f13eddc344419915dbb9ff69b6eead764dbb85589d6ee10e255bb8bc0996ee18d245bbaf5d9e6ee17d659bb842d9a6eef63649bb84ad9c6ee1ab651bb8ff5986ee183641bb8bed9faee11764ebaaf5dc2f6cdd77173b275dc3964ed770c050bbc55aeec97666bbba5d91aee10b67abb862d96aee17d66abb8ff592aee133672bb85ed94aee157662bb873890aee2fa27cbb8bc0972ee18326cbb8582932ee12f20e58ba5dc7dc4a9775d3b0544592ee3e5a44bb85e89e2ee1ce258bb84cd9a2ee1b3648bb85cd9c2ee17d650bb8ff5982ee183640bb865d9fcee1b8e5f3b84ad9bcee1d0e4f3b86a49dcee16da573b840899cee2f5a473b8bc09ecee18325b3b86f19aceed6624b3b86a19ccee1d86533b859198cee1cba433b856e9f4ee3f064154ae9dc2d24da771fad269dda4ecea770e712a9dc266cca770beb229dc7d6cf2770dfb2c9dd4f6c1791693b8be8924ee2f02713b8b888cd62a2771f71309dd336c827776c13f1dce3acbc77543b371dcffb49c77381d3b1dd0d74ac770bdb331dc5f6c8c770beb3d1dc7facb4771f5b351dc256c94777b1b391dc39c4a47717d1311dc2f4484774ded3e1dc5e04b8770a89361dc39b4987717113a1dc3a941791543b8bff990ee1bd6443b8bf59e0ee1036583ba83a9a0ee17d6483b8ff59c0ee1836503b8638980ee14e2403b872d9ff6e2e765fdb85dd9bf6e1c4e4fdb846d9df6e17f657db852d99f6eabb647db85a49ef6e1d4a5bdb8fd69af6ea8464bdb85e49cf6e3e1e53db850898f6e453243db84e99f76e45b25ddbb9ea9b76e11fa4ddb8bba9d76e16ea7c30aaedc7dc4cbb717ff22edc82a4f3b70a892cedc39b4d3b7082524edc3524e3b7171528edc3784c3b70aa520edc7c3cfdb74d952f6dd4b6cddb70af9276dc5c4cedb70ea92b6dc39f4cdb70dd9236dc382cf5b7090b2d6dc234cd5b70ad3256dc7ecce5b708b31b7954b6e10c662db84c190b6e14267cdb85919736eb02a6cdb8fa19f16a99b71f713a6dc218ca9b717ff326dc5f7489b75f9b3c6dc37acb1b717eb346dc206c91b70e1b386dc2faca1b71feb306dc306c81b7091b3fadc266cbeb7173b37adc2eec9eb70cfb3badc251caeb70e2733adc2aec8eb70bc73dadc296cb6b708fb35adc311c96b7715b39adc22c4a6b70c7131adc2a2486b708253eadc5c54bab7477d36adc2a949ab709053aadc2014aab70b1d32adc7c3c8ab7594d3cadc3974b2b74d9534adc260c92b70a13312d5c56e10c6515b8bff9856ec0b6415b85389f96e1b325e5b8fcc9b96eb8b64e5bb5989d96e13ca565b85529996e15f2465b8f879e96e13065a5b84ce9a96e14264a5b858e9c96e1cba525ba6ca9896e1646425bac0a9f16e2e865f14ae2dc218cd8b717ff262dc7d74e8b717bd2a2dc3b0cc8b70e9d222dc3674f0b74c712c2dc2694d0b70993242dc82a4e0b73679282ddcf543e1d605b87389016e2e5a4decbfcdc264ce7a95f9b9ff69be6ee3364f9b860d9de6e1736579b8fed99e6e1176479b875d9ee6e3f0e5b9b86a39ae6edb364b9b87389ce6e2fa2539b8bc098e6e1832439b862c9f66e12f25d9b95c483212db370ab126cdc5e04eb370c692acdc3164cb370cdd22cdc2814f3370d052ccdc3014d33717bd24cdc2674f299719b852d9466e1ab6619b8fdd9066e1d0e7e9b869397a6ef6366e9bb34d93a6e17d6769b84cd95a6e17b6738cb34dc2c6c8d370cbb3d4dc2e1cb537172d354dc7dc495370b6d394dd37b4a5371fad314dc39c485370a893e4dc5e6cb9370a25364dd1df499370d493a4dc286ca9370b1d324dc3784893708113c4dc20ecb1370a19344dc237491371f5d384dc5e04a1370c85304dc316481370da13f8dc3aa4be370d79378dc28449e3717133b8dc2644ae370e7d338dc22cc8e3750c906ec5ec6e3ee25b1b84589ac6e15624b1b84389cc6e1512531b8bc098c6e3e5a431b841291b22fa3708632e8dc5d4cda370db9268dd646cea3709e32a8dc2b9cca370def228dc7efcf2370ecd25895646ebc36691b85cf9246e10be711b84b39446e125e611b87669046e16527e1b84669200abc370863370dc7fd49c377beb3b0dc2474ac370883330dc320c8c370e833d0dc338cb4370e4f350dc7f3c94370b29390dd7faca4374c1b310dcffb48437381d3e0dd0d74b8371fdb360ddbdb498994c1b86f59d06e2fd6541b840d9906e17d6441b8ff59e06e1836581b85ed9a06e2e76481b855d9c06e14b6501b9b899806ee09a401b930e9ffae11620884aff5d1d34dfd70c7127f5cffb4efd70d992bf5c5faccfd70c8523f5c7fac15757bebb9f596fae2f4e6beb863392fae2fce64f4b9f5d6c24a7d70bbd31f5d7b0c87d75deb3ef5c5ebc8e495deb846690c4adbd717ff26f5c7ffc93d575eb8bff957ae3ffe65ebacd5917ae1d0a79eb86c2967ae130a69ebbb75927ae14fe71eb873f947ae1afe61eb86f3907ae17ce7eeb85eb97bae2eee6eeb84d793bae2fde))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x616729b3c31fcc6cf0a7f21b3c39fcfacf097f2eb3c35fcdacf0de726b3c2f9ceacf0dd72ab3c2f5ccacf0b7722b3c5ddcf2cf0eaf2cb3c2fbcd2cf17ef24b3c2cfce2cf099f28b3d826416fd6167bb339059e2ffe7e67a9139799e8e4e6e678bcf9399e139a6666bb33c5ffcaccf522704ff5999e2ffe4667ad339e99ea44e1f7ead33c5ffcd4cf52272533d1c9ce4cf0a172933c28dcc4cf0ef72133c21bcf8cf0e1f2e33c26fcd8cf7ea72633dc89ce8cf6f312a33dfde4c8cf6a272233dae9cf0cf09452c33c5e8cd0cf0da32433c7d74e0cf0b1d2833c3a74c0cf0d9d2033c2ca4ff4f0a912fd3c5cb4df4f373f27d3c7db4ef4f0a752bd3c2894cf4f0a8723d3c3504f74f1feb2dd3c7c6c18216ba784a292e9e2f4673a786d194e9e3eba63a7858e90e9e1d3a7da786ce9769e16526da785489369e71ce75a7860d9569e173665a78b969169e14ea79a78fb69669e6e7e69a785439269e144a71a78ff59469e3e3661a786089069e11820b70bf53c5ffcbd4f1fff3753d751c9d4f54a73b53c5ca4ad4f0aa73353c7c5c8d4f0ab73d53c36dcb54f0b773553c2bdc954f17f73953c7fd4a54f6f313153d83e4854f35bf3e53db1c4b94f38e73653dd144994f0c1b3a53c2854c8e154a78fff9929e8e4e44a7a7939e29ea44e58a7863f9a29e12fe48a786f39c29e17ce50a786eb9829e17ae40a78bbb9fc9e1d5e5f2784d79bc9e17de4526a793c5ffcee4f0eff2b93c287cce4f177f399351c9e2ffe7b278fff96c9eba8e6b2786ff92c9ea44e0b7eb993c5ffca64f1fff3193d649c864f0e7f3e93c379cba4f0be73693c375c9a4f0bd73a93c5ddcaa4f0eaf3293c26bc8a4f17ef3c93c2cfcc13159278bff9a49ea44e4927850b9c49e146e5127877b9849e10de4127870f9f89ecc4e5e2784ce9b89e2ffe4e27845e9d89e163a5627b9139bcc2cc4f17ff2313dc89cf44f5d472d13c390cf7216a278be39289ec8a20826b913d002c2ebd522786dc9889e67c64227aea39f09eb98e5c27aa139b09ef04e4c2786b39d09e8d8e0b16aa13d751cc84f09572213d1b1c166d7827aea39609ea04e6827b5e39209e16de7027a36385c7aa04f08633013d751c804f0e1d3fe3c21f4bf8f0c7d37e3c2b8c9f8f0ee33be3c2e7caf8f0aff33e3d9ed48f8f53473de3c3914b78f0dbd3b385af1eba8e4bc7a9639cf1e8b8e53c784db98f1e1cde43c784b79f71e1c8a5dc786de9b71e16524dc792de9d71e177655c7b9f89971e680674c8a2e3c218cf38f5d472ce3ddb1cd38f0d1d24e3c238ce38f0bff28e3c3914c38f0dbd20e3cd19cfd8f17c72f63c2facdd8f085b2763d4644fa4176c7aea395b1ef58e66c78ffb91b1e1b7a6850bd63d751cb58f68513563c36f4958f2e013963c21fcde6152c7874f98b1e10be42c78fdb9f31e125e207eae63d751cd98f307f2663d751ce98f43472a63c7dc4c98f5d472263d431cf18f08892c63c205cd18f0d172463c2c5ce18f0acd2f325431eba8e60c7bfa39031e139a0afebfa3d751cbe8f7d4737a3d751c9e8f7b473ba3c34dcae8f0b3733a3c36f48e8f0acd33985ed1eba8e5b4784e69ad1e2e3e4b4785ff9cd1e3fee4f74a9a3c3454c68f6e8528c850d1e139a087ebea3c273412dd5d478fd19b51e2ffe4d478fff9d51e2f865547be239951e179a454787319e51e19ce594787739a51e19ae4947876b9c51e14ee514784bb9851e155e414785779f91e13de5e47859f9b91e3e7e4e47845f9d91e1d7e564786df9991e177e4647854f9e91e92fa5a478ba99a91e3fea4a4786dc9c91eb60e524786a69891ea0e2424785de9eff2f88f17ff2e23c7ffcd88f6f872623c5ca4e88f0aa72a23c7c5cc88f0ab72223c36dcf08f17b72c23c39dcd08f0b772423c7ddce08f0af72823c27dcc08f17532023c7fd4ff0f632b2fc3dd6d410ed6f878bff93e1e3ffe7787bac395e1e3f7a67878ff391e1e3fae7b87847b96e1e175e6b87840f92e1e197e73878bbf94e1e11fe6387863f90e1e1b3e7d878ba99761e3fea6d8786dc9361ed2fa5106bac3c5ffcab0f1fff32c3d5a1c8b0f0f033cc3c245cb30f093734c3c37dc930f0a6f38c3c347ca30f17bf30c3c33fc830f0eff3f43c25fcbd0f1f9f3743c5d4c9d0f1ff53b43d8df4b60d56878bff99a1e3ffe4687a2439ea1e1a8a5a878fd39aa1e2f2e4a87875b9ca1e105e5287871798a1e195e428787579f21e1b5e5c878fd79b21e18de4c878ba99d21e3fea5487ad839921eeb6a0d2ea243c5ffcf10f1fff2c43dcc1cd10f1f152443c299ce10f0c572843c2edcc10f0c2f2043c35bcfe0f0eef2f83c2fbcde0f1fef2783c287cee0f091f2b83c5d4cce0f1ff52383d6c1cf60f75b50bb756c1ede626b0786dc92c1e5c026850b983c5ffca60f1fff3183db81c860f1f913e83c229cba0f17173683c2e5c9a0f08573a83c395caa0f0ad73283c375c8a0f17d73c83c30dcb20f0e373483c5d4c920f1ff53883c36e4c20d5107b7989f4aac20f76512083cb804fc0f6f312f03dd6d41aad6e078bff9381ed3567607baf59581e1a9a6607ae959181e1d0a7a078bb29681e3eca6a0784729281e10ca720784b29481e170a62078bc29081e1b0a7c0784c29701edbd66c07b8039301eb7f674078f939501e12ae6407841b9101e146e7807869b9601e2ea668078ffa9201e1d9a4724b803c7dc4a00f17ff3003c2d84800f08893ffdc3224bff70d6737fdc205c9ff70a173bfdc345caff7175333fdc7fd48ff70db93dfdc3b34cff95bfb8bff9afeeebf64bfb85c09cfee136e53fb8fdb98fee1aee43fb867b9f7ee1dee5dfb85fb9b7ee2ea64dfb8ffa9d92aebf717ff2afddf46ccbf709ff22fdc305cf3f7086f2cfdc387cd3f709bf24fdc7dfce3f7179f28fdc293cc3f717cf20fdc3b34fdf70b292f7dc2334ddf717df277dc24fcedf7175f2b7dd002ccdf70953237dc5ffcf5f7513b2d7dc2f94d5f70815257dc26e4e5f71f0f297dd65ecc5f717dd217dc2164f9f717992e7dc3a64d9f74d95267dd3dece9f708712a7ddfdecc9f7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62e7863f90b9e14fe7ce7873f9739e12fe6ce786bf9339e1bce74e785f39539e1bae64e785eb9139e16ee78e78bbb9639e1d5e68e784d79239e17de70e78bf79439e167e60e78b9f9c59a81cf17ff3fb3c7ffcbecf576737b3d6d9c9ecf09af3bb3d489c10dd57678bff99d9e3ffe47678b9f9ed9ea44e09beadb3c5ffcd6cf1fff25b3d751ce6cf) (ReplayFast.packedGroup 0 0x16b9e2ffe6ae78fff92b9eba8e72e7a07394b9e876a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b65 : f 65 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b86 : f 86 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b113 : f 113 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 73, 76, 78, 131, 153, 169, 172, 193, 212, 227, 253] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 39 ||| neg 65 ||| neg 76 ||| neg 84 ||| pos 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 78 ||| 2 ^ 131 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 172 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 227 ||| 2 ^ 253).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h73, h76, h78, h131, h153, h169, h172, h193, h212, h227, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : CertH5.Sinz.extAssign p w 126 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b38 b39 b65 b76 b84 b86 b96 b106 b113 b126
