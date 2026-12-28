import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217805837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 43432789794823) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 1946378251)) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 18144022454295) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 54428308889603)) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 99517816152213)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65424633258007)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56629748359175)) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 40136939708425) (leaf 57730333745221))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 100344827939109294114947140)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533)))) (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 61028197556295)) (.fork (leaf 100948774286038799349235726) (leaf 1712209))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 1761367) (leaf 103367511405016791359471638)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (leaf 1777753))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))))) (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 144476007394360208863641758)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6913024067) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627415068771) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (.fork (leaf 70926084186193) (leaf 62129722499121)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 2007157))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 113039213253971786519593014)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 935920755438411884356153589818)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16846315755)) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (leaf 4243725))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210995)) (.fork (leaf 4243763) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (leaf 4260159)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4325715) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4342103)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (leaf 4276581))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4424085))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4489631) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 4407775) (leaf 4456927))) (.fork (.fork (leaf 4489695) (leaf 4522463)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (leaf 4456943))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4489725))) (.fork (.fork (leaf 4407807) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 1335435) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 876555))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (.fork (leaf 1335443) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1794195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (leaf 1925139))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (leaf 10939990040))) (.fork (.fork (leaf 95667712540696) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 11677425710))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (leaf 1925315))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 116561923440716)) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24409314c5ea412393a298600825ac1336222987208304414112c29873c835e42f5209c29c14c35b41412099b06cd835ac2ed61f1b05ad85cec1ae20e190b8c87ee45e0235c98b6e822124b930d6d05c887fac18360d6b0475837ac1af61f5b0bd085c643dba17349164c7b0c2dfa1f929664c265418ca0b129264c300417c617910ff58206c18360a1b06b585dac11d60aeb04b58266c1b8e085b064d821ec1c822c010f68835c41a620a0907128265417120c651924c34b416252249864887e9414120e2504ca4912612660d4a9c24c30041ada1f030fb58326c3eb60d3b0fc38390417521ed10f8c8ba441c320d71043e838145313099d05bc4c62611d60c1b0bc84fa26139a0ade9744c351450c136898f8d835ac16753a898f948286255130d2b05198252c13960a2d0b7a4d22668220b829244c7c645d2228898bde8247261130aeb044348226125a30909f84c27a42f520e189b84c30041b8e17c706b5823ac3fd61f6b0bc88d4261c220e409284c26f412393909853683ab41411310986b58371a4213274104054f8263e7217629704c200412da0de3058085c0414fa096d0f768e544179617cb0738820cc14660a310618832ac11560e0314584efc663e20b8295f8c378c2ec60cab0555820cc14660bab073583a4c3fc531f19598834aa43e30e3b049d835ac2ed6099b06e385eec57823b309178c7e4c16253cf18400825b41bc60981053e8e94251e31fc5060a4c3c6121a1f1e9078c20045e42098097b8c25ac3ed60d6b047582c1c2f8e29c091b8c378c3fc60b230bd5828cc115539718bb182a7415560a3305154f9c6161a177d1b38c31d448220b829d38c28cc12952a7184d9832ac6ea217629e38c7ffc19a20c2d0be283a4a70e30de307018848461421fe29fd8c2f2c42412fb18419824aa6f630cab06d5820cc2e660c7304398f6c652a2097096d8c25b43e3a171d0bb18a6c669220b8298d8c300474c208eb0fb5839041c2217910ff58286c1ad60aeb06e38221c64c124b185b585dac163528b1859182d8a6163083305d9482c647420c1a9f98c7f1413e12f3186a187f8a6e632d61040d49cc611d61f6a9d98cb00413292b3185198202c1331233184788269416ca09f1048483a4a72630cfd0ff14a4c63fa608331b18484c63f120c149f18c26042fa209f09b18c25b419563a3185ae82d8a54630de3049582cac1066093305d583aac3fc61fc305b14c0c612da0a7d06f14ff46130208311be8c5d4413e127d186f187f4c1c6608330499832ac3f560b63062987f8a73a30de31e68820cc18e60bab14a887f8c1ce23ad1843985ccc1b5622d1862982d8a79a30de305d9832ac1ce20b6314a88314c12e61fe30b99831aa6ea30b43066849d462ec60b1d0f764ad461a220a0899a8c5eac3fc52351840085d44130208d50f9087ed272a30c0310284a54611e20cc90464827c27ca31f130ff14b9461002086107308260274a3096d06f187f4c1c660b330419824cc2e660cab0fd5830ac7b21205184b68378c17660873041985ccc17960bab06d58f6463dda176307018964612861fe29cc8c35b43f3a0c5d0fc9486461c8209a105ac4ba461ada1f1904ee8386275230d6d0f6a87ea43fea0e9d0f8c4b24610660bca9a48cbf841d552491869987bca7123083306554a24613fa1f929848c286c7dc20aeb07168dc46110e0e6c9388c32842ee13b11847582e6c1411331184758326a46230be304cd87e6c1ad61eeb05dd82c1c104e09950736829b41c5a35609308c2d244ac209950716831ec1cda1eeb06434d04610ea24118595824cc10952811872087c44172120118f7685df417052fe1849982caa6fc33b41050449f8617c60b9b0fdd87c1c2f8e3a610504829b4169209ad04ca85e4c162521e18fdd826527dc30be30ff58286c1ad60aeb04cd8371c110e0a090589826b414d924e1843a830641496173304f94838611d60c1a9fb0c399416252f618600835b418aa0e55044f824b41cda28a10bfa4b5862ed609fa9ab0c5d4c1625256185f1826b416920b1304ca8371c1ad60bba9b30c23ac3e0d266184d682c4a74c31f070be38c98658020e6c9130c35b4130e16c7048e891862dc616dd04f14a18618020d6d07148269c2f2e080f074785f6448820e1911d0c23ac3eb53da184788342416120e9292d0c32941d0a0bf894d0c3a8c2dc621a186b68331c3d8e0d6b057582a1c11b6091d18e0837a42e312ca184aa82bd269430de307018c484170528a19490827ea61431fcb049987eaa7e430d6b05834bc8612da0de3053e8d88276430d6d074e85e7413c523218598825942e912d2184008d00411e125218499838ca72430c69060c4a4862ed617069890c2b4c3fc5212184b68378c14fa3fc09b10c25b41bc61fd3071982ccc106609330b99824ac3f560c2b070187f8c75823fc1860187bb25f8308f10fff82fbc13e13bc198e08246257831ec905e48282247831f1b064d835ac11d60dc70f838a70658020a6c98e0c35b4177a1ebd048e4bb0611e20de30b7887f8a75830ad305be82e0a65830d6d058387c1c1ad608eb04b582a1c19361f5b048e87dc43d7a25410b8c49d0614660d2a9da0c35ac13352b418f76826041856173305994b50610660cab05b14950618020d6d05f4827741c8217c10f8c4b9062efa0cf49b20c2a241cd9264184de85c6274830d6b0475825ac19360e410f9885dc26883177d0f76491062f8e2c011ec04a10618020c9b0fad89e043ee217c1070c49e0618021f6b064d839042e6217709ec0c306c17361f0712c0c5e4417220a6d07368352413120a089740c35ac12d5368185ce838624d031785065e82862550317c505428305245030c010fb58326c2ee21f710b988a2063da20e409840c33f4104a17989f80c27a41c812f018600835b4175217a9048e82a1c130e0b8706b5823ac3dd61feb05cd85bac17223e01850487c441c81360184b68300c3dda1f7d0bcc4c806194a1765041c832e25803300105f14d006130209f10719824cc1ce5300184e982f4c1625) (ReplayFast.packedGroup 6 0x933074587b6418292395945c83ab45ee12d958f6c88a526b2b16c104b8496562ea21f0904a0825c2632b096d06f1839cc12e609330b9987f2c18d6329592c887bb2452b08f106f18c0c447ca17e31df282abc179e2a150419831cc179629511f0a82aac1d560a33049982c2c1d160dc5065c830543ea20ba504f84f85612da176305b182d0c3f861eec950ac25b41bc60a8b065585d8c16c60b43052987f0c3dda1fcb0499839cc52a227e586e28305277cb0ea506118b5047e0923e584b68378c56ca08330fe982f2c17561fe3120282f3c105e30a506128f164100208f104a182df42ec6397115f882aac5b6208f50484828cc6f620b8b172885d042ea92b6585d98342c15160cab0bb182d8c52ca240507174a59611e20de30ff185eac3f560c6b0519824cc2e661f0b070587f2c12e629511152827c44f4a0bcf155282f143ea23201060a49e9651e20ca512d24ae9612da0a0f0f7b837dc5b4b0b43071187bb24b4b08f11152827c4554a3aa5060a85be418e21f5107174ea96464a0e2e9552cd114178a0bce9152c25b440720aaf05e782d0c7cf138a5869687e4a514b0c2305b14c29611e20c730b85880e413e1372585f187eec2f8e2b259cc282652664b0bbb04ca48c9611e20b6505e28fc1413e208330fe882ecc19563e0906384b89619721f5104f8498961626096504ca4a89617760c7b06b587bac13360c871c844909612660eab11684a096530a0de29812c3a3418992025846c82d6417ba0b029be2c8c4414120a6513088e1e2678b3dc5060048f1615fa3bf09ee2c2e442f2208911a84497161ada0be3051283aa4768a0a65073287e941412099b05cd87e6c1ad608eb0f7582d6c1c760c3b04c38209c5d220a390589824743d8609789da2c35b4132a21f105dd87eec1ad608eb041d82a1c3eb60e19174887c6415d2091d051c8267412f12a458478832ac6f6208330fa888162688b0de30ff182eac2f560833051982a2c191617a5060a49e161ada1f5b04c389222670b0891072048e1614ca0c9104ca8fee4172125858fa982c4a730b0b2505894a61612560cab05c187c4c2ec52e85849582e0a6d0b17c71342cc92474c13a8586c482652550b08330499834cc17560b2b04d582e0c2ec60b6306298f942410b085b05c44fc161bc6170b05d5837e4760b0c230ff14ac161016274105c148c1617c60d890b928d4167952086c9282c23ac1735390585c285bdc1c4a3e049082c2b441c813e0584c2827dc3f4a09950fdd823ac1936228104e68dbe2580b0c1b05cd881a2480b0d4319bc8fbe42ec5300586f185f541b6a1f8b1bfcc20cc17563bf9850187f8a57f30dc70be38209c1ad608eb0f7587fac3ed61f9b167c4c7e62ec609b91f7cc2aac14660b0a9b7cc2e14130a16f704fb85b447092173106b84b3e618020b910bc88224419222228987cc240c19ed20f98bb887dc45ef30c0105c885e44194209c107204cde6170a0d430be282ae25af30b110bc84d5e61436308907364e5e6180217710fb8824c451013e7985ae87bb25cf31fe3185087bb24cf30ae90bac4e9e62eea080c953cc2f0c44c1327993f0823ac1936177107248292470f30a6d04ca8321c3dd60c7a9fdcc21ec15d60a1a9bdcc248c1b1927b98724829b277730d6d053a87b7416e923b984b587dac1ad608eb0f8d82c1c17361f711ecc839b27d731f7119888e9826d730c0104e687dc42ee20a6d0fe083ac4171a0a749a5cc37a46b9217189c5cc5dac2eb528b985f187dac5ee208eb055682e6c2f8e3a6119248282266732da9040048ce610020961162c4b4e63fb20df89a9ccc704695125398f8d8326c1d360d6b047587bac150e0dc70f838271c59312a398fbd823ec19f60d6b047582bac150e0dc70f8387b1c593120398fe882a9413f12fd986008282413360b9b06b5823ac1c360e3b0fb58390413a221689cecc31cc1ce60833049985bcc3f962319050c49b6613020c310fd84ab663f562668996cc243c3f7a0c0106b6838a41252090f058c87b3441b30b5b0fad8236c1ad608eb05758371c3e0e3a610f638b6625ab3096d06ae87da24ab30c33051982bca52b31fd3071982ccc106609330b99824ac3f560c2b13348804244b32491050c4f16610061eec962cc31841301345984008260416c228598fe9820cc3e6520598639827c27f33096b0fb5835ac11d61f1b05cd8e9843ee23d998544828225b3334a905364d666100217cb0415830ac14660d330b9987c2c12160b3304c087f64186209f8914cc228413013c9986a687cfa59330d6d0f66839b414da34a9184cc5af41b7a091c9f8cc200412da0a691c9087bb475120980998cc7df43dd9231984b6834f47ad12d19847882f2c3f960833049982ecc1ce63fe89f0cc378c17961fcb0419824cc12561fab07018e4c469412c1984ca82eec10f60d6b05758e8a4143617909ff4c27c452a20831073849fa63de62c6907384afa62e3a175d0f7648fa612da173d049e87bb26bd309030727497a618020d6d0714824a41c3121e985898fba61a5a38e89774c94843f5536e997d8831ca4dd30c1105c44eba61ada0be3045182a8c1626091d0be3823ac130d38e986d6821b251d30be304b587dac1ad608eb061385f1c45e13b69859d8e5a41d46170491b4cc4243ef53d698f9e87bb25ad30dcd0f6687eda4ad30e3304c04e5a61a360b3b055882c1242d30c0106b6838a416520e789334c378c19a631209534c378c3fd60b5b1c344f1a62fa209809634c34cc3f653469841a8260248d30b030bac4e1a62f221f1905f08c4a240d30a09064882e425f53087d0b8c4dea62f2237310bfa4eea61b5a0c6c95d4c34442fe933a99220829d411d608fa96d4c29843f423cf114988260253530be304cd87e6c1ad61eeb05dd82c1c104e099505368249479530aad05894b2a615fa0b829a54c2f8c13c61ee304c98c2a612a60b129054c20cc12660bab059587f8c19fa0b829594c2f8c17221749050d826b415d60b13043d82494132931298b948380c61021fe29714c7dc46622)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbab0fd5820cc12660cab0fe58fd0e7cf20b6297a1c25b41bc61ffd062987bb468860b6291a1c378c168617631bfc832aa4a870da9048e4e50e1bc60bcb05d58cbd24287080104788214414a20eb89321c286c17213a4385448d5e42f213243860087c642e320dc11f804d10e71220bca9221c23c41bc608c5041c4c10e11e2178910984fe0e12da08730b9982d741b560b6295c1c314c1bc533839d688378a4707080104b68378c1c2a2bcd17be82d9c16ae085f0b8085db4760629510639829cc12e60833051985ccc19560af3063585d8c16c62f3d061187f8c1a860e4504174ec0e66060c4505574cc0e75fa3a030bb1832ac1d5608330499833cc1d161fe90fb483914194a27e504174e80e3fd224029501ccf14103630910bb5824b41a2220849201c3914105e0d4314fe8329457fa0b630755824cc1d1627e495fec378c18461ef90ff182eac10660bb305458d2b253fb0de30fb48e2b415e60b6305198308c66a13afd86f185b6413b21f691c5682bcc1c8a176305b1828cc105e0c230bd58bcc25efb247d0bb1832ac10660c730679895f246fb080104788214418a20c7092bec25b444fa1f5d1f3e4c5f63fa23f31060a4f9f63fd23a7d14a88240c71593a7d84008240412061f68913ec200411e2085105288d33248fb1ed9114e8275c5779307d848685b5a40fb0bb30439820cc2e662e9d06d58a292577b243d181882004527a253d1b9e8daf452a20e731cec824cc1a420a6112b44daf6100222bd069085c844fd20a18915ec20047e7a08330b7989a0414c2333904c08956419d13f3d86798bcf612060ce89b9ec200412da0cdd1498835a416c6098104d58298444b1253d8433821142f4d293d8400825b41a860b43176689a041a421f5d04b687bb42f960a3305798e1c419d1243d8734825a460622fdd06a18a0b440d92fdd8400823c469ba08e50b728332411923edd041985bcc4d020a61169087d8419c22cdc9f6ec302c2e162e9d0fec8308c16c60bf904d585ec444b12cdd8ff983a6269bb08010478825b41bc62c5d0fb08338414020cf11f2e82d8c3df20c23057c8ba7410660bb30545831c4182a2a7106498b9e27cbb096d065582aac10660a3305e58202c3dda0b1d06cc4b1761002379d05b1832ac13560833069987f4c3de62a9c9bcec20041bc61ef9061182be45d3a083305d982a2c1ce20c1505308324c13022ee90ff14ba7612da0de305e582eac65292a9d84c0829844d01229d9ef68d534425a24cd144e83914165d289d84b68cc7452a20c730419832ac16c60cdd06118c652663b096d190e833743df20c230481820041bc63b2d04a187f8c73a217ab0690828cc15e61f68990ec25b416c60cab0755820cc12660c73060585c2c1d161fd91df6832943eba38ac9df6c23c4182a0bf90fe88fcc27bdb096d06f18350c168630311416881b456da38ed066e82d8c19560eab1316820cc12660bab074587f8c1b4a27e49c76c200412da1eed0be5828cc15e617690474834845c112b6d8400825b42dca286d1136820cc19560b63066e87bb42f961fcb0519824cc15e60e7304748240452a1226d8400831cc19e6295104808fec416d1286d840089ab411e1206d8400823c41bc639f50ff183a9418460b63065582aac1d5608330519824cc18e6080b074583714182a2aad1356c214414a20cb89556c200411e229510fb0833841d3134ad860a87ce418e138ad8400832ac1b5608330b99833cc10e6242d0fb44ecb61002096d066e87be43dda0bcb0be5820cc14660bb305798b8b2425b0c45072282f3a5c5b1f690690839c24c5b08010655836ac106617330679821cc16d2242d869085c841ce1282d86f18342c16160833051982f2c17560aab197a4af36100208f11c6683a0414a20a37166689334188a0c571df28e7d45d812ecd86f185bcc3de60833069982f2c175609ab197a4b336480a24cc9a66cc7e4499b0e450fcb4e336100208f115ba832043ec208e105708385c14020901067882bc455ea254d1aa6c39142f4d254d84b68378c3ffe2cf51e7a8e7d46bea17e312028350c2f8a1763065582aac1d5609ab06d5820cc14660933069985ccc2e16178b05a58372c17960db3058582e2c129609cb073583a2c16560cb30625821cc1b722e0d0fb28b23412460e2306568f4343dd92c8d84b687ffc3ff20e3105d8832b47a1a1eed07418f1c4121a096d057a85d7410ea1f549e86c25b416da0b7d1cb88afc478e20955047a828d414192e0d910682df47582397115f8823d478e1220d84b687bb41c463df5060a87de41ce237f505c18f1c4161a0b609bfac25b411fa08d5054185d741b6a0b609efac23941b621ff89afacefe41bc525f58ffe87bb273eb096d05d587eac10660933065587f2c2ec62da505b14abd6188a0866997acf8543fc522f59f908266a79eb09d9040c4b3d61bc616f30f79820cc1a660bab04d58fdd62ec6379505b14ddd64b2a080093bac25b412863e7895bac25b41bc61fe90622839145b2a3031143a82f3c105e1fd906058382c121608330499834cc19561fab041585d8c16c60e2306118ca5250eb08f1152a8a544636a0d39049c82f142ec609f10655836ac106617330605821cc10721fd106384c6d6496a26b5061183a944f2a0b62935ac2abc10720c0b0485820cc1a660cab04158f852496b0de3159a820e418160e0b0419824cc19561fab179885d8a566b08010478825b41bc62155041987f4c16e6170b05e582eac3fc6171306a185d8c15560eab04d5836ac14660933069985ccc1b660b0b04e5839ac1d160cb30625821cc1b721f510468827c4154a1fd1154087fe41ce217c304918388c79aa0b950bca85c0416c20db505868360c78e13cd58400825b413022e510f768388416fa084915f887cb43f9a17fd1caa835ac160e0c6d043689554191a16de92aac333415bd395585f18371c124e258490aac2ecc1956176305b185ce419f20c70952ac378c18e60e7304b9820cc1266173306558382c18d6176305b1820e46f2b0d431d8249e561d56) (ReplayFast.packedGroup 6 0x32c312ad823f43e2617630555826ac14660d3305c58312c11aa175d06da4956e12da0b830595824cc1d563a309f2dc25b417c63e1b056285b143d8a0e67040785dbc3fde081f070f8347c132a16d305dd87eec1ad608eb059d82a1c3eb6219b16cd82db449352d9b86f18e86c2fc632c30fbe8872c5e55219b86b687e14130a0b85168d836dc195e1fcf048e8e1241bd2173105824926e1ada095d048e8b46c65860cfd04b682e0c16560933075582d8c11ba21cb1a444b46e3f0a098505c2836dc195e1fcf1f848e1227c3709e71b0d4b86e5c1617629b0dc2a7c5fd5261b95b58d3aa7437244b17254a86e3f561fe2990dc280c7036096d1a44821d450563d8a9c0dc5f545e56358b15b5826145c952feb84b68378c14fa3beb84b68378c1b7e16d312b58c2ac17561fab0419824cc19561fcb040187bb44896171d05be82c74130a0a6306298c014551534eb84b68378c2eba0b5d0ffe821d43fc60c4b0f89834cc13560a6295b5c2eac3f560833049987e2c3f96390a92b5cf2ac1706092b069582cac10660a33049982f2c1016084b1795820045ca20c770b5f826fc3e1e21cb067282614170a0daf07178ceac16423b8b04c04ceae1002096d06da85d0413020a211c24823ac10061eed064e82554187e088d1b61893243e9e0be11b004f2ae3fa60e330419824cc12562ad905c14c2ae1bc60cfd1dfc4fcae3faa1eec9795c200412da16d305c18d2246ce2092b069582cac10660a33049987f4c1796080b07558e8ac3dda262b85aa8d1a27457080104b6830d411ba098105b1833043d820ce50bcc4a0ae12da0b7d0b8e82c7459160c749be5c7f2c4f9709330fd58efe257973c5919e5c20042efa095506da8303416420af504a08260263971fe105cc4872e1002096d0b698ad2c16da32c30bae82d7416c60aab0755826ac14660933069982e2c16560c4b05c1836d411fa1741046a4ad2e1bc6244b172585f8c65861f7d06f182e0c484a0b2a98a5c23c43ffe170905164b92e12da0de30ff18a09410660bcb174e87bb42ec634911d604912e12da0bab0fd5820cc1266092b065587f2c4ea20b829dc5c25041682179899c5cf604662217709ec5c7bb459221f8a9ac5c25b41bc62a8b0f7685f2c3f960a330499822ac3f560b231b854aa2e12da0b7d058e88dc414c52c8b86f187e2c18960833069982eac13561fe306298298a6e173e51053149c2e101617989d85c7e2c4c16084a9985c378c11fa3d0b84018280c4a15350b85e58f1624a173c0b0ff14e42e12da0c7515f4821d242171eed0ffe87f8a5c170cab07558982e1066093305e582eac165623f29e05c25b417561fab0419824cc12561fcb10084802e1ada1f0304d6835246e4a0c9910124afce130a0b6299f9c21a45d2123f384b68378c140608030ff18eb043dd929f384b487bb263e70d6d1b7982f8a7de70cc71d798df826de70c43052185b8a75e716c704e3823ac3dd61f07074d829b41c9217709c79c5b8c3dc6099d05e1483ce43661fe29fb9cc7043e312f739b2087dc26ee70b4506a2823da76e70be30409834b47751237386b683074143a0dff05bb85f4c1b9a3d81047587dac193617710fb88bde47f661feb050d835ac15d6099b044389ee41411287386e6831da60e70c490504481ce1b9a28609fd9c222474852fb385f18afe47ec221529dd9c2f8c3fd60a1b06b582bac13360dc7043d89894141129b386b587fac5ef121b3847e82e0a7d672e290bb8832245ef23ab385f18286c7dc20aeb0bc98dc425967096b04cd8f80249670c0106b687fac18360d6b0475825ac150e1f5b0b8c87c641b5209a9048e82fa41c813533905885e424a67080117288a544176a0d5505468260414620d8d073883a141a4532338400825b42da60b830495834ac165608330519824cc3fa60df305e5823cc1016084b07558d54c2ec60b63044e8c74c73a70b950bca836d263a7080104b687bb411ba0a231a4482f5c17ce233905a08a8c41a860aa89a69c25b41bc61f83042182ffc1ac616d314d84bd4e1002096d0614828a4189e0d0f068685b4c117a23c49aa9c200411e2179904cc87d841131215391c2826545832087b044882bac4c852a5385838ba047045225387038d14c58a7176b05b54d14e140e0e0706b585dac3fd60d9b167c4fe4e1cda353905364de4e17c60b1307328265443261707044385dac15d60cbb050d87c941d12179090c9c39b414da0d8904d68a44a4d270e2d073682c1c110e0d6b05758266c14360b910bc88324456a130938600835b43e06091504e98b004178e2bf90bb5824a41a521fed0bed8391c48d1391385e185b8a52273be305044c44e11d61f5b12f44f84e1b8e082706b587bac3fd60b070fcd8960244270be30fd28228c5649341384b6832ac1d560833049982f2c16562fe385c185df478b127e38f66836fa77c7099b0f92835ac117523e390f1825b27bc70c230fe88258c18e2173905fc4a78e12da3e1510f1c2cf41c7a1eec9771c8df4132d36e392aa87cfa4dc708f106f18305449c61fe3075282e9410722e249271c350c66f20963047c820e241c70b5b12f44fd8e1bc60903156185f8c2e2617c506a185d8c19560aab0755820cc1466093306f982f2c1d66080b073582cac44c608fd048682e0a44c7206306d38226468c70cfd05cc8266411523da104084818e1802096d06b68200c3dda0d1d05be8afc43f9a21a3062a839542ece089f044c8fa8c6f5121a39751830fa7d470be105cc4ba8e6d8608eb0fb58d28c2f2233c505f082a9c11320b989a51c2f8c3e061feb040d8286c1ad6176b05758266c2df60dc7065d827ec108e087b044385dd458020b13063683994135a099505048a88c1a4a0dfd04064a88e16220d110f924888e100237b107388a91411a23c689c11c2c1c110e0d6b05758266c14362cf89be1c2d0c658527c38b928e29277870de3196182d0c2ec60cab0755820cc12660c7305d583a2c52a21fe3072989f926d870c1b16028eb0e1a2217909561c8d0c6587096d06f18bd0c3fc6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9314748309c144e0e2706b585dac11d6099b0fa38226c4f023d8f8bb88cbec1745358f86008331c138e0d6b0f75825ac3e8e0e9b072085dc43e62173105d14ca3e661e388e9147c5af43dc60c3d0663835ac2f0d388f86b682f8c16263bf706e385f1c13da0d6b04758351c54f1330f8600835b417c60d531207827b4558e08eb060d83a44781e177106508390412d60d6b06a38331c72253c0f874d888dc3dd609c69207c3004447623fb18fd823ac2ee20e41060d89fde19420e909dfbc300417c60b1306e382f1c2f8e0d6b0bb5823ac3e3608c70fb589e046cee223a9b7bc7ffc1c1a3077117b8343413bd22f786b682f8c7eee16bd1d3b8354c2fba0b1311b4835d27eef0c0106b682f8c123a0dbd1d3b8354c16260dc705e385f1c1ad6176b047587c6c118e1f6b13c08d9de2ee2363b05d14e9de1802237b0f718eeec2ee21ec707208368415d60cfb06ba4c1de18020d6d0fff8343413be29b706138289c1ad6176b04b582b1c1c823a37105b82472536f0c0106b68b2dc123a16bd105b8390412d63bbb06b585f743ef60d74965bc36f4746e39910f6382dd415d60cfa905bc34d42d7a0d7518c4823ea4e6f1f711d9bc7c6c15360e9b06b582bac3dd60a87129bc236c138e293786b68c7046bb61ee30b8c87f741239263785e083752746f0cc306de8278a646f17dd04ba488de17c60d5319fd4b0de10020c0104b6835b417c61fff1d5387dc43e36089b064d82a6c1ad6176b047582bac12d6083b05438371c10b6093b05a38289c18361fbb046d826546fce09e506728c65c130a0b851ccb87dfc19fe0c17041b8263c17de179f0bd7834bc3f4a0c65056782c4c5f2e3e19102b85ca42f520ba9048e8390412ba0de9051087bb42e3220f10fbe826f4170609df06958bcac1466094113854815e1c320c05073c4be5e1ada1fff07068ba9c121a09df071f8af9c171222c912848c90a732f342707068865a632f0c4f19334865e12da0de304c282e14742e0b8905f08ec5c7e2e1f8304218298c1d56088d0499834fc16562ca89f8bc25b45fce39170fb68d39a762f08f106f183314111a0cef057e82e0c42120b989c8bc200412da341705ca85e543f2a27a7103387c7a742f0be3069682c4c18ca0a39161482f3a682f21070b898223413ae2f0706468889c19bd2fe79c828c3e26fcf170f19338879c63cd2be786b682f8c165a0b130632828e41af20e79052e8270a63cf1fff065f4879e684e0e0d0f6c8327c45ce34d3057e822341a7d22e78b778b39a79cf390b05c14b39e51ce34e7851b8bc1c73760dde9473c25b417c62b67069682c4c10a63a1b05b68b49a56cf0b89108382f842e2632c316d88999c7cce1ef50fc98390c5c353e678b6b8bc1c73760cde9333c7ffc2efa2a8905c14c99e3ffe0cb7048f82ffc2dfe1f5f1a13838343db224c69033c2bf417060af51d38834aa4f4f170d049682c7c1712210706da87bd42e2627c307218b22a534f0d431be14c69e2ec60b6305a18c91a5d4f1fff05868eb0c1c7d3aa78fff85b44197e0dbf0b8782afc3d7e0c9f14938fecc191a2b2704f282e142f9e1f971f2d830ba564f16ef1e9387b646a4d3d278f6c8b49e648e293a9a93c38bc16862e1a9c93cf96c15bd292787068feca624f0c1b06ed87eec1d22085904ac82652744f171104c04a89e420e32278b898889e7a160de29e13c5ef44a112c27875885dc2684f0be30f8d8326c47820d6b047585d4c1b8e26849be3c7eec18f608eb0f758326c190e2f729ee3c32241b123eb89ae3cab1c11d62107054487dc411360e9b0bb587bac168e09c71c894ab1e2e8e16c71c8948b1e3f761f0704ca82d2410d924c786468921a718f0aeb050d83a42618f223b11fd823ac3ee20a89108349d1e1b8e3f8705e34ad1e198e16c704e3835ac11d61eeb04b58266c140e1f07074d87dc42ee20a891323ccbec71d13a478600826841d613247903d8fa1a448f17710f8d835ac13360dfb0bfd828241d1a0ead06264fe1e1ad6176b05838381c71d13b878fb88f61c2ee133879cbc85b4414113d87957d89e025b0f09f105528aa024b0f0b1306e3835ac41c531878bb88da2411093e8784b68378c540e1eed05e5820cc125621db05c14f21e11d61fbb0be38b322490f2f07041f4e21e17c608131f744c21e1a6217311e7d4fc1e3f520e409783c32d47cb53707847587dac5ef13b0786008268412620a09054483224420e08eb0fad8261c620f31c10b8c4841e17c61fbb0f8385f1c132a356104364a81e16ba096c9903c7fac49660d6b05438c702680f080104b0831d43d820a189803c7dc465f617709ffdc300414120eb1056882c6c58a60e4099fdcc7043dc523fb86b687c6c1d360d6b0f7582a1c138e343a98fdc35b412d616eb06b587bac198e0b871a1d4abee1a6230ba997dc30043e6238ba9e7dcc2ec1c812cfb860082f8c4f76170d1cbd8390412621f3105048ddee15120c8904368265466f7175306d648dee1d36327b0f7585af4138e1ee29cbdc2f8c3ee2177105688282414920e4904ca821b454f717930b964c9ee1ada1f1b074d835ac3dd60a8704e3824741b7a1ee2903dc25b43f5609330fe58f9e24f7725391d1d4eeee1ada096b0b75835ac3dd60cc705c38c2643dc539bb864689102537716c7111d85af43dc53ebb86008371c2f8e082706b5823ac3dd61f1b0fb587e6c3ee217711c5dc3904166230bb85688282241770c01066387b1c138e0d6b057587bac12d60a87046d83a6c1c823f730be087dc252772e0b05b14c4ee7db60de2909dc288c10463a1a971dc23ac7b01363b8f98839024c771fbd06ba4e8ee3ee23a61054489f8244770d6d04c385b1c6877091d0f71826742dc5283b86b582a1a60770da10720480ee1ada1f5b04c385b1c6bb631c1048e82a8c3dc523db840285d942ff12ddb86b587c6a6bb70d6d1fb98c70414ba09e298edc3a1413f121db86298e4c27db73a1b0bf18cb0a6db70b831b3882cac1ac20933045948b6e49b63a1b17058ae0c16c524db84b68378c16da) (ReplayFast.packedGroup 6 0x1fff070694c842dfe68a104ef89cdc18020ad10544832241112352f04ca8dbdc150e0b8706b587bac3e361f7b0b7585dc41c820da1131d5a2863ffe0b0d2910838fc3fd60c1b050d834441ad608eb057582a1c1936087b0fb882b4415120c891b7b82652a6433dc721a058c8617c676c104e2832241b120e250b9287dc43e36089b064d83a6c1ad6176b047587bac1b8e0b470f838271c16265a2118f3832347b8d66218f8685e428c430acb130585b2ab443722111828c79a9443090305675c886c44231e6a910c38345d4d622185f18f71c10da0e0d04a993b04b5821ed90400823c4804263c10f80822043de217171f0d8339a8043080104b682e542dda096f042f8257c3ebe0e9f058f820bc1206300505c2833f4646563c18b7782004111a1ebf2ae0997041c0245c0aae0cbd4c1c1d65c1b0e0917065fd6248706ef8337c185e341305c28c69ac3830a37065b8335c3f2e0b85116d53b0671e60d6cbb60c897c45be5a8118f39cb04b5831f3f06df8253415bd72c1855f93304b682088f074f827bc3f7e44c0a660c247c17fe0c4f0faf9130686821ed937a082a243ee21f1b064d835ac11d60dc70fdd9e102de830c8d1be3839b4132a0b0706b58371cd0815b418b8785bbc193e1ebf0f6c9d50486830e0d1be382654684e3fb30fb85d506b8827141054487dc4193608eb0fdd8fdfc1329714186008841c11d61f6b064d87dc42ee20ad10b68839044f020e2f06d0836bc150a09233e20961041a862e0b07315f106a7025780ae20c2f8c10261713069689d1cb08237c73c20da104132958418b8694002d0830c011fbf87dc42ee20ad1054482224157e79811af783684c701578186b68e98411d6097b047d9ae061aea0a7506ce83752a7037d8106b658e061ada41813ec0c5c3474c208eb047d8261c1aea0a7506ce89422f3030be313c08319411d60b13048387c1c710d418186008d7bc194276810b8994002ed030be3058985d4c10da38c7044356a063ffe275f2000924043e627f0104ca832fc91020ad10fb88226c2ed6085b05f195c04d2020d5305895220617c6223f1aff82c4c1a5a3bfebf80c7eec587e08eb05688326c3ee15701be8083994447e0ad10fb887c6c19360d6b047582fac18366000be80c2f8c3ffe0b131aff82b443ee2089b0bb58216c197e6901869689ba292030be30bb887c6c11360c9b054d835ac2ed608eb0575837ec2ff61f47042d87eec11b6099518f393004d8020b131aff834b4a8016c0191ef82f8a98030be306a999002a8030ad11374590061ada23ff06b6827b41b461fa53800c240c3e9d50019113830fac0030c1110cf500061b8e3ebb06b587cc43e3617709dffc30043e62178d1a8f48ffe123a16dd0fee85c626bff0c0105f1891fc2ee21f1b044d8326c1ad6176b0475825ac15b60bdb041d83aec148e0dc7049d8289c18360e4117bf82c4a7eff0c8d1a134bdfe3ffe0cbf0600834b47afe3cdf075083a427aff0c0106b687c0c11120911064c8f37c166a0ea105d08247416061f5906b28c61c18721ec30fc9821742ef1247f860082f8c3ffe1f310458839047d76096b05b587dac16260d6b0bb5823ac2e261feb0f8d8396c16b60d470613826ec3ee20d650b6882a2411122cbf065f48afe3dd226409e5fc38d412392cbf9d3083834157e16ef0f5f8327c2e1e1ed906b68f4fc123a0dc3119f8a24467e5233f9513830fa7a7f0d1d129f835641d21253f86b6898fc1066092b05c1835f44f860a5d070c498fe12da0de305e582eac4215223f85f18354c707d2c3f860082eec74821fba9c1fc2f8c7bbe17710f8d8326c1ad608eb06fd85fec3f76099511efc5d4c60493ddf860087cc41c82096b05b5835ac2ed61feb0f8d82eec2fd61f7104ca822241cca219e916fcf17c63cd3cdf8600825ac1bf617fb072083a343e620a4c906fc35b41946358f1caf824724ebf0a8704c382e1c1ad608eb0f7587c6c173616eb18034e57e198637af0b714c57e17c60c9b11fd823ac1aa621e0932fca56412d93a5f8600839044176212e912fcf4bc586d3c5f86008ea7c1b020ad10fb887c6c11360c9b06b585dac11d60beb06e38216c18361fbb04ca8fa7c17c6081307328841c1312219f854883a427d3f0be30589834b474520b889d4fc2f8c68de389f04098babc2e4635c70b6889cda713f236f14f782f8c663e27810458823ac120e1f070be3887a2663f281f1c47834b4523d2d1f9230835b26a3f0e4104368fc8412d5291f950f87cc465821ebd1bb7821b415d60d0706d64a87e18020e41110fc25ac2dd60d6b0f7582d6c198e3a2e940fc2f8c2da21f710f8d8226c1ad6176b041d8371c12760a391ef7c2c4c15860d789af7c30041c8224b107584a7be18020be30bb887c6c19360d6b0475825ac1bf617fb05038371c3e0e0e410589834b410da0dad07468328c166a0a4c9bb7c300419d608db072082fa42e31236f86b68247477ee0a8707438261c170e0d2d06b585dac11d61eeb0f8d82c1c1c0e0b9b0b7587dc44c8e17709a37c35b413da2eaf1dfb8330c1a5a37af15a385b8a6f5f358f1d9087e4c51d20c2705138389c1ad6176b04758266c3e8e089b1dc38f63c3ee12eaf85f18204c618e0d5304a9826543f760c7b047587bac19360c870fb882a2410d920af9be382654684e1f7105448e984565f08eb1997c7d6c130e3a4e9e97ca8bc5a5f09951a97c2eec3f760d6b047582a1c4c9d212f84b585bac1ad61eeb05ad8e8be170e29369517c30044e6e0ad10b6882a24111227cf054382e1c1ad61eeb0ff587c6c2dd63dce93e7c2f8c651e081319278a33c6b9d3dcf87208b73e4e220e909ae7cc70418021ee3066387b1c138e0d6b057587bac12d60d1b04cd8236c1d360e410bb885cc465f63a470b8c4a33e18020aa306518f53c1c82096b05b5835ac2ed61f1b058d8b09a7a9f264f04758306c5c9e177114a7c2a6c1d360aeb0f75894da5c9f27f706004d93e549e0de29327c7d6c749f16c7149b4a93e4f960e329927c35b4123a0cc312078d63c7642)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb05048301c3e0e09312c845022612da0de30fc58212c9e130833049982f2c17560b2b05c185df411fa210aa584c7f545681730985fe89f0aa6130c01248483994132a0d2505048324440161749074893dc43f322190ac84ce5ec1c81690998e091fc292130be305898dc94164a0a6520f882822bc13320716bc5b826db624608a704c35b4f0e217bd072e82dd28c13313b103d825b469d6175d1a445c8261c620e70a904c7f8c104a74b1067e8ac12b813525134685b02654724eb11ec05d02612da175d0fae8938288130e6d3c04d36c414d9580985c187df442414809840082f2c185608330b9985bcc3f160b33060c821d4680e2298b3f8d1bc4141147f18f718278c1ada0be30f918328cce6153f1959789102c7e30c8d0b8f50fc617c6352f04ca85c9416260dc72d3885f1acbe30aa30442517c62f820e40bcf8dacc42e3159f18f7685df4594149f186158b464a3e3173330f8c2ccc5ca141f1860082444dde15ef1846882602dde331270748826a4670956f18b7487ba4c66146f19b4282f8af5e309390fec56bc61a1a090f070682434161e092d06888d5e4cc415cf19fd98b8a2d9e31f030fad87e1c5f5154f185cd87f6c14120a65064882362d1e30cc704e3835ac3dd6096b04cd83a6c600d5f71a0008b002dee352512eb853dc6640e0a11074855dc618760d3b051c825e2f6e30c1914f98200418323a892a5854dc618e65c71041985df45d095d71860085f64a2622c0106e385f1c104e0d6b047587bac3fd60e1b0f8d87dac3f361f710bb882824670e0c4906e8827041d21467184cd82e6cb4e30d6b04759c9c294e333870fb85c9c616b60cc704c38a4da84e33b37323885dc2b8e3096d0739824cc3f9625f4aa38c7e941609647186988ec44407578718600835b43ed61f5b047d8261c123a3bb904de835d41a6a083d072082084163167b185f2906c28f63087106f2829c2b7630bb30bd987ecc10660933069982f2c16560c4b1e735b6c63f0a59b0a6d8d72c417c575b18bec94944e06165b18504824c41c8179b1869a83902b3632db114158d9c293630e35049a824742daa0e40a0d8c20544cd20bab18588bb8a9d6308eb3b58c261c2d8e64b0b358c24748d630be305438261c1ad608eb058382e6c2f8e3a610536972c6125a0e2d133082822e9630cfd05cc552c61cd20980b258c35b4c16229bb04f1835d416ea17dd062e82472c163309906b6502c610021fa1053082602de630d6d05f182a8c11466731848e8330c16257b31863b82d343e7d6b318600835b41bd209e93198cfc1c1239433186b682ea42f527250b698c2f8c1412099b06cd835ac2ed60b070703829b42f1a095306d6544c6d1a25e3107069cb444fc15e3186df85b4cb8614e31998582e0aec63080104b68378c172a179504b78217c163e0db50fc58212c550a0c4abe18c7e6413295c3184eb87afc2e1e1ed92218550c61b6a643184aa8f162886316ef2fe896b04193e3926a418c84ec52757031844689f8467162e2918488dc1abfa3400125e889f84472a08eb064d87dc42ee232fb14d98266a97a375d106b58201c160e0c9f055f82234187e32273f285d74613360c5b0504830041ada0b31075685dc4448e1f1b06b5835ec1bf617fb0fa383a34109a17dd3d6883a843e697ad18ba488c84cca16ad186468e6ece5a32e2919c5823ac3ed60c9b17bc8facc3fd632791bf0553461ada1f5b04c389e14457e2542b468c32344fc208eb0fb58246c2e360c9b04bd85dec11f61f710bb88300486a2755107208374412620a091188821e44f094351baa8830041ada0e4106d09ae02eaa30c0106c087f0477720a75045a82cc4116232fb117a8dae2c2a31fe306118398afca30be30b968d412dca3080705839a942eca308fd07495594666f60be2b328c21941b45465185328802c132a6a5184369294654f60be2b928cddbc1239525186f1837c41c126321066982b4c2da61ee505f287f94bd4247a13d48832dc123e0bff04ff8313c152e1f5f0ff182eac10660acb3f48820fcc7220c9b047587eec191a3dc71a1382652c7230c0106b687dc42ee20ad10544832347f323a610720823ac1b4208fb04c395e041aea0a75066a89422fd230cb51df587ffcb582098d046655a461ada0e9d042e87c62f52367a125709fb84606255112d8893244d92274910b8b90842d9230ca721085324616ce4210ba48c2b7c100208f106f1908443ec20ae10f7887f8c17561fab0419824cc1c961fcb044685b9c12da080306418b2843dd95b11840082a041d020b37176087e5c17561fab0419824cc1a161fcb3288554462da27c10b288c25b41ada286d10a18390c113a1eed04ae824749c221f7105688322468dd4e118f8d8226c19360e9b06b585dac11d61eeb06e38289c3e0e09c72e0850846d0227c1194a787dc2b8230d6d05f18b47c2dc6091d32b08ec8462be27c305895a0461ada0b51056885b4415120c891a378247412ba16ef06f182f8c3d7e1fe305d587eac106609330685838cc3f960e2f22f08390c44c22d1f04758841c10262b46a2f0c200412da0db906148327c3dda0ca904c08288474bd7ee185f182a1c1d0e275f06b585dac3e360bbb05838381c6ef61f70a570c5c34c1c20a8707438261c170e0d6b0bb5823ac3dd61f1b05dd8201c160e0e0705cd85bac3ee22cfb0bb858386bcc21f1b044d8326c15360e9b11bd835ac2ed608eb057587bac140e0dc7042d839ec3f761f07067d8271ccac2099526d082b44d2c1656185f1836242e4a30a904365a58617c60a890644821b4420e0953106f8e21abcc30d6d0fb885dc415a20a8906448d1bc123a16bd2e30835ac14f61f7b066383754646e1ee2ae30c300417c6096b04cd8281c65f60e4104d08368480c2086d06d682d4c12a6228ea030c5c1c3e0e176b0475839ec11f60dd504ba59e867b8e20aea3d0c7ffc2dfe273705688222418023a5f1ea782a1c1ad61feb0f8d8b73a9b430c0106b682f8c142a0d5305898e8dc123a2d1f0bee85af413260975131b82e22bd43) (ReplayFast.packedGroup 6 0xe6d18d882c1c110e0d6b05758266c1436783985c885e443e222b50a41cc20041a1a5bb11d858d65418e97fd98fb587d6c130e3f7318e09fca42e3167d98686820d410e97bd9840082e6411820998a5eccc49c11d61f5b04c3939a287b30a773eecc34342faa3b0b043a53766120616cebaecdd8a41ce155d9bcec82d8c1a1a6e08bcecc34345c1559d986f192b64b7d217631f0a8350c3fc639430fd5831ac106609330b9982ecc1c660973229456b66534e1762b56cc5f6499b14ad98655836ac548a08330b99823243fa608731111533663ffe44d9041492362c9b30c9905ac5136661e20a9f0fff9f96491b3090d071f5c3661bc639f51fba823c41bc60cab055583aac1b5608330519824cc2e660c73060585c2c1cd60e8b04398a544d2b21fe307528308c182a0bc504f887f4418e27af105fc5a56611e20d430be2823f41d26082d16c35f966dcb2090d049f5b966d8b209b1262c822fc90b25a58a32cc2bec3dd60cdaad2cc34347d12090d0f6b82c3c167e7499066f5f1661802669906b65b166e8b24c59848687b9ae8b36459048687b5ac8b37859048685b9af0b34859382c82434147d4859848682bbae0b36059048682cfac0b33f63044a91e64af320d0d0fdb92e64470557998b6b82c3419ad4799865a95a644706307d25cccef0c10020d430bb1832ac13560dab0419834cc2e661fd30639832cc10e62951111182d0416c209210690831c43ea20b39185282434188a09aeab4cc243410ed669984948ba228d335a9927b45ea662fb27498ad4cc225458022e290bb88a6cc1b8d629985f182e6c3e0e2bc105e685f342f59749986a292462a933096d06f1832ac9e120eaaac4cd7c64704633c53c8c8eacaa1330c0106b682dd493620d74af8cccf1454063fb318485dc6610e66368ab8cc7e944cf167198688838447c017b1985c896c661d420e40b58cc3a543e2a71190bd654c66fa321f15310c8af02fa330d6d3e0c98464112a09bd0bde99ac2ca331fc906a285dc2f233092d07365646614da0e4911dc52466ebd25c08b88cdeda43e0d51198be394862c23361e923748b0041b8e17c706b5823ac3ef609873c745186614ea1f7b047d835ac11d60dc7290ccb00481d1621984cd9e7a417357c19a37495062b8330be3040783a3c109e2586aa0cdd7a481d246b10475823ecc9d1681985c18378ccfd23930a80cc39b4125a3ef2a00cc2f6c2fb60d6b0bb582c1c1b360bc7220459fa612da0b830ffe8cc62b7d30bcb0fe5830ac106609330b9982ecc1ce60b3322945b7a611ee09cd041f5d7a6152a2c0106e385f1cf3d30d6b047587decd6d149e9847d9dac2e3d30aad075699fc2c3d3170d2358903a48dd208eb047d9e3a2edd30be306e987b4c162546e98fb58bdc411d60b9b0be3936c474c152e986f1824ac16560833049982eac1d566150ba74c2914770d54e984a2929c2c9d30d6d1e139e3a618020d6d05ba835d419aa0ad53074de6c4123940e985cd87c1c2f8e78091d3053da6191a5cf1356855da63f0a08bd3b1851da648827b698475823ecd6d34e0913c252da61d520a2534b454da68de227e0b1b4d02c418325569050c575a6191a2372b6b4c2bdc1b9e756986469b022aad308010738825c42e420ac104c05a5a615d21fa504ca82eec3f760d6b047582a1c3eb63bc0a734c35b41d522e910f8c83864123a0ae904ce95dc294d30c0d3ee45c9a63fd216ef3234589a612da1f8b0625820cc1a660bcb04d58fd0aa8d338b9049d591a613ae7b2935d487f944cd2458905d587eac106609330fc58392c3f962bcb04b65dea61ad608eb0575825ac19360a1b107c5aea6de5273a8a5d4c240c136d73a98f6c8200412da0de32044938c412560d2b0419828cc1796080b04a58272c14567aa9055a82c843faa77290f76825041682177d0b7a82a741126314b0bcc5eaa6a862096cad54c30042f220b910f88832841412088906b85f2a62fa60dcd19978d4bc8ce2221f319499f2289530c010fc085b843dc20b17064b83a5c2fa60dcd2c945fca6180256f106b65bca65ca21ed922c45dca610020d61142c826028e5316e907205eca63db27a28ad94cc4243fd56b29971d85b1a96530be3056285b141329632985f182f342f9a0e8f05cf825fc16fe086d159787c1a8a530e712894825c2b2530e9110708ccba92530ae92a385c4a6dee208f6a894c200411e21f5104688f8c2bc533b3705b85b8a614120a6510055d8a6100208f105188ff428c5337d104c05e8a61002096d22c4960a44cd20bab0fd5820cc12661f8b0fe5831d410ea095506aa87bb4186a0980ac14c200412da4089063a821d412aa0d5504c0830d43dda0bcb0419824ac595167c984758301c3e0e0c0136c4949442ee2397b32d858f26198e0b8734845f72612da088d336485b4c3fca266905d587eac106609330fc58392c1c661fcb040187bb413ae4b8921c48cf2c3dae7249043b59b26ea9209d704b68378cc9924d890419824ac3db20b8304018280c3dda1fcb049987eac726164c9a3a49dd242efa09550f6c82004761673891f389d62497120db504a0820d46db577498f6b87b6476165a48a3a4c2004190a09e51d859ce249712438904a082604106a0db504aa87b5ca2917549b34485b5c3dae1ed91d8596924190a614925c494526f9120876b0a4c25b41bc6090304018280c3dda1fcb049982fcc3f560899290456926c492087706a29f222e493173f0ba29f222c49308f104b68378c97124d89041982ecc15160d8b049582e0c10060a030f7687f2c185609330b99839cc3f560b3314a887f8c5ca20971073882a4c6086235104f852e26c71273899b2782df479556389972890e2610020c751315821d2db130dcd1d9b536266a16096cbac4d7a24467209552cc451626795608fd38c45662612da7409240487bb2e3130de307198997c12661ffd150d57a2612da0c7506da88ce42eba265eb344c7b6412da4e310495834ac10660a3305e58252c100659f0be44c30045fd60dcd1997919c46a5e3b37110f949442ee2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x501584cd82e6c1ad608eb072d82d6c17760cc704c390f94132947e586869f764b7cb722517285af96180228110b7587bac170e43e5a0fc8fdcc63825f79178053796110a0b0504718338c142a09192a34825e2d3cb09e73d728375ca2c951e586a2835c2c3cb1feb060d8286c1ad608eb057582a1c1b8e16c704438fe4af5cb0c010fc0821042dc21ee106f0820241812172704b382c5c192e7fb90bec836443fd6081b060d835ac2ed608eb0543827ec3eb61ed92eb282e9cd6ca676538b283a5acecb0b45199782b34fbb217e6b5b2d58141d2e0b4522548229c5ca20d0d1b10575969aca6c65074b535961ada31c12a7c82d143e321ee9048e83974ad221ff4b8b2c5b4ca90951658f6c99992c2cb1fd30599820cc2e660cab061585d8c53c62f30b332d11942fae0def26329719484ca7dd905df82b34f8c94265b6e29f1962fb26238ae32c5dfcd8cb16d332325319611a617d30bbf99196ac0a5484a232c5bbcb0c97865bdd28b002b0cb74a5046982254152a17d304e982f4cdb4a4fa52b028347a9f4b5da533d282a7cf74967a5a1d2958141bfd7ba586e38209c6e120d6b0f7587fac3f367838a1d2cb004ac0a17feaed2c5e3cb8316da585f195a94172e0e570bab838dc2e6e0cb705898371c104e0d6b0f7587fac3e361f9b1b8496aa4abb20996ab52d1a94a90a0d1ea352c2a7c954a548506ff5aa96134217e8a552c3434761679d9043a87f541206321b06e785ffc612574a585f193714db8a4725056285b141cae080f0bb78207c1c3e17d92b228347c2da666051728836dc1a8a5984a392c30041ada6225062a839542eae0e5f0baf94ee4a2323091047583434193616c70bec82e442f220b1139128b9442f6e0d45328c8b8a46c360c4905048266c46220d6b3698822ec3df616e3327c829e43e4972259b27833f4795562258b5f830041ada7fc50714824a4109e0bed0ff69446411d61f5b0fc387c0c2fb225e9068c82d1410f97fc584df91ba4a23246b1047587d6c2fb20c013e1c9a114125a0e1118488390417220aa12a7c958141b7d6dc5be029a4129b8b638530e282e5c1cae1757071b85cdc196e51c53e029e412a38b17d93ddc587169c8a09b134a29d514ad8a60c50bc79e212ad8b0e5f0baf8237ca7725119184885d14fbb208eb04cf8326c544a17d9328c8240c2f223e1305988353c16220a0913498df146f260a1514d458316fbb209030bec9dd141bfe174511b95dd167c263d812ec2823ac14da0e6d0fb585b1c1c5a7d450bff85d14ca897d4585f19626416260aad04675d5161b9a16cd2dfc5951663e617fea2a2c5b1c11d61f07280c5a51617c60ac50b628203c2ede081f070f8347cdc8b0dcd2b2253916cc8a784506db559162fb24bb8b322d5e14948a7c05047b82b3487b14a4584b6961144cd20bab0fd5820cc12661f8b071987f2c1a1a087521c48fcaaf08b5d3927c2561162fb27044b422c5e4441127c38b822c34347616624905bb87ddc1d6e7bb9047b53e1610025b8504b655e161002096d0bdb974e4b70b0d0d1d85903e497124b09043a58e162f4616d322c299612bb0b0b070443835ac15d60a1b240259616abb20c76a2c2c26c43dde5184acc2d2ca417761fbb3bd4821eaa30b16bf0bec9c214153e78850600835b43e063d81047587dac19361f5b0fc3962141bda17ed043e83514ca3217190f8c87dc4134245f0aa42c3434f3b25c05190d5e216109e7c58ac42df0e41a8a092d38185c216f60a1f2704cb83434f3b23b0b3eec821d414ee1fd505668c86c11ed7b058b66995e2b60b790538825ac161a2217910ff58206c1ad6176b0b7d839ec13f6177506b6824b41a2267b915d45e416196e0dcd04cb5a41650e616ef28825c4161a1a3e5aa882c275c1bae56050bbf823dc2fb20d453b02c34345e0d560586868872acc0b1fd30599820cc2e660cab061582d8c2ec6277513e850816abf20876be02c5bbca8095c0584b682db43faa6269043a550162e1e640598188279c3d7e63f93ffc82b7a900b0b910bc8940161c220d112002cb2cc18017ff9a3fc821841cc209d725fc82004d5f20980a3fcd2fe4d7f20dbeadfcdf76418fd6bf98b699576297f31f5f0b6983434aed163f985668275c193e65f933bc5b7e6102a29511b749dee2abf30b0d3934597e6b5f20adea2fcd782483f20d6b04cd82a1c141254f906888d4ca83f31feb072d82d6c2f220e190b8c83444177a1ebd1780821a2b5f32e51357cc7f4c1c660b330419824cc2e66092b0fd5830ac84714cf985749d3e63f4a1704aa7cc2d14620d64f985f1838b417260bf4ac7cc2b6c17b664d8a47cc24741bd265f0a87cc5ea42d860b78a07cc3434761667d8afbcc35b413da1fdd0434831e415c56779b2bc82b7a8ef30e110bc887fac10360c1b06b585dac11d616fb0543827ec108e1f5b0bba9e1e47ee56579beec87cfa8af30c0106b682e44bc121feb040d8306c1ad6176b0475825ac2df60a87065d827ec108e1f5b0bba8c7047ee617193c3c8390417d2091d0bd495a441cba1ff505fa834441c5a1f251dd95e1e618021f0307088ea44104217f50ffa838b41bf97fb9854a8b004b6520d90a7dcc2a1c123977b98486938c2af73090d241859ee613aa1f9d04065eee6a23208eb05a28ccba97730b4516975cee6168a32d8a9dcc34445ec163b98b69836fa87730c0106b682f8cc57236c30589823ac1c5a1f6b0fad8261c1c8233c5044885ba43fd6081b06b585dac15b60bdb0b7d827ece5720c9905ac838542e3222bf14445cae6162209fd1d3c58ae61cca0c0106b68db0c11d61f6b04c383904678a08910b7487fac10360d6b0bb582b6c17b609db05ac8336419320d032a6882c44123a0d150f7e836a414b16b398f7692ce617961fcb0419824cc17660e731ed8574e610025e390f72820544cd20bab041982ecc3fe61f8b04b882b043e8216c1063a8260c2f315e39a41c8a54418e60e7304b9820cc12661733049587f2c18d64238b91ccdb0c11d66cf0b11cc2d14c6514239868688fcaf873) (ReplayFast.packedGroup 6 0x88d3dd2560b61ada1f03328683abc12060b4f2734959d415d20c990bac82b74160557cd86469d7a2cf9b1ff706b79fbd4dfe95bcd98899f332d79b089f0b8691862e79b0c7304b994dc4106617330495831ac41e54dcd85458262c10660d3305e585cacb01159cd85a883082d39b2fe304b65273611e20de3060a82a941d4a09f10ff1820b4eca14ecd843985ccc1b560b633fa685d8af59b0dd92d66c331c3d8e0d6b057582a1c11b66a74a166deda4f99b1fbb0f838e98414da0be329b489f842ea63a84bc66c32ac13560dab0419834cc2e661fd30f799dc62fe9b0e23103e57d36176608731fc1820cc2e660dab0bb18ce0c5d395b4d86ec8353ad69b0c0106b69fbd4cb1a0929069482e5c3fee0b8f0fc78243c191a594d3e2c9cee4af29594d8ff482004e7720a4f0bec85b4c73763e13047587d6c4bd20e1506a2831141c8a0eb706fb87bdc470609031cfa82bdcbf1a17e50fb296764a21a0d2104909e034d09a176315d282d8ad09b0cab06d5820cc2e66170b04399103463b55f8d86f182f8ce1b20b0f200c89a4c16b2175905898324410a60b530ff1829b41a860b070bb1835ac5c16099b2d7882822cb1b08f1364685bc42eae0a37059b8335c191a7e8d3d4c8265afd1b09b133d89da34190a41f4bb46c5f6483ea39bb05a2823ac196e1f6b0fad823ec130e2383330685ca4da1a0d74b646c30041ada5df524468315414aa788db1f885c7c2fb233a8a446dafd4190a1715230683234ee197f0dbdb8825b2be1b0c01342292fd4f871770d8600835b4737608eb0fb587d6c11f60987330694c3616ea0d753686820841cba60e8b686c3004821a0d1905d083902ca1b77b904868d04c12562bf30bb1820ccbae9510d840082d0468b1410d86b69983416ea0d75068c85b54ac1b083d048e59836784e0d6ca306c7dbc1bbe720d0b6982d14107d720d85a283514188a0e45041f87edc1d5e0c2f048193fd43db270d8a206c2ce418e1780d85e585f2c10660a3310aa87c2c63b5600d92e2828941d52091125ec5bfd6fbea1f6ea7fac2d3c19be0bd9317a59fd6fbea0ddea3fadd5a415bd7bf5857e87f1463956bf5befa82b7a97eb092d06fa8384461227b19053a5f7d6191a41f4aefac2d7c2fbe0c8d20fa832142e2a0e15068a87b64ac8a5319069f8243415fa34d2a0fac5f648ed17ef5865a87afcb6e96ef584b587dac2dd60d6b047587bac198e17c705c38c70413c66f310f7158bd6111a46e92c4c5f3d618020be31b928884c1a4a40f5050482d4c1a060c9118fd83a442e920a1106588390281eb0c1b05cd87eeca9e20a09064882994f8620e90a3bac240c3d9d7b7584468db0ab6eb30313eba5add613327bd905545cdd62fb209b106e69e5d4f9517d75b93a8c79abaeb0e2306118ba729aeb0c0105d483aa41c8208912c7c5e5d61802221f23388ecdca4a217710504824c418920e410708964a29ceb08eb3b3ac7dacaceb1f5b04c39a9d28ceb76e904ca5e9d61b9216c905045a9d62e327f290f8c5c9d6105242b507068223413ce7269281a8227c167e16d7058782bbc127e0a3f067787b9cfb6a08d30be98b004175a173f06e385f1c104e0d6b047587bac3e361f9b0f6c991943f0a0985043b9d3a4135d7db5a35a82d14836a1ed91d8594ad497125be50400825b410ea0c7527c287f542d826b38a0dac2794761617d9335a90814b7ca4a69043a59ad613627c88a35ac5cfc2da61ed93232832143f0a52b5843b85f64f91142b5a01a940d413ce55f9044f82cfc2dae0b0f0577824fc147e0cef0f7392cd4190a0b450b9f85b4cc8ca17e506a283914188a42050517826bc886a39f53c1a52cd63fd217d93c9a85f4ca7e20dcd210287b64c7f14d358fb587d6c130e310735988fdcaf26b173f0b69930d4135e6e35071c82e14d06a2c010f6c960d2dc6b0a2f0f6c9d81458020dc70be38209cd06a0d6b047587bac3f0a1feb0f8d87e6c10ee5aa91c24530d6130a6835160087b64ec094435972896762f06b616506f1560d6d5b22f06b41acafe42e9e16d93232540d6164e55f90f6b500d618020d6d0fba9a794190a09e504f39c55418820a410728825441aa217f10ff8834dc116e17d92d6a82adc3f0a0b8504c28365c10ae0a5728f287c6c11360a9b06b585dac15d60b3b0543824ec11b666d51a5c82472cdab0d6d0bd48a6243e315ad58be99f3541b2e0e8506c28295cb9aa0856be6ac3734bc515cd5a2aa823ac3f7617c735aa92354177a17a9287c951a43e3148d586b682474150e0e8706b585dac1c76173b23aa87c14132a09251d7451d5617c60a1506328f7bad6ab0be306f482a8c3d7a0885059d835ac16b60cc7048c82b8c15860c791664515561ada0d3b0f9d8261ca1f248f8b8aac7bbc2d7e0d6d05f19615414260c970b9b8307c1bda17ed362a85f4cf8aa1f770bec90954159a47e5043f50956d65231f2be2ac37348a8a31f2b62ac5ffc130a0a6f0bec9e154120609cebc2ac2ba4e4715855bdca82a5413a60bd3054f8300417c608bf058991e542dc21ee13fdc55e561d6e1f85052751e56bb4a7ba4bdcac22fca92a09b106f396a542f460b8504c282a7ccb2a0b970ffb85f641a1a361ab2cadd6c42d9a0d0d0bec9ea542f9e08af2f4a8e12411d636c31af457a5618020d810b98827a4d60a25c90f888e0a2f52b09d71b0d56a56b92a4295046f8247c2fb25b05389450a561b9a0a9f3ad85725618020d6d0494881cc149d5495863b87e141b0a17d9258a9dc54a23208eb0fad82a7c1a1a4f15048f832dc7cb54f1592f494fc2ee2b0c010fc0821042dc21ee1074b987941b214b1586f3836fc159a6d150fcb85f3c8fca092eb68ac2b34153e5e152c8a978248ef26b052d0a56456c22a5e0923bc9ac14a02a0a08b08ac37c4bc1247793b0a57856172e1ff723f28323aec2b5a15280a9f05414120c4922bc5685618020a15210a8bf648af20aa122fc5085612924578be0ad40541412641506b582eecb02a0994b20ac316c1b8e40051594560563fd60e5b05ad8331cd7c9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54fd06b682a6412060b4f057487e94f9fa08eb0fb587d6c3e767675371e838642dba4d75267c835ac17723324be7ec2e6c2db61fdb0fdd88924c9b154fd845e9c9d41c9a663cbc7ec2eec3f760d6b0475825ac150e1f5b2ed6503f61c9a7274bfbec2f8c82fa0e25049282824162609ad23bec3234aa3a0b910f8885e4418da0ccd25289b2f4897a0df505b585bac1ad6176b0f7582d6c3ef60b7b05c3998341cea171906f4822d282fb0995329e8219414120d2d06469547418da0ccd2b285e9f6198e1ec706b582bac150e08db313ed0cc47ee5427d84cd82e6c1ad608eb0fbd8331c130e787d3c8e839baf0fb1ecd3258561f63e1a36c2b43ec2e6c3f7617c72c0e919d2c0fb0dc70be387f1c104e0d6b047582bac3dd61f1b05ad87dac130e1f9b0fff962f4e3ba0976b1dedeaf4bb7943bd847582e6cf4e95dbd85a69e334be9a66050bb182d8cc6d20823051185bcc10662e9cb8dec35b4cc1a0b7506ba85c6419aa560cb75ec5dc43ee21ed10b689e3b453667b6cbd5eca544169a0c730419832ac2ec60b6304118288c63295cbda40e82b3ad97b0c1b05cd83004172267193310512f6172250053310562f618021fff2c0e953a42ee21f71069782a14610e17aeb79ec2dd41aea0cd51e5f55cf6147a451cb39ec391410d20d18bd9ec25ac5bb617710fb899db4152a78ecb19ec7eb41d2a17acbe9edee9458025f0cb69ec2f8c3e0e17c73b368e982ca7b0be31e439e472f27b0a03389e83434827a513cb89ec5c3cfde9513d84008e74c12d9413d86f187e2c4152084ab71ec35b43eb676751b409b3c2cc7b09e706df9e8f6117a5aad0ba69ac7418ed723d847e9add2a47b1fff0569899a417560833072587b2c181a2e41057a85f841459783d8400825b43ffe77dd04c087d042ea20d55051685ed42dea1fd51a205df7612da0835321885ed28fbb09d73deed3c7411d60c1b05cd8296c2db61fdb06dd87eec3e0e0c4704a385f1c1c4e6cdd0663835ac12d60a8706eb93b72e3bb0e8506c285f647ee631c12ed690cc4179d4edd8bec91874e00156dd85d585eac3f5608330519824cc2de60af30fe58286418323f19308e833a2d9bb0dd7326e82b7ae9bb1ee32d4e8278ac9bb0c9f04f385bbccd3a0a3d18e082ef43d7a0a8707438361c170e0d6b0bb582bac3dd6173b05bd87fec14760bfb0b7587afc111a17d9259489d7c1d1a655d063b82afce2ba0c3eb2aec30043e460aad0fc6831341b421f34b8aec200411e20de305f182c4c2e26639d0fb182b0c1b260993061c838bc132a086d1163822943e5a0a0907048280c3fc60bab0bd587eac10d60c6b0419828cc12660d330b9987fcc2ee60e330bf9825cc52a209f138008396499f2089906d787b641b8a0afd0fe89ef64744e0848b1ceca684ab3a1f4f0b6c8d88476162e513cce556763e06530939849e5b2f33b1f4f2b4e837c41d5a6e5104ca82924109a0bd50f9a85ed414420d55107855a76f03a0a08b34ec7b8c13c61f232d4ec3a8c18020be30bec92ca4b23a6909058982a1c15860d9306618264c1ad6099511638396c16b60d650b8c87c64a6120d590434837041d216f1db38e830aa9e3b1f5b04c385b1cb639671d8b99987c496717b1d8742836bab63b17d9149b5ac76cdda656d2d565cc76150e098705c3835ac11d61eeb0ff582e6c2dd62cf8aa8ec20a4fbe9651d87188dee28a3b526d2d565e4763ed66dacac8ec25ac2dd60d6b0f7598f22a23b08bd3176584761002096d0450835a42f6a0c9d0f765d87616760d6b05ad824628c3b31c12d665e87618021f1b054d835ac15d6096b046d833ec2e3242ed23945b07618020d6d062a82954173e0e5f2d765e0761aca43f0ac0ec2b2413920a08a40ec378c1b8a0c1506d2832943fc62443067e8350c46620eb8abf6c7ffc3e325dad219885ebc1a5e0ca513f25cfb618e60e7304b9820cc12661733049587f2c18d623e3340c597b618020b7506ba87f04607569eda6e68305293db0c0120f68c41c4a826aa4a0f6c3764ffb17eedb77689d7c63816eeda00089d7cd1e247f0ab76c5f4cac8966ed86a285f64dee17aedb714821b2b5db6bcd0b8f5abb61bc608e507529a5643fc562ed8ba696dd285db0c0105ba820843e316ced85ba835d42e321f1905d0820841c8178ed84b587dac1ad608eb0ff582e6c1722672d0bc85fdb618020b7506ba82f04b631776daa4c916b4ca19676d84b58fc84b2317b6d8600825ac133665b0a5b6c3764199d736d86f18209477f1636d9f44831da86db0be30fff82f342f9a0a7f0f6f832343f59656d8be99eab4b581796d85cd85b6c3fb61fbb060387c1c128e465105045f9b617c63e132ec29f0e4ecdb0a6d07168f2a2ccdb5a6d0ba68353418fd5a6d841f82d342dbd4a6dae368373ae4db1f5d04b6549b6a0da7c6cb136c323484db0b4520fa5f1b6cb5a6c6cae36d8bd42e7d6c6db23683764f0da0b4506df591b62fb2090324365e1b6191a42ccac36c2d14188a0e6ea436c373c168a6d68a836c323480d9606db9e68378a80db5fad06a2907d2bf5b5bad047582e6c3e0e17c71600829b4e3d27b30add6c7dac11f60987330694264f66163ad86f18305419262226aed6de7c43e316dad8fad8261c4f0a660d3cf8596b6112a57cca2d6c378c3ffe46213bdc87d341256092304198398c17560d431dfc5bab63fa60b33041985ccc12560c2b34e65eab6112a5f70ad56dad3411a60915058a82254152a2c010be98274c17a60dc705e385f1c3f8e0d6b0bb5823ac15d61f1b05ad85f6c1c8e1f6b04c387b6ce65a0e0d229697064f659672d84448c1ca8e5b090d0b9f5ecb6ebd27ef53dd28243419bd732dae9687e3c16be7ef53efa85f7aba5b09d7329682e3c14be7ef533fa594b63db2592ca296c3004a25a0d6cac96c30041ada67cd3f16944b618aa0a553f7a9e232fc5b5c192b169fbd415be0c8d234c558b6f45a7ef52be687edaf45b4a2d3f7a95f34107d4a2d8fc299814d85a2e5136d88bcac4c36313ab616d5f345c165ad90617960b419be) (ReplayFast.packedGroup 6 0x53d38504821941a92477d04ca5774eecea08eb060d82e6ce04555d387429d58acba7082924e99e74e191a17d92b9e95b4a93a7083f38e9c7fa42fb2090337695074e15b216d904ec9bb4ed2c60dcea769c3004bea60d6cab69c3004c1a60d6ca369c30041ada08d3133482eac3f560833049987e2c1c661fcb2929837fc2ffe08df2729820a4eea60a3d11f4820fc2fb20c8d3069c910411d61f6b2fa9c7d6c11f6098729865dd4eb55a6353041f85f64e5c6377333368b944c8a64ffd0b9f58d4e191a17d91220823ac3ed608fb3e9e830041ada2441047587dac3eb6097b047d8261ccc1a0d7505ba9b4341cba7312a729c3834105217d90686820fc737608eb0fb5823ecfa7a472ca929c5afcf0a56253860087ef4191a3d813629c23ac3ed61f5b047d9b3b2c8a7080124c9825b2f0a709bf2c29c2d1410527992a429db7e4fac677b90495834ac2e5608330519834cc17560e6b04c59abb4d2b263ad29745ae4e46720c193f869db8aa727601304db58e4e105217d93b8a93c4abb270c01334985f641ca209513e6a8365a8b2708292cc95e64e2fb24f12acc9c5f64168a5928a4c9c200c19061eed04aa85ed4106a523d04c05ba4e3f221727066b820a4cd270b450bec94c4af527179105c88c90c8cb27f6cb949c7c6c19360d6b04758371c3f764674b649c7e6c8ce21eeb04139dba2c9271fff04ef90d8c2dfd589384b69cb8c2f464f13067682bb4ead217df0ff49804c8ee94f138b878327cf6255713855398d8c1b4d471386a693b8af62716ef054f9ac4e3e1e531323fa5cc4e10420dd4a989c32d41a1a0abf04f38275ca2267e13055e88fa41856173305998b944e226601325d45c44ec0267882a889c7fa4c02656133f09d6ab4e6ea761323ee94fc2ec273c99063b5584e147a093d11f482f2c2f961fcb0415830ac10660a330499834cc2e660bb30fc58232c11560e730ba582cccf106550329f891f7480260c76b009c3964bf85401385f18ccbc8ce2352f04758306c14b616db0fed82aec1b760c07048387c1c128e17c734f19e9f43dc609e3056182c4c1aa6095304ca821b41c4a4a50b4f1ca544c3c6090338e18233ac3c70d4d26e1828bc2faa0a03129953b8eebb24b38bb71dc9b4adb956e38ff49a58acdc70801064090d8c19cd5ae3840083a0486c60cd6b971db38c141e0a4f21b18243c191a5bccb671d3d8cfec660e304b78217c12be1f5f058f85b4c117a5903337682edac1c70dbf21b182b7afec70d950b8f90d8c11bd4f63865a9ed8aeec70c0125b1835b2cec723e3164882a2af6c70c0106b69547496c70c55052a98fc4675163638ff493f0a86c70cb532815f58e12e6606d0b99831ac4cd175638400823c4de3a0e710fe8830c48c5169638fff9108c190a1f15044a82d141c8a586d1bb9832dc152e0bff04ff85bfc3e5e0d0d0400825b4bc4678230726929b4f7460ad3133482eac3f560833049982ecc3f160e4b0f65838cc3f962e5111f49e0f43f620c3104c08200c1aaa1eed0bda85df4a4797ba3ad9194e8c136a2e510f6c9bab2a747080104788378c3db252232c5185cf447d20eb505e585f2c18560833051985ccc17660a8b072587cac14d61773059998a8c2f8a08fd154092734154a089304f885bd43ea217e1136c58a8e100208f106f187f8c3e860ea524e682f1413e21fd104569d08ab14777b90495834ac2e5608330519834cc17960e6b04c5825b4100622270f7685f142e8649ccad91c25b41bc60c730739825cc106609330b998342c3f16092b071987f2c18d62e5111f49dee415ca0803050183a0c3dda1fe30ba19d00abc4717e514a8831cc1ce609730419824cc2e66092b0fe5831ac47d24238a911c2eac3f5608330499824ac3f9623e934e65d08e109217112f7887ec288475fc306df5e08efdea23e90615947c4b7d170238bc88b0141d1263fca011cb0049cea17c6afe1d3f0c877a41eca7e1d07b411d60c1b05cd8296c2db61fdb055d836ec3f7609070f838251c2f8e76e938e18c79a9b870d8522945d70e18023b373f7687dc42ee23ffb044489fda938709c11d2f5c70ec70609c5050a95b0c50e655032fa1828f4e6ea0c76ab61c2f8c136259433c6182ba4a9867083377a82c4ca6127cfd064c87c942eb20d8905a9821b2a9870e4d3f7a828f4888578c384eb91d0caa067ccd070697d0c147a7ef53dee8f262be87796d32b087b8c198e0d6b04b59eb328e870e4d05669fbd413ce0daf0f5f82afc47d2628305e5830ac199208330b9982ecc16661f3f17289c822b2870de305f1827941d0a0d8539c193e0cfdea0a3d0b9e9110c10ce1faf063782f3c47d2092505e587f2c1626083304998214c3ee61ff305f987eac11321fe3067e9add288870ae90b8c82d6c1ad6096b041d94c24f9fa58f9061c8224419223b68a7c1c39341a9a7ccd07069ef74175e092f05749f3d4f9f97383862b9a20c3f2d638385f1826543f4a0e65053282c4c1412171306968382483060a3d3f7a83934f99a086d07069120a83074c83072683734fdea56833d8e96a0aad070de306bb85ddc6f9623e8ad41c275c13ce4c83055f87afcc5070e4d05669fbd447d249f10f9f5320e10da221f2b2896b34e9b94483a3ee95942f1070dcd2a819020ad1070ae925b49f3f2e1070be30b9285e4cf5d94083860082f8c665e08eb36c4919c46a5e221f06dd8301c3e0e1f710bb88e5ecda060e411d83824c41026569cb681c300484e2173110825540e111a53f0b281c5e8c117a170f24815640e2e9a1ed93c9e5240e3d7e1fff3101831f41c2e0d17049b82e3c3fde0a5f073f87bfc3efe6a03288e835dad40709b10fe49fbd41c9a6b1cb101c22fc3ffe0cbf2e01c2b7c10521eef33fe5d00e1002096d040187bb412aa17b5041a8303413020ca906dc82a743e820e2b12248b2829ffb088d0bec9e194fcd967fd86f38375c13ce09bf0b5f87c3c153e40fd3d1e58ff65f6623851db982822bbfb69fd045e87afce3fa59fd05db9bdc41c9a793cacfec5d34aed169fd8bef82c7ce3fb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ed056e82f7443420ae30bdc831e4ec3a1704bf75dfee49dd643632b7553bae1d2e0b453b8a55baec0560ae6b375d5fcc839546eb84738235c2ede0b9f0baf95fccfec552eb854f8275cc0d65499247587fc41a6e0ad73c758365c89d709cd3d155e3aef4561ecd2c3582ada91d70be336b599dac12260d13058b82f7c3d9a0829289585f64ad55676bb5b58302415ce1ecd3e355adaec6d60b7f0f6f94dae3d9a580ab1b5d92ac1c9a1ecd04779b9aadad7556b0f6f9700c107d556bb435989acb4d6516b04bf82dfc92d70e7704e69602aa2d74e6b0726827342d7e0db73735c20a4db554e6ba0559e8ac16ee1fc90646944ac9e555a6b860482c5c94d70c97045382734b455626bac359ceacb8d57c6b864b968aab8d70be32055826fcb01609130414944ac2fb24eaaac35c39348b55686b874b85dfc1a3e08293119581ae2da677ab055b83a5c107e27e331d55deaeb7561ff1069b82b5cf7571ecd3d1556eae15be1ecd31d59ceae18120b173d1558eae815650ab31795f6ae2fb2601325105b6aef3567ef522d5988cc3d9a0adea2d5c7e14bd5579aba0d5926ac86c6636ca4d5c23dcdbd217ff04e69c74a8357726916b45faae11d67cfcaf55c2d8c427636e2a755cc79c2d7e66aaab55c5f4cc4a566abb95582dfcb0165aaba1b185dfc2fa66328b955d92ac86c66cab20e585f4c137e6b12b655c2f8c99570ac50b628387c97e564abac059e8ac3fbd78ab8fff823fc15fe0a7f2d158277aa157097f05bf9602a81571fff0bf78207c1c3e528aa795c2ddcf67a17d92eb49b4ac120616cf2495823ac1936462b375e821bc2e5e09853bb65b4ae147a09030b67924acf43a08eb0fb885dc411f665eca495c306c17362cf8a895c3214fc560d4505bb5f8ae168a0e45062297ecc2e5e086f34799214a8c570ae914205e8ae137e5a2b8fff9302ca8561f4505338259c12ae0bf704b782fbc9be679d2ba15c2d148095542b84b687ffcc0560ced057685c5c112e1f3732f9833fac057096d0fff91f2c3eda08ed070b8345c126e47f30fbf51f2e3ffe76cb046985b4cfb960e6706b38355ca51617eebee5cc79c2fb27ecb2ae59872c189d55cb84149a72ca3961f5f05a29bb2ad3971761054b82d14b12551cba0e59872e168a6392a0e5c3a5cbf657ecb855b820a497156ecb8fab98e4c3ebd76cb8bec87b6418021fff3fc585d842dc21ee104f0820242e4e0ea70fb38285c170217812a25832143e2a0895070a83454ca96099106b687fac10360c1b050d835ac2ed608eb0575835ec150e095b04ed87d6c11f608873306839b416ea0d7527c58335413ea08b5062c820f4ce79654b8f739652c1a8a08a6aca5d252c168a0e96a4a5c26443fd60c1b050d835ac11d60aeb05ed82a1c148e08fb0443829b4cc1a0e450622835d43f4e0c673d458243411b273ed05d38a544194a7bf2aa25d612cf71608eb060d82642b09709910ff58306c1ad608eb05439062a809717a333f95fe2e13ce31e706eb99a2a9f170d6d369e823ac11f60987379e5ee2e3eb608fb04c39c6f297170b4506b6927a4547208eb0f8385f1c74c20a6d0fde8d2a41aea0b75106c8331c2e321f1906b5820f41cba4fb8a0c5d98341ada097b047d89e1416ea0e5d06ea59a2ea5164df33b865ea2e1ada0be30f8182d4c1bba0b02a945c5fdc16de580aa145d67649d9a34590618831c299170de30fff8a54412060acf2445830542f8a3bf8a445c378c3ffe6aed0bd783114f23a0ae90b8c823ac16b617c706b5820ec16760c393a7c85f0c77f20be30fff85c4c1a860b1304b18268c169a17beaa85c2e6c2f36450b847582bac130e2785330690cc2e2170b3d11f182f2c3f960833049987dcc3fe60a8b073982fcce6da5a0abd05c7ffc94415a0b8fff8305494420de3072c82264e47a1fe305d29efd45f814c0b86468c79ae8171f6b06ad87d6c130e49ecbc05dd70c1411580ba40582b7ad01709872ed65202e120679f2b805c30041ada1fff062a829542ede0b9f0fcf9dfce1052788cabf9c5f4cb0a567f38be998e4a8fe71fef21795efce1b8a0c1533b19a7b297e756ed068f5cfce17c60bcd0be6820a4191a6cf3257987eb29be71f15064a9eda4f9e565f3850f835fc85e579f3a8f985dbc173e5b4d04149dd8aa3e71eef2779587ce173608eb0fb58261ccc1a5674a779c2f8c85e60bcd0be692db4a5e6436d367992bce160e283b330654bce191a6b18b179c5b4c8da542f384149e74af9e70e95314c573ced5da6932b679c32342fb2633d058387c1c1ad608eb04b593b4ad1e708f122d983934bf660cbd11f1838f418c6086305e585f2c3f96082b0419828cc12660d33055982ecc3fe60a8b053582bcc3e160e7305f987eac121629513fd9822648ce60c310fe88b56413e2567324e685afc105209bf360e9e74c15bd567385b282f145a7146738400909cc16ca0bf90ffc9ebc43ed20d210fd8509ce11e20de324e6830541d4a0aa50ff1827c468c60801047887f6447b61f69069087ec412126532bfd9c3294ef655fb38bff8237c1bfe65d2bbd9c23c447c6086305e585f2c3f96082b0419828cc12660d33054587c2c1ce6090b060a837143fb2317d12d0516ce105208010478988cc47c60b3d05e585f2c3f96082b0615820cc14660933069985ccc17660d73054587cac19560a6b0f85839cc3f56090b05998a5449e660c310fe88260413e270b3060a9a4cc184a4c32b859c378c16ca0ea50b7c8ddd43fc6089304b153cce100208f106f1839c418e20d4104c0834848a660b65075282a943fc609f10fa8824243fb223db0fd1994ce11060e92a299da4cc6b31793386469008c97a5693384788378c47c60bcb0be587f2c10660a33049982ecc15160cab0f85839cc3f560c15154082f143fc63de304f8588ce2ffe08df06ff820fc4fc679d2a619c378c3fc608c306118258a88670e31049189682b0670e6f2c369e47411d60c1b05cd87eecffa70c07048387c1c2f8e0b910bc88b004a7a60df107448edccca794bd395298894cbba5) (ReplayFast.packedGroup 6 0x170f3f7a83934e58e082932e39271c152e0d1f0bbf97ecacb8f0be304898344c122e0e3723695271e13ce0be337639db1c14260e130b9b91b4add8f176f05cf9494aed8f0be32d639494c179a17cd29c356b1e17c60ac50b6295bb2e58f1fff047f82bfc182e08370bf787e7c14fe16ff05a287ffcfb560d0d35c95631e63ce08293fa38303c151e0d8f2f7d8383afe8f5b47073385d9c3fce09170f8b82a5c19ce1ecd313656d1e13ae63ab13f19fc6ae68f08010fff9d91c15021f91072b85d5c2fae0837071b85cdcfc8e0cd70646913acea0e09970fc2832dc3d9a742abf23c32d486c67ef5217d832daec8f0dd706b682f8c3ffe4847040e830741226091706c7823fc1052644705ef9d41ca5361f8522ad82ddac88f0cb521b19c9d41bfe0e4d22035211e17c61fff34c382f342f9a1fe7054782e7c14fe0b7f04149961c196a4363393a85dfc1c9a17d329c3c21b4160e1f0706b5823ac150e1f5b0b6382d14b63965878f6f93deca6d6577b2c4d5a61ec10e7507064285c3c63ce082904f39ca1cfe3643633eba839348dd60be3265597ecc2fa609bf33495ca1e196a70873acd90a1eb90e0e1f3c2d5721eef360d85074293e6c1cde1f2f0bff85f64a0b6491b213e9446ae10f17a32bbd9456ac10f0e0d04f398c1c190a170f18f3820a4191a088d298390d8cfaea0e4d237585f64cd555307a9758337ac60f1fff340390d8cb00e098f06468383aea0f65070b879381aca0f08010fff87c041cce1767060b8245cd7f617a321b195deccdc66e07a27587c9a9c0f7a070bab85dbc1cbe580735fd5e81ee40e0e4d2dcd8275cb00d7207ae03838dcedf643633d15973eab80f1fff2c039a01c11fe0dff04149101e2fb20b4527555601e2f464cfab403c7c3c17c61fff35fd82b142d8a17f705b785dbc2fde0e1f068f96e6c105217d3072695912d7f731e73efd83654181e175f397d8237afbf709bf04f3825b4e3f616ed0faf85f4cb0a60e4d06e687b34c80a0bb6b8fdd07ec2e1e6beb3375507ee196a6efb2f7dda16c189d6efbac0583934b73576fb840087ffc15020e81072b820dc2e6e0cb7397dd6e6c2fa60e4d2c2950bee2fa60e4d3749573ee2f465ae3267dc327c86c668fb0b5f82b7c1bae577b3fbd5a3ee3ffe08d70fcf8397c2e3e577b3b2d5fdee3ffe515b2ead825da9ef70b7f2cad87b7aaef709b10fc2822fc60625b7b8b8787ffc94f60aff060b85fbc3f3e09df0ff4969ec47c60bcb0fe5820cc12660ab30ff982a2c14d60e7305f987eac52a27a2b072685f64f4f60e450622834bcbc7617aebd3dd3b6cfe755a7bab8d83934f1554a7b8ff49c9ee13ce627aa93dc2d848f61627b84df909ee10521eef054f9602c1c9a571b301d828f4d1e60bcb0fe5820ac10660933069982ecc3fe60d0b0545832ac14d60e730fd58242c52a24bbb0bec91aece7754bbb8622836bae7777f3b0757830bcf1fa481d05a79d9d415d21fa5047585c642f8e0b5b1600835ac132a083b059d82714187274f91371924a42f860bd104b1822e418e146bb87229fcec1d5e48bb05a79f2ec11d61f6b0fad9a02af9770c1b0be38b004bbfa0e0d05c885e4454d20d6b04869401419bd48bbbb3a82ba48046600d0fd29faaafe771fff311d8327cae36603b051e82f2c3f96082b0419824cc1a660ab30ff98342c15160cab0535839cc17e61fab04858a544d4760d2f2f1d85ebcf23a08eb2e5e87ffcb0fa4c8b071f578ee1bc65cf3349982d94194a0ea5044c87f8c1a863462b51dc3334191a68f339ad836bac4771fff071c9542c923657db14a8829cc1ce60a3304998232c3f96603b0bcf83334ddb6403ab01dc8f8cae35403b8400825b42f2a0855074f99474155d57db8400825b43ffe4ddb0bca821542f3e0ccd06469bb6cdfd60e9f05579e96c129d4ddbab8d88f8c3f9609330fd59276c63ce68f306d75276e3ffe791d04759bb6cf416587d3885838faddb7505b288d53b6e3ffe1f49236d820a415fd46db8fff9ab6c10520a7eb56dc7ffcf4560e4d216d820a42fdd42db8fff9b36c10520836b66dc7ffca9b6082905f75536e3ffe0829060b85e7c12ee5b5b35ad85ebc1d0a7b5b069791d6c2dfe571b349983294f4ea61f3056751d6e2f46509abdadd542cf4e95b5b8b699426ad6b77a7512829e472e6b7791d3c7e823ac18360b9b3fe95756e8ab60be30fff8304c3e2e515b057f5156e2d7e695b2cadc7f9c80b5695b8fff9e8ac139a0cbea8adc31dc139a765b272d9e8ac1b3e465aa72dc302494d5765b84738235c2ebe485aa32dc2dfc80b57a5b8652838c4ca3a1f4b04658332c10660a330b9982ecc15160a0b0445831c4182a7af122195e16e16de536b068f5a16e196a7baaa42ddc02c139a17b6a82dc2a5492362c00a02dc7ffc3fae496b053f5be6e1c9a7a2aa7cdd9e6c1ad9779b86b69c26ccf371ecd29b583874f4555b9ba5cd832d4fae94b9b8fff9566c154e17670ff38305c122e0ce73dd582a5aeb37175f224d5566e1ada0be30fff87c3cfe367e9b070e8304c14260aff3dd585ffafd370c010fff9f46cf5360a41061b834dcf7560ab6bd4dc7ffce5361f9f072f9126ae537509b294dc2f8c3ffe0d13047f837fc2fa61ecd05a2820a42fb26252a24dc237c3d9a700aac4dc7ffc14fe536b0bbf5c26edbd25fb2a84dc7ffc197e27e32c055fc6e3ffe09df05ef82b5c3fbe5beaab8dd0d8c63ce5b1b0fef95faab63709bf054f9602c199a0829064687bbcf2357d1b8fff87f5c14fe097f05bf85dfcafd67ef529b55e46e2da61f853bf59046a923717c7228587f1aa237791d1b309d86a823736e30bec9eaf4d43657b9061f5d86ef23a08eb060d87eec180e09073fbe5a86ef74a2c01200d820041c7209031fb1967643e9e238306229edd48772172905a0836bc11d60e11056a90a2c13d659cca00dc38bc1c8a700137f5dcc74cc1a7932bbf5d8ef46dc557ebb93a82f7c121e0ce72df5d602cd7d70e4d3f7a82b7ae7d70d6d05f187c0c1412086504ca82494162609ad045187d4c2e06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb17064b82d14fdd60e97064690d8c15cd579784ec82af4f04d47978fff82d14bb2e0b9f053f825fc16fe73f30bbf90d8c3dbd5d978600835b43ffe5197062a829542ede1f9f072f85d7cfec60cb53bf95465efd2e1eef0b5f9ba5afd2f78ab065a9924add2f769721b19072aed2f7a2b06ef87f7c3db24266bd4bc7b64d52d5a97ad5587b7ad52f1f0f214b82afcf04e0a3d3e4b50a5e12fe61e6be4bc375c1ada0be30fff9a45c183a0e7d04be8344c162e08ff31799645c1bfe43630fc282f7cd1e6086f2d8b83234bbce17d9298b89cc47b015b17854a83a54191a5517298bc3004f5260c1b047587d6c11f6171921768fc02aa2f0b6b0bb585f6cae324dd8ac8bc5f4cfbcd691785f187ffc802e7de7046982a542fa60dd30f6982bfc142e17ef0fcf82c4c1b8e17c70fe3835ac11d60aeb05ad87dac130e78ab065a88fa4157a0bcb0fe5820cc126660130545839cc159e2951303e95fb2802f1fff33f38285c2dfe16d321b187e14b6f567e7bdf383a5cb04d7be7860085b4c86c61f85065e9c9ec15ce08413e355f79e2d7e75e6aef3c3004192a6c533e795d79e137e65e6aaf3c32d4f45565e786eb9e79a8bcf7a2b056b5e79e63ce0c013373821042dc21ee122c95879e3ffe08170feb829fc16fe66e6a773c365c3f920dcd2ec959b9e117e170f0f5f82004c1ce1f0106408399c2ece44e706739d39c3d9a0c8d3a155d39e152e16d32bbd9b81a89cf0cb521b182a5c168a08290bec8240cae2560e7855f82f8c84ce0ac50b628395c16de176f3c13828f48cce5e6721b188fa41a3e0bcb0fe5830ac168a17d30419824cc2e660bb3073982ccc52a22e51041495bb42fb20e4d04ca9574cf1fa0caeaf33c23bcf0b6536b0b69832f43f0a427aa333c36dc3f92726704778273481557267a1b18347c2fa66e44a133d9a9c196a09d728338327c86c67867046f9219c2f6d7867b8e985f4c50e65852a433c5f4c1b9a5852a833c327cc0cf782721b1828f447d20abd05e587f2c18560833049985ccc17660e7305998a5445ca20a9f38e985f4cab4e47132c2982b343e7d55a78642836141d0a0be304149614c2fb260130717836bcce4e4d35047582e6c128e17c7069398c9acd4f080104789829c1d020851062885d5c1c020d01066b9e09c994e44eb04cb5329e3fd248a7041982f2c47c60cb70be987b34b0a548a78f9982eccdf36527ab053ddc9c1b2a171f29b58237c2da668fabb93d709cbc4e0adeb393c2eec3f76087b06b5823ac15d60a870fad989f2c64f4127063282c4c15860d6d3d3e82b8c120a0aa30502834142e320b5b06b582cec150e262926f25049e132a0e2539f55789e193e580b29b583334a2b663b92bbd820a4191a622721439a3cc2fb25832b113c3214aef668f32c365709ef04e0b1f241387d7c3d9a0c8d0414909b2f04f0de738135609e1a3e5fb2b413c5b4caef548278b699601ae04f7347046985b4c17ca266905d587eac106609330b7987e2c1c661fcb06eb9631c196a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x62b78b779a8dc3e1e0de706eb992dc12fe1ed930f3592de3ffe48b70fcf8397c2ebe4b56a45bc7ffc2d7e7f370bc192d5c19fd7f3798f396d5cee6e1f1725ab5dcdece6e0e1f25ab59cdebc6e4937065a90d8c8c6e4d370fbb835dccdce5797056c85b646ee65392a69bc7fa4168a0abf04df9819c15b216d9300987d3a926f1ed9337387f7c3eee1ecd341385ffabc6f0dcd04e6918dc1bbe1fdf0f6c9829a8c6f43630bff9074ccdcd6a37b9ab85afc3ffe5037040b87f5c1d1e0d9f05cf829fc1afe0b7f30f39535c15b20e7704149cfcc1a8a5a96a81bc7c3c18021fff31eb8290417e217f10fab830dc3e6e08b72a6b9179c86c60ab71bb985f4c9dcd63d78fff9935c19fe0aff050b85fbc2f3e1f9f2a6b825dc2f9278ab065a9924c2e8a17d936499eb5c122a0b1539499a1f43ee2177104758f61ce8157ad786008ccbc443e3b37047587dc42ee20c1b36819e02c1892093124e1964a2a9af09b12d2b5935e1802082935ab821042dc21ee10fb38225c192e7b5704d891d5c86c60e970bec8ddcc2fa65928a3abd13ac15cd7b57a0ab8229ab6af0d5f25ab5ad5e137e4b578f6c99b9ae6af08010fff832042ec20b2705538399c2ece1fe7060b8245c3e2e66e7056c85b641b4e55e7067399b8cadc541578fff9695c3ece1f5705078367c2f3e0c5f06af87b64c1cd5a5786009ea5c2e2a1f150f879515c14821ff1069b82d14156e436322f35515e18021fff23cb821042dc21ee1040483024142e) (ReplayFast.packedGroup 0 0x170f047887ffcc56e1f910b7885c9c172e0837071b85cdc96ad))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 111, 113, 136, 145, 155, 169, 193, 206, 212] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h84, h90, h111, h113, h136, h145, h155, h169, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b68 b72 b77 b84 b96 b103 b106
