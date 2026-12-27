import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9329238147) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 114910844559501) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 118208171532423) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233367) (leaf 48930482233365)))) (.fork (.fork (leaf 48929945329673) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64324987297813))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 97926681115941660810297348)) (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 57729796874309)))) (.fork (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132727140421)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 139639713815582235803861190))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 121510330785941) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 123709622395033) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 123710025212113)) (.fork (leaf 123709890961617) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (leaf 68727329300533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456441))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4227341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 131951596797976)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 131953073193006))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x55df4293029382246b6216a71212a489ea3c7f47ff9577d0a4c0a4e0891ad885a9c484a9227a9429127ed40ad158e502f284d956c913b6052402929538915fe55d32ad14f79aac8827bcab9007fa039403ad80f0807c003e881fb898ba1dba1ffe26ea5370156e9412ad0a403ff039681d7c078903e281f581fee543a1dbf559103988399c0e70073a03a101c4098ba399a1ffe55912ac9956800e620e67039c01ce81cf60e7e43a0a1d080e2054ff2a92a2c3e8a2d2df4161f23d2ab2255932acc93de5a9fe50a42a95d525aa7c95644ab2455932ac82293ea7c5486c75bd54a03c2d50b07fb553e4aa6ecb642852015a8159e07fa039403ad80f0807c003e081f440fdc0fde07dd23f1da8e0d576457f953890fd49012637c01c2922a945820800d4f92a9e155690baa06000fe5a2ffc0bc00bfe111681bd51bdca08f06ab81ab80d6806b606cb81b400d800d9e070b82579aab8554a11bf54f90234215aaa9c240490e14870c46ab81ac40d6c06ba06bb8365c0d8404b16aa61551aaa441001a9f21dea0e7b88b6846fa226cfbec2a78a9f204b24258a126809301d2a46ab81ad00d6c74621ab686ae070b84048315d538a1ffe07fe072d03af80f1207c503eb03f980ff2a0956a92a2c3ea8143ffc92e0151c91e90fff03c53429039a43ffca9f254e2429282938202486542815a1c291c2e87fe072d03af80f12078a03e281f180fac0fe607f383fdc0ff8074146ab81ab8412a8d7706cb8356caa0484500f36022e9a84c52240f330fff076fb51be5bed53e4149e05260487940ad0e8153e2a8721f4a1ffe54ee6a160243c121c26e003988399c0e70073aa85307fa07fb01ca01d6c078403e001f440fdc0e7e67bcb2eb1090d51c21ffe546807f781fe00ff287fa07fb01ca00e520eb6075b81e100f0a07c003e081f440fa407ee07ef039f96c424f7965d6340ad159e0fc76a36951c1a94854b346ab2356d0d608d57035701ac40d6806b606bb8365c1b7c06c0037c022e911be90f3047da3e0aa56a1af11af4a25506ad01ab8e96422e9a94c521d46cba355c1afc1ac811bf1fcb4d690deeaa4da7f2d17fe0bfe037aa88b41aae08bb435b1deaa2b4a355c1aac06ea06ed837e88de486bc46bd235ed1ab406ae06af81bb01ade0d9b0259212c53bd4548042b6216a13a548b8e02e30219911dc15ca8de48d7b46af8366c096484b1690e810010b50881f4e95220e8128c05c4057da888d116c1db913ce0b0698bb09db04f7813d80edcc9aa1ecd0fff28511486ca85854392a1b2276c148e502b681789b804dd4d459685203f9ea2543ffc0e620e67039c01ce81cfe074143a101c400ad00e776a258399996cd2df608a14dc61ffe50a4104aa1ff81cb40ebe03c481e280f8a07c603eb03fdca8740edf44f7950943ccd26ba4b843ffc1f5cd0a41ced5431039a01ce40e7c0740a4530fff285201e280f8c07fca4510fff07ff3429074341d050e840710a28b04ee02a002ed81ffe541e03daa27b8a83948a21ffe54190fd91012438531bd870bd50390a4a0a4e0809340ad0e148e1753752355c0d5c2011933b062c47ff948a1148e051e0290940ad158e26ea4567145e0933ad38e29d421058089c52f80d0a8618c1eb6a7f469ea216500b420b270a892355c0d6c0d77037882199116e884f021e14f8011fe08df6089835fd18ee8d5a032301bb83784d031429a4815831621b150d8c8d5a0357038581bbc0c776818a19180a684815378553b242ce02ce8a79808df42210215ca72022de0c588d7e46bfa1b010d848d5706ad01ab80d6206b60386835981b4e0dfb06f701c3010cc8c7769db22fdd14fc04a6107705a844cfa727812fce3ea0b4886f146f32355c0d5c0d7e0362035e811fe3c39116f539e422c8226ca74046d9046fb4c01a6381002080085942177040048d014e54a72e8442046fa92f440fc52111aaf4e3e08008b3a046fa110824734e3e82041af21aee22de08bc9cef4211020fc0caa8cae432c232dd0cac0caf032c819700cc40cf70350035380cc806a506978c610a6ea4760444ba22f88b7318aa169e8c17050314cd630842d3d18ae8fff03988399c0e680738039c81ce81cec0e7b039f039fc0e80074143a103a180e2006542914a276c148e051e0290827bc09ea09ee2815a9b8d1cde8ac71375215a091c48bb624ceb25b81cf4d2fd4222811641136044e2998a73bd08440655465bb1d810cac065c062d0327c182e0a06033101a801a9c0d2f2383a311d10fe8c3602c9152c85a7b4c8519be8672697c21958196c0a6e049f833ec0d280d3706a381a88902a14200b6304004d0a839b9a62885a102bc048e40b508a9e06e30375ca06695800ae105a843163044ca60008df46bf235fd1aae0d5a0378836581b4e0e1f02d22508c18ee85fa02682326d174e253e08008594095505a4a963211c00b280442297788b7866fb21ed0cac0c9f032a81a501a8e04094298465d8200216a10c588a9e06bba1af11af48d5706ad01ab81aac06f5038501ad41b0e070e06f3011e10b488b2f02ce031dd0c78081f442d21058096c05f123150191590f6060a0309016e90b90508904ada14580a305085432b522b822f22d3da5089cef4211020fc0caa8cae432c232dd0cac0caf032c8197019be0cf70350035380cc8066a0352834bc630852982952a11e4286a08970467a16918ec0850202c8c85683162237d82260d7e46ab835dc0de208b742d2210f02846470743230c77831622a780b42059c059d0237d1afc86c246ab81ac40d680d7706c781b400e1a070c045ba31dd08784510a4630400431622a78a4a008df46bf235fd0d8086c246ab835680d5c06b1035a035dc1b1e06d0037881bf80e1a06ee06ad837b80e1808b7440fa10b0a4c285a102ce031dd0c785046243d8618c39b416a10c5885a46818a164428460ada053f148bc18ee8afa42dd29fd10c9205f0026321708300c11e41674143502d22508c497a1f200316231dd0800881f420b14908495822de0878523c0737224ec342a93663745040042fd023fd0d8c8d8e43570357c1bbc06d52818a20e826849fd10859411a39928501243da327e81bc33dc0d414222a43039ea1ffe50a407f3948603f6410010b50d21d42ea893890b841cf712bd04004e7b84b187ff83afda1481cca1ffe515d685201ff81cb40ebe03c481f140fac0fe607fb948141dbec97044f3826bc98bad02b45832095822814701135e126e504ab4784a156040042d4347bca13888ba4f36035f91aae081f46cb820dc0962895e42ea81709271418b11aee8d7a46ab81ab81afc070a06f30237d167405a44593831dd144e929a0b280442045da35dd0d788d7a46bda355c1ab406ae06af835580d640dbb037a81c281b0e06e006f30366c0b48859c0316231dd0a1204784a4a84565a38450a008a984b188bca251c8a9c18b11ffe079944f3145e51aee86bc46bd2355c1ab406ae06ab01ac81afc06c403850361c0df8070e0370037986deea6ea504aa2ed8a2f4847002ca011080b48859c063ba6ab40c78050903d2a11e1134e3e470427810c8292a052848aca2858082c287528c681ed58b72518c72fd37b3878d0c5753b28991c6fc82356484a2102518dc8cdf442f814c00bea0656081b219e00a6804cc449d083ba8b288dfa8bac6f2856389ba992fe82561aac86ac46ada355c1ab406ae06e30375c0de206c503600385c8040856928b2943b446fc18b11674089b02d232e8447fc22ed1174844227d70fff03988399c0e70073a073d81d050e84071028a2b44f9a17a84d80879b40ad1bdc86f845ff02ffc0d5c06b1111681b000d6142721ccccb9344f38136098bad02b45834c298316342f509b0502b42b3015a0a2208d77435e235e91af68d5706ad01ab81abe0d5606bf01b100dea0dfa038501ad41b0e06fc0370037981bfe0d9b0258a12c944aa511842ca011080b48d11925ba8478854f085a82d42237d46f2238302d2216e99a4205d20c0304006884022e9a1388d7e440fa355c106edd5a1aac86ac46ada35790d608d5706ad01ab81abe06b1035a0365c0da006d8036e036f81b8c0dd7037881bf81c3e06c006cf0385c1b5e06f82870a1650088405a4422e216700c588a9e063bb40cd0af00a6643090570831622a7811be842c286d2289c11fd40e20c58852868651435018ee8b3a4915062c4637874b90a148c2704430126808b889c7444d09b682d4218b10a100c7742cf143001936860142f801301b61416a117dc2451a06b509a451f01488135c503642ca01108a15a8d5706ab142b90d788d5a035a8361e852d23fc20041ad01b0d242e1aac8d5b46ab81ab81aee06c032c90442921704d9056b502b9af90b9f2815c11a00a120528508985148e6b0400973e07298316239e9a090859402211422811768d7746bd2355c0d5c070a0370037980a50cb750b490a3ba0df16f9169f095b4256228de348c315d0d280d47240cac61018dcc815452f812480c32466a44ada12b192da86a1451b01460156e0caf24a2219f0139c137a080085a8431622a7811768d77435e235e91aae0d5a0357035580d6406ce037a81c280d6a0d87036401b440e1c0de6023c2169119340c774a4a8207d10b485f1227d019150c2405ba449b829f8130e84b544cd083ba81b34108d3bc17c40c8a84c6430909378316235dd1af48d570357035f80e140de6046fa2cea5d144cec2d24305ca774926e37cc17f80bf504520b42057815bf05a4456d057c87ff81ff10ff08ad60e810fff2812a1ff10ff08740432a37a7a8012293c8902501507fb03adc0f0a07c103e903f781cfccf795c3927f2d120c048497f90fff04878243891c88731073381ce00e740e76073d81d050e840e86038812e4d6f4a0e7745830279e5ced38089e384f79679a13dad9eec065427f693fd91dec07ba24ca0790a7f913fc10ea44fea1ced0e8f27f50734a4ca126050e933faa1e0e07d024ca07968200216a19efecf91440f012200918091a038b01d180ef4077c078303c3c0f180ee666ad93cfd162c4fd464cda147a4ce53dd513b6051e0290827b81dde931b4aa1a1bc50de48de646f3a355c1ab406ae06af836980e1406ec037e01c381af406e6035c01c00086c885704770239c0ee888b744d381404123c044527d521754180ec35f42a629d340af215c20c58a74913c22255d1276093f025001dd9099c85fa063ba18f08ec004094208810409f26860a0322a1e0117f6057042bc854c8f62249104dfc10010b50cf834296029680a5c0b6702da93e18161e49419b9d0b0f24cdb35ca4b55356c93284cfe458b4f3fa7bc123d189ea079226ad8c4d679fd2d067b443b9989ea1d929edc10020800845027b433cd09ed6865427b52205c081849940e330fff9ec94f0944dbcf6783c2cd9487ff93cd09ec6078a9b11040042d433d0d0a52052c052d01c800ea00ef703dc01f500fb20792488003e599e8c850527800237d1afc86c246ab81ac40d6c06d006df01bc40e184f27086d0f3e44d382799c745356c9e7a4f3f458b2852877d9265079353cd91aae0d7e046fb2545162c0efb99f106d0036c4f3182d4216e00b7326569ab64f2e24ca31888200216a1122e091a048d83bed162d347a080085a8678e9356c24d805a6667bb34a4122e091a130f0b0f92d50fff277f214a40e40072203a801d481dee07b803dd03e7c0fa007d247d721f640fb40e76432a1346a77fd3c0011be8d7e46ab81ae81aee06f105878e35cd2842c3e4a8d380c3b5410011ffe4ed5440b8211c08dc08de0388a38981c5c071e03908393c0e528e57072da1cc06d888654035b235bd0d7086b946ab81ab81abe06b1037a81c281b340de70380843cc180ec24a42c30391d6e1089db04f792cd838a43ffc9c324e28673381cc40e640e67039a01ce00e72073a073d81cf81cfe074143a103a180e2037a5073bb39a89cd6ce772759a175421e686f546f73262c1aae06ae06bb81b00161ef1fa9d4c1df00603b3aa11aae0d9703788dc211bdc86ae070bce6c83851262e736416a10b644e7c46ab81bd41bf4070a274e9262e748c10011bfe8701435701ac41af40d9a035c812c5103e8837092a88ba831622a78180e8c0659b8909296e108bdf0b5d82fe90b1406cc46cd2325c0c980d5a0357016950de006e024d78b2e82d42365c0dfc04b242e20c0786ab2356d0d608d57035701ac40de206fe070b81be021e60b0f84954e4f1ccd09db04f792cd8733416a10c588fff271c218200c12063a063b039780ec20ec6078b83e3c0fb007f507fd02d981ffcce4e6729016183f0415009c9e0b0f0ee3045099eb4da503b8b39290a8133d60fc08bc7083505134169cce431eac88df854f023b80b28043646b7235bd1ab406ae06e381b9814ce2a6a936cb7a526ad83edc1c8c0efa07bb03a981f7e07ca075381f701eee0efb09371380c76b41fe81fec0728075b03adc0f08078503e001f040fa207ee07ef039f924dc4e030edd101265a301c291aae06b6092123ffc0ca807fe072d03af81d7e078903c501f140f8c07d607f303f9c0e82926e076fa279e614410011ffe0aff26cbb368d9bec881e071781e291e340734432a4da487ff937841ffc0e5b075f81f181f5c0fe703a0b26d924dc1012476fa1c291c2e8b0606ab81ab80dca0d5b06f74bcb8200216a10ca84dc94296029680e44075203dd01f400fb40e7666e99305c7cb53744160c1daa13de495124cd8237d1afc8d5703788e35c7cdd36e108dc08de0388a1cc06d8886b6435c21ae51aae0d5f035881bd40e140de70380843ce125536b40e640739039f03a186f4a0e7745830399913de498b78cd05a84316336910c100609031d031d81d8d03ca13df22d69ab7357e1fec0729075b81e140f8207d207ef039f924dc076e48d082c1a5d6535b89b264b4124578f2ea6c4219509b16872203a901ee80fa04d851ced4994039aa1c666b8c3ffc1ffc0fae92e9040042d4335c50a580a5a029701f6816ce05b503c9313d40ed4c94124b521bc51aae0d7e046fb266d09f325a693280f3626adcd6487ff838bc1d1e0ef6078381e150f148f1a039a2195245dd26500f2c0790079321d2589acde9497624bb30753c8bb82a01355513ec074e07bf0e48a45dd35410ea207b907cf12ed47cd534d510dc0746074d81d609a6cc9b726a3a2c1c3ab4415c21e637b2269ca14780eaccd3a1bc3a9a48507e86f146ab84a8934a411a1c3ecbb5468ce392d2f8149940e91040042d43345909100917024601c581d1e0ef6078303c1c1e1f34960c5885f10261041f463bd34641dccc4f5268d0764831622a78190c2f9a0a0a09874270a221a1a9c2c3e45dd345d13de829e99ea1d929a0c8712071d839389a0e91d5427b0821c6f6410600603a30190bd80be713493722a4ca0718a67a126501e5e077203ca81e580f20074999f716230b15213c478f533d999f089db4f150b0f24a8960ba47a2279e59b42d3d09524cd2424481228122c0e8e03bc81e08410e37b20773a10d50d6c86b948e8a355c0d6204f6037a81c280e020eee4603a30190a0205ec05f385aec0eea84d2050b812e92196132a998a8aff2666a5764160c1d12160c4cc744f784a3868ce209b23b70768076dc8bba65f932d51d3c0f7f0947132503b442c5c0eb407f1104dad19d0c4009db04f7813d896363b6e08bc8c57664b22c681636075907ef81fd06306926e04f3926dc0fc4856410438dec893a2302f66502105817cede265770302f4537015711a2c8d17432b032bc1a0c069596f14c6e1043cc9384f3cb629bd90475509ec36ab0200218b1086a86b646b7235bd0d72c8e946ab835680d5c06b10583835580dd40ddb037a837e80e1406c806cd01c040ad80c064b5d8888c103e96c1441b8ae7810740bfa464b8afe8200210e408740ebb262f81d1113de1060045b235dd1af68d5706af81bd41b37260a08a009e7969905a847ff9314516dc072c03fe21fe10e808654056b0de9496f81f7a08008fff2622930a1081c0eb7475fa1cc90ca80ad61bd292e9c753c10011ffe081702060213808dc08de0388a1ca51cb6c481173e01950086886b6435c21ae51aae0d5f035881bd40e140de70380843cc8494858625bb8e4782b40e778200216a11ffe4c164296029680f7407d003e923eb91cec8ad604878195098304b9d1f2d058605e3c3c487ff930310f0a878a439a22b58121e06541bd292d8877dc3ffc97b6854025d383fbc0ff287c107ef039f997d84bfa259f2e1c9120c04840879a237d38dc37ba159e0fc75357ae0305f5096bd034a21a5962b88656032c822380cca066a3a79052505278404996c4870a4567818001aae0fc746cb926a84d5eb80c025923d995f5096bd97414bc44527840490e148e1746ab81ab80d6c06e506ad837b897968654073f23ee90ad410d61ffe07f943a0a3ef9412a058624d5b77587ff92eb197624bbd03a0a243c412b26da97664bb9073ba15a1bd2c243c412a37a507db210d5160f23a60e7ccbad0fb90fff03e321ce51eeea0956f4b0fff03fca39f91f74856a70050fff25ce83fdc0e82890f970105a44513933b98ae212600890c1d60ca84b77039901cd00e720e76039f039fc1d0c4b92227a8735826c12e0179048d7e436021b091aae06ae035881bf81bdc070c08798e034970226ea0932073c82b24b73a5b122b1c96e89baa89ea9b8e1ffe07fc43fc32ddc3a04bea1061c243c15ad2d8a0a1255ca701a2bb825b4abea10d28869658ae219580cb2066503354b679a2e21005af0cc76422f413d8935439be1fde8ad61cff0b4f47ff92d310b5c05e6072b83aec1e1e0f8703ea01fc41fee8ffa07f7a39fd09b2065425a6b2d3909ed272269243f5a89ea3cbe967c8a4e080921c291aae06b696870fff07ff219507fb52d010ca8490a89ea3cba1ffe04350e830fff259b03ff80ff807f943a0b25c1135f26da964a44f503cb01e400e92071903cc01e4822460f2e479b03b980f340b061c068c8144d5eda5a09b00620058312a6909ec4b1b43e921f641ebec9aa6bdf0b4f462bb2a8896068604030281818181c076203c601fd81ff607fa43a121ed961b230e424db83f390ac84b04441f0c60576dcc485b52c100195ce8816040b823780e228729439601cc0081436c4471d21ad90d72c9aa1c060355c0d6216bd037201ba81bb606f506fd01c280e0236c91a5e4acea570a3c1c1fbc87f207f71272039f52afd1ddec9aa1c0605af46d924ace57d421a510d2cb22618ae219580cb204094447019940cd4278b20f13a231b218c4450812b4d20334233597fbe843e032b019706e32ac6c435001a9a037d2ae11fec8e8647eda3db993544a9b1f9f4ab00399039f90e800e6f64d50e0302d7adc0e955807f8075b8821dc1e52a950ebc0eae43a622c1c935435740eab49c847eba2c1dea641f050f90073947af326a80f7c8f7a4583b5df831632a3d09fc09fe071f03a781dec07ba03e201f24250e1ce6950a0732039a039d80e7c0e7e43a003a180e22498b7901040042d422a78946e852c052d014b80e44075203e801f490faa07d903ed02d9c0b6a0f9b6523a17545f508694434b234bd0cac0659032e019940cd40cb7188605af408b0843c1c3f0d7bd516e0f5f42ac0e4356afa48e921ac12728745806f1437921bd115be8c0745f32355c1ab406b102ca014141afc0dfa038501ad40dc408df64be85289af7aa2dc721ab57d247481bc51aae0d7e06ed927b92d7a8436497e242f8185c14c415ef040042d4328390bc04a1625122245c09180e8f078381e150f100f1a03c022c1c721a8de64357036684af528891fdc86e2943a8eb743af03b18846043ce0b50862c650ba303c0c10060993af30b1410f0400440b823780e52872c0398043cd84381c9a0800c9ff440b81cb00e6036c4435b235bd0d728d57035701ac40dea0d9a0380b740a4fc21d681e0e0fde43f903fb868ce826e0800c9de24f6a10340ebc07621c068daac6b1407555b21b45ca4f121e150f102e7946cba36690f008d57035701c281bccd3060b50862c4be0217a88d7416a10c588c0f0304018241d8c0b6607fb23f6d20d40b071eac8f59141345af50caa8cb7432b019700d400d2f612306fe64738700a4dc126ec086a86b6435c2355c1abe070a06f38d3041fac07e164d507b083f883f1993541eca922420876d570fff072d83afc0f8c0fe703a0a7dc645dc23bc29443ffc09ec49aa0f6b05e241410b061357abea10d2886964697a19580cb2065c0332819a8196e16bd622346072a2d0b3a616505a84316326490c1006091eac8e86879b313d4927b23d21ffe3d7d039a039d80e82c9814fe1a1bc51bcc8de746ab81ab81abe06f506cd01c0021e6dd020e6ac4f592e3058005db2441831622a7838da0512063ba10d117f4085b42f8860287ff81e6592e0492a91e90fff227a879982c02441862ba351c0d52a47a721a3e6e0de286f246f32379d1aae0d5a03570357c1bb6070a037601b981bec070024ac82a587cb415000bca0c064603a18b11f36c3cc21e48c77a4a5235dd1af48d57035701c281bccae6e233288bb46f3a239c1abe06b8086d045e433403369035c3e6d0b28357d02210adf831623ffc9254863a063b01cc01d8c0ffe474321950161e0fdb4a90051340b4c89e61bec041a8288846521ffe49224237023780e228e5b5b6221951a6443ffc923a9012432a0465c3a0c3ffc92264911474f01f190e728b0f0b11858a909e03d7a0e7c944d41370fff247f01cc80e828e7a42c5490a854f2ba19e3321bc51bcc8d570357035f81af409e61e1da14842ae2df622a4611721ffe0b0f247d2e5cc75fd23d8248289db0a9137d88b1182798b17c3ffc1dbe8edb03b401dc40e280744073322b584d2a30ba0ed906b6435c2355c1abe0de771f1090e04878e6687ff923681dbe8771076b239990ca805687f7f0fff246101d051d0c0e77432a015a0162c3ff8437aa37b91aae06ae04f3035dc0de206c005a7216999188b7d84234153f88cc8511045d43ffc412a48ba07ff03ef9162c11a10a26c021832a049b0916a89db0a9c37d88a2682d392328906a09e98583446fc3ffc1fde07f943fd03fd80e500729075b03adc0f0807c003e081f440fa407ee07ef039f90edc84862447214942024870a43862355c0d6206b606bb81b08315c08bb445d277a89f5d13e5158e056a056783ee91f8ec6a005db062b88df889db028f0148413dc04f907b3318210fd4858090e70cdf432b019540d280d47240cac61014bf197608bc8b4f63b90237d08f2089b242a273bd107e0655465721961196e86560657819640cb806a006a7019900cd406a506978225c119eb18423b0214080b240c1722f20c7f8316321090c8c0c6f02d0092f4908e9cc95c4722f6c19be85ee032b481987a326fb10bd805f00e361c90862ba18b18fb68d5643562356d0d608d5706ad01ab80d6206b4035b035dc0da006f903868369c1c2e06f8045ba31dd0878063c23f4a29b8127e4815240ca195819be1a150c31825690f588f46451b814583292481064011652862ba1a501a8e481118dd0b4f42d48297c2c822a3a8ef82d3e19ae0cdf0350012b112b48c474247028d80a30060a026321915109e05912a0f045e45a7a16a11a8e86a54353219580cb2065c066b8337c0d2c0cd6025622569119e88664249028d80a30084f02d8a23990b90059171f505a84e8cb1c8c37e4040949b3224e8127607ac426822f9c0bf005ba45bb19d5862bb1e950cac0cdf067b834180d3006a00d0a91ee4393a0409465721961196ec7234657819640cb80c5a064f8305c0cc20664033f0349c0d4a0d2f02cd0311d086008970a0c230d8a74410010a600491040fa2a3912b684ac429a028dc0a30093a2348a20ed182e06b246ab81ad00d6c0d7723a988b782002117918ae862c432a8331c0cd00cfb034a0351c119eb18423c3231680c780592063ba1c291aae0d77045ba10f0103e84160204a14c0085013664de12128017b4594608008c574637214348ef208b746bd21ab81ade16c58ef712af29ff0409443f473a8200210f0103e84160204a225c08511ca20800862c46bf21b010d848d57035701ac40d6806b606bb8356c1bdc070c2387031dd0c7847532a490c57432aa32b90cb08cb7432b032bc0cb2065c0350019f80d4a0d2f8e230400422f210f0103e84160e8ca12d88e749cef631531c1d0caa8cae465ba22f80a1a0c9e032b032bc0cb806a00332019f81a5e08972ce1045e462bb1c8c081285302392a1958198e0cfb034a0351c8d1e8c6e58c2022f80850050d044b865a92ce0910619770cba0cd8397a822f2315d0caa8cae432c232dd8c9286560657819640cb808be0350019900cfc06a506978225c18dcb18402869670832305254116e843c0e8cb1c1c35b46fb218ae9cef432aa19610cac0659067b81a800d4a0c6e58c24610a370228ec8de208df46bf21b011aae06ae06bb8356c292a22ea8dc6089b0316222e91aee86bc46bd2355c1ab406ae038501ad41ade21d118ef1ad946ab81b10d6a427988d4c0528450b11b591aae0d7734ef06c043570356ca4ac18b11aac0d7e036701c2811be84790513823ec0a240c77445d21eb1096a06bc46bd2269812760d5a035701ad40da20d6f04332213c08009d19440fa17c4082c098742470255d19be867053a4a1958195e0580032a8331c0cd0067a067d832ec112e1cef0c76b21b86df21b811aae06ae06bf035e8cb2411c013cc18ae05db116c50a3c052104f703d990fd4844222ea83d1910ae46048c110c4744e784de85a7a315d0cd00cda034a0351c0d52101558c2014308cba466b4248812b112b6c66a4250028d80a3006a142d8a5904195e060c0547219f00d3204de45bf22738139e0bda0637216600c908ab711f51cb608130b4f42562256d0940051802d8a183028228c47469b2273c196c0cfa09bd0b4f462ba19c10ce48ce64657832d80cb80699035101a18151c8a6e029b010250b628491030602df92a3c311e169e8655465721961196e86560657819640cb80cdf068301a600d40067e033501a941a5e101558c2014308c5a8a5f1e8d016c509588c360623a26e827542d3d151c941131670b4f462ba73bd08440544032aa19610cac0659065f8198819ee0690035001a9410ac087f18c21184018dca06a45930e5e50c320b770249144c860b82818188e89be44dfa30d8139e04aa291d1cf14e77a19554af48a16169e8c5762f1273bd08440544032aa32b90cb08cb7432b032bc0cb2065c0350019f80cd406a50697840556308050c22eb1175c116e84784222816442ce016854637231ec17b4196b188f18b206ab01c288bba85f03969062c62eb811e10b2c0c7743231bec8c6b0d878d270d7a822f2269c0a02091e22dc8618d4f54a7651bf20f07419be86704338a19c9142e101558c201958195e0659065b0217c19f60676067f81a888a6c847a83511cef4211019550cac0662066f833dc10ff14428b329f034283011041aee86bc46bd26a601aae0d5a035701b380dac070a036401b640df8070e06b781b800a5087ea62b3a7925bd9c16a11eccc5844507823bc08e808bb46bba1af11aae0d5a036701c280dd806fc22ae314c10fd4a15d53a682e1c2b9515f88ab8870a43f52355c08846a6a39de8422032aa19580cc40cdf067b81fa910fe04422288022ed1e8c8d7746bd2215c355a8d57035701b38394e6bae0d6c0d773dd5062c627d031dd144c0511025a826d87b0c09c64270a309c49b411791ecc9cd24b3581fa9088408bb46bd21ab80dc00528450b06bb81e8c89a702808618d4f548cdf4338219c50ce4a7651bf201958195e0659065b0405563080cfb034a019d819fe06a2042f828e908f40c574d9f259c008520c6e42f716d38e77a1088107e06554657219690cac0caf065b0198819be0cf7033f033d80fd4887f0221022ed353006bc46bd235680d5c070e03701142c1eccc51007a32215c141e1aeb355b09a7048f0dec512ae860c27bb062c44db8141809b40528627d031dd144c07ac425a826987b0c41be449d830d81e8cb7af12af0c26887309e60c57059f06fb0582e0b50862c47ff8114009e4447f4527828fc148c05262240912d01fde07f803fca1fe81fec0728075b03adc0f08078503e001f040fa207d203f703f781cfc890602420237d1afc8d7f436021b050d848d5706ad01ab81abe06b1036801bf81c3e0dee06cf81c30887c387242ea840e41f7488460583104041f8ec4b5625b831dd0be2366e0c0505f9059f168293f00f4687ff8243c120e0485039881cc81cce0734039c01ce40e740e76073d81cf81cfe074003a0a1d081d0c0710046fa35f91afe86c043612355c1ab406ae035881bc40dfc0e1f06f701c30891c85681375310e873bc18b17ff00e774423104041cf4873c458382cdc168e8b27063ba17e4b4141c45121e1ca608008fff222fa205c081808470237023780e228e26071701c780e420e4f0394a395c0e580e5b472f81cc05cf835f21b62219507a2286b642ea8355c0dea3ff80723a211a21843ffc88a287104389038ec1c9c0728472b039691cbc04d9056b0f2d461741c961ffe442307f781fe00ff287fa07fb03ad80f08078503e001f040fa207d203f703f781cfcb621221c215a8159e0fba47e3a211a080c1658322d10d9108d10d688620fba48cb84048255ce1ca176c0b0605a7b04046d9236431170a14c069d08656032a819a00d020d4769df062c47ff90fa1162e058e058f02c7c0b20075803c103c1c1efc0f9e03e801fc40fe40fe743fb03fb80e7c8654056b01364413686f143792355c1ab406e806ed81bd40dd843ff442301f710b0d0fa66bc843e903ee216a1160c3c6305db10404842c0fc643f4a1ec94b180f5753ad81161115e843c0222815c10af88c2739711039774f040042d423ffc877485290296029680ea00752077b81ee00f740f9f03ea01f541f5c87d903ed039d90ca80ad6026c90f0c879cc3cd02c30f96945f8f9ba080b5ef831622c9c0c802b7a0c58859c03248af785070309a0ced0efc2a5421181f2c8586054b21b950dcc8d57035703799c7c43ffc86fa89f6074d83a780ef20ef603dc83dfc1f0e07c403e321f200f92046a046b81ce56c2c0654056b10e91160e1efa8726c3a0442310e447bbd0e750baa12ae8733439a45db0df547bbcdf541eee8b06208083de917ec251d0f510ae621c824ab9beac3ddd108c438742ea82c1882023c631ad88ffdda6ac30190dfc870046ab8357c1afc0de702d322cdc82029e26080085a847ff909210910091702460246812360746074781de80ef80f06078781e200f14878c078d016d00b6c07345b098195015ac435b442303bed0b0c30ba0f01129a08300301971ce301e86b28b070f01434f0f010df7437e2355c1ab406f271f106d003788261910aee31a0c588a9e1c86ad5f40de286f246f32379d0de88d5706ad01ab81abe06b106d3037380dd00dfa038501ad40da206d906e381bf00e1c0db7035c01c000dc4054e215621754860c84b6218801dd9134c43140301217c418eec31504c32215c38da05284da7a30b8189e0c3e027d26855136e0cdf432b019e819f604da837d04c208690be7050b824ec71cc68560c58c30a45fd817e8130e850818ef062c4301213390be2641a0ee889a7217409e1d0c04a5fd031e02c9c0bd8274d217703bf985e807764a7c813391dde851e09c50c574e64b0b3d19be85f5032b338a859b8a245157e8a770ac60e36021b418b117ce0bfb21632991c4ec6310c2168217e451228c7742ca014240c8a8c260777a618d19be8671432b019641a8e0cff18c241a8877f27325142e093b066fa19580cf004cc442f8c5f421a4315d0c58877642fd031dd0c781cc9466fa19c50ce48656032c832d80cd00d47067f81a8862180c6e42868186463080c47451d218280a0106760c588c074603217b017ce427d614781dd90bf40c774643819000be2077444d390a441dde8501048f053e56d8e8694434b219580cb20675033a14ef8271214784cdc18b1153c098e04d310a1042ba274d05f321dd118de3c7184c942741b638685519be86560673819e2128c18b178c6426e42f8831dd0bf4077653a52db1d0d2a86964657819640cf2067484a3062c454f085744e9a0be643ba231bc134e426044c70eff817f48eef5bd4a89193c22db1d175c0694434b2c5710cac06590224022380cea06741bd78c5c812ce25da0c5884b602f88259818ee85fa20f807768603ae56c603410011ffe420a4437010e41d1c074e03a881d641d76075e075fa1d881d8c0732432a02b5809b23d115454908bd108c0ea75ffc30870757416a11d5cb57d210e040e41d4ec10103aaa2cdc0b4c86f146f3a355c1abe070a1fb821c000b6405c1513706f546f72355c0d5c06f1070bb4c19e318e88c7fbe08af587528b850cac0418066f8256909588a377f670fff209381cc41cce0738039d039ec1cfe074003a0a1d081d0c065420fa221181cee856802c3100807a7e10391dcf0e7aa0d221754834c41ed834b09a6050b824ec265415a07992bd3f0268828f80a440a47026a826b81cdc87365b63a17640d288695434b234b90cac0caf032c832d80cca0cdf067f034f80d40067e033501a9419ec310c18c2039e9721a86f143792355c1ab406d6036d01c280db241a80737a136883788622050b824ec275416a10c5888af422c21114087841ae0312230b870888c260613831dd2561053a0c14060e5bee217b80a08048e77e10c574280c15382c30cbec73bd05ac7308222620ce215a04dd4c1011cef0b270c8b3d3f20c7039dd82020b0620a5a134409aa09ae073721cd94c8e27a64200b62a82a00ffe109a204d504d7039b90e6ca75b132389d8c62180a17049d868554e948cdf4338219c574fe8656065781964123e0429033d033ec1a8e0676067f81368630804e95d1522238140e416a82a20e7742b40315d0b0c3d3f1ffc2134409aa09ae073721cd90a02186353238337d0ce2a763032b0196462180d47067f8c61077fc98a81475054020a4904060a5c18b10e140e1e3d0326ea05833d85826881354135c0e6e439b2140430c6891e13238337d0ce2a763032b0196462180cda0693033fc18ae8a17049d894751474bd2842c0810f808a4411a4204adca1085c1cb606470166447d43ffc81fea095537009ba915ac084603ff03af80f1207c503eb03fde080c11486e72893f022f221ec8218233e096a13120e14870c46ab81ac40de206c2141285a48334219a50cac0caf066f819f812b484ac428b01370274c3568fe442ed8160cd4a64a9c05a8431623ffc7f1a409e204ca2bfc81dc8608030483ff909b20fdb48350f5642a40237e1ffe403c47ff903a10ff884d97a9940e62018c02b87ff81754814284d102910291c09ac04d4026c81e951eb687fe075f01f140fac0fe607fb8f4fc804007ec5c86a1bc50de48de646f3a355c1ab406ae06af81ac80dac06b5036401b640dcc06b80200216a11ffe0a9e0433a216d103e847004738105814f40a964299016e9126c05c805cf8debc1076889f04db024ec09c2095743daa19c9291c0cb6189489d8c08128cce021f389287ff8415c7ff0fe721ffe0f0e03c4a3c5c807e3bea0b50862c47ff900c180d886040607818200c12076107c781f600fea0ffa07ff21f81625284d9032aa1961196e8656032c819700d4006a506978db1c522eb18407eda31390b0c3d59203783db920aa8d5706bf0237d0b280887802f0b4f462ba6385d0b43ffc80ce8ea6475d100fc75f43ffc80644043201a03ffc80be403120158fbe87ff8175480aec04e482ba13640fac0fe680ab0fb703e50c4a50caa8cb7432b019700d400d2f807d0fff081c81f581fcc3129432aa32dd0cac065c0350034be01cc3ffc1f0c07c547bb21365fdfc3ffc80720fbe43ef01365c47c3ffc806a07fe07fba29c826cbff983fe21365bd441619c3dc136600a43ffc801e85d520152136601343ffe01143ffc80263181200f03ff80ff80fbe42c30fe443f6441a9895c35597a7a356e80288f8f03ec01fd41ff4045e590d36c785a7215c121581bca6f50f4461ffe0eba075f21d85e88cfef909b24009475323ae80ec2fefe800a8fa703ec0fefc3e5500050c080ffb1fdf8fbf9fee8ffe81eec0fb707dd88b857542ffde7fd2ff126f50fefe2072f44608bca7491fd7299d8115e845853c58223809d008270467a256d0cd08a374cb905a84316218200c12144d0835016187ab20b4e54128fdb821f0e88c22c410587fa03fd75feaa3e3c1ff4ff361eec0fbb7f9b3fd347c33fbf82002ff350bccff020fe007f51fdf8fb7849f8ff0919be8672432b032d80cd00cce1886358b9fdfa1619ea642569146cd6c6296ef446255cf4461ffe07fe07ff03af80f8a07d607f303fdc0ff80fbe5d50bfa19d118c3a908b0865604dd927c85a7a9d244cec095a425621161146e08270204a19552810865605bd927c9ad889d247f34058607ff85134721a1fb21ffe04d1026b0135012b6895a43d2a3d6d127cdebe721a86f146ab83559dcf43ffc0a8008461fb72134409ac04d4026c81ff81ffc0ebe03c481f140fac0fe607fb81ff00f4a8f5b458302ed84eb627df132389d8c621836f41ae6a5a413d3416a12a1072fe169e8fff1f96210200912048a03a281de00f020786078701e251e2c0f17020282d6c7a2285d502562337d0ce48ce6432b032d80cb8066803408351c199c06a203430c430160c04584457a10f0088a044a18c20a45d6db28c4e4617018287e608534053b215900a928a5e077fa2c1c6afa390d42b921bc50b280b2706ab81ba81bb610663d693cf942b201df97d743bfe169ebd365f80a14a814ac0e9f07b781f381f4c0fa707d781f60100e0b571e7b21754160c0a8f46832341d0d0a8686432b032bc196c065c03340351c0cdc0cce035103398621804584457adb59096c3184148ba31397e0404e8095909bb125f0b4f462bafbc50c0806050303030380c640c66063381d801ff63d1142ea82c187cb4da96169e8c575f40a1798179c05e8031a018d40eb80ffa02d5016b00c5c3d1142ea82b987cb40b061f67afb447d7896d11aca21f916dc88cce459b84180196c329b0339062807ad434194a321a167d6e3ebc46832341d0d0a86560657832d80caa0668034481a44199c04095886014c04f1604584593352682a421591f4b42c1c20c033c1721b3e891f4b215600ac830754f5d012d81fac8b071c86a1bc50de48d5706ad035f81b0e3e980204a19550cb08656032c8336c19be0d3e03350c43008b0bd18049781839a92c14c04f16fa3e0fc8b6e4459b84180678205a645838fd6914da341d195e0689034882c98553c1995199c8656065b019540d0206850e049e02822f2f96510de04380463811901d7407610403010107a2285d51f33a1604115c86654667a19580cb80d4706a3043506b84b18405378dcfc62742d3d160c321c4457215600cca8ccf5ae1219580cb8068106a38351948cc2c39ea0c2ed808bc8c575ed7a233809f809fa07c303e3c08c00462062f818c4160c3ddc5f068f8cd0a60f91a134ea2167c828656067d81128186e275a0cca0cdf068301a80151ebe3704ada209c58d88ae7115d0a36051b822bd15ce189a08128655465721961196e86560657819640cb80cbf0332834180d10069003500349c0cd40d0f06978f4b815360b361f0ca297c230c8a6f20950b4f4547aa2f814de085608282f84116ee0b26155d0625462722b9da2fc1004089205381ef62297c7bea3dfa432b019880cca0cdf0350045d5115c851c051b01101189c89bb12b70d1a068f0349815ae0b360aeb0564110805b4520948d06430d019581a340d1e39c30b4f492ea49ec24ea0d064342a1958196c0cce08baa1470146c0c4e44ad2256d16f6e8a6724404005aef81ef10ac82bb8114b29cc41a0c8685434321958196c065c068b034980d280cce06730166846ac0f4f5edc210045fdabdb94378a355c1aac06c4040fad0ed1674089e028908ff9c868f7b8204a29b846420b4f4d8f22af9094205c916c4895a822f2315d7b30858c058d02c6c0fe007f502308231818bc06301e88a2c18657484b61ecd81f896c580ae67b3505644d9907e2459bb2d39ec022bfc6bc405a8431629ea07b0a85ea05eb842750dfc8dfe46ab835681afc06d1046fad78d141e77ee7acab6964298015907aec15267aa6bd731ebe22ce887f4d77c7aea8fcf42b202c18453698bd456b0b061357b668884ea1bf90e00870146ab8357c0d620d7e06f381ae4169c85a6421a223b8a624f539b4b42a780de286f246ab835681afc0dc703760237d0b280a6615bd0b3a02d321bc51aae0ddb09e98afa85830f5387a9836965aef8fcf82b20d0a0e37c42751fae86fe43802355c1abe0d7e06f382d390b4c859429893d11486e21bd51bdc8d57035701bc40d800e1702d32ae6ca6243ffc0ffc0ebe03e281f581fcc0ff70fb8bd2d82b218bd858302ed81ffe35df135787e6822f212b119be8672432b032d80caa066806670c43071248456445f011209e94297c0a604f7608783739423c8237d0b280a0f042b84789e7b0f3250e2a0e2e07470399d121e3135077d227987a088aff05833cfc9e7ea49b41d8e88461b6cae42c724e3bfe79f6394e1d8f045004233cf782562499c2a44f2ddb6cc2d3d0a540a56052b838fc0e420e9f03a883dbc0f9c073a44878c4d40f9489e605db0f38c79948b0679c10aff1e7002c3c3b4c1179108c36ab0547a3e5d1a0c8d074342a15900cac0caf065b019a01a2c068906670c43053e004584467a11c408e415522c541da608bcbcb342030211c08ca0710438901ca80e5c090f189a83919796a09e61e5b22c18176c3cb45c85b9218b150e27858387259b15871a85a7a315d791e86050303030380c640c6606338397c0ec0076203a12243c626a0fbf5e4d22bfc630209e61e4e82c3c3b841140108c0b0e6d4b3c904228013c8108c0b0618c08daac6d4ab9001c868fda9ca707709dc881cc40e640738073d839fc0e2209e61e3e01cd97000390b1e402241c090a237e444cf19a161e399a4f50119911bf04b604d38f17109003c65457f858c078e20e66473d22a79e244c43108aa08a60453819a171c406561b638337c12b6891f5721390d1cf53c5b1e2a3c5a9886219a90cb20658034b0c4a46d8eea8678a439ea0b0c0e775e2b8cbedddf439dd6d8090a639df37365bb83b9d854f0ef9115fe3c0e0b180f0e177500e77442303999721a86f143792355c1ab40d7e035a8361c787685211bec216500884ae861176a2e8022108df9dd4039dd160c0e665e18022ed1174844228610c5742908df6113dc32fb02ca039bd39928b4e4ab5a337d6da60646032b01cf11a8e27aa4637217b9dff41a510d2c8d2f432b019640cb80cdf033a819d0196e0956449d824fc12ce31610813090e0483812141ccc88df46bf21b011aae06ae037281bf81bdc0b060603a30192d7039de123c05011df80db1c12b6b88e466fa19c50a1c0656032c8351c19fe318414750694434b219580cb20cdf033a833f80d4a0956425d2c610131e28ea779eb2fb1b63a39dd0d288d2f42c4819580cb80665065b8ef5d7734eea27750852404870ef381ccc8e6f4457ae7fc22c4eec13c242918121c090702428399911be845846bf210f01aae0d8f036c037dc0dfc0c0753a6b7aa873baa6795018890702428237d1afc86c043612355c0d5c06b1037f037b9becceead0b12058a073ba21187334ee687750299e1cef3770773d06f146f32379d1aae06ae06af81bd40dcc07006e55390d46f321ab80dccddd6121c090702428399911be884606bf21b016e5e39de0800890f1cb90e56110dc0439021d021d810ee074e03ac83aec08d2397542790a2a47676b129420f019550cb08cb7432b019640cb80cd7066f819d419fc0d3e0350019a80ce806a506978c430630836c7114e2117974280454075721d296afa09a71da58255d76aa0a3a5dad8233d55f0898f12cf0c57450f8143818dc896702f704ba862ba18b10a02050403a6231b974580646063bae0043854315d123c37af42480ed090a08060e0637230bc623c11791474ba525d9e81430467c10a80b24239a18aeb9fb03a62ebc56d8e8694434aa1a591a5c8d2f432b032bc0cb20cb6032e032e80cc40665066b819d419fc0d4e033f019a80ce806a5067b032dc62183184026d0ebd174280c46031103ab90e94b57d04d38e8b0760604095d272281c08540a3a5d85031b90b24c54a0c588646050f031dd12ce070a5cff0977822f2247c08523afb1c71221e8119e850c13ad0452020aa297815beb89242c88281c4734117962b8b1ff620d0b4f5d488daac0eaabaa11d550eaf91d5cbab71d6ca19950ccc8ccf432b032bc0cb8069406a3819b81a8c3184148ba313916f6d48a115e84585d66a19580caa04095a14010601d4e895a5d088269c3a5411790cc40440445f09a181d4ebac10204a1060742235974e7b074a99fe273d874221d2a1d5cbab704ada269c0e94a6af1d088ea7866fa19c90cac0cb6032a833380812b4280b4803a9d7422074a44d3b87a935783a9d7546274904ada269c74241d2a104e267608b10b4f428e028d86218b7194334219a90cac0659066f81a800d2c095b44ad2189916f69fe6160c3a14075721d296afa09a715bd0e8b07504b10c43342ae410cac091f066f895b9d250ae40734c8b4f466fa19c10ce28672432b032bc0cb20cb6032a8339c1a1c0694069b8351c198c0676034001a241a7e0d4f067f81a300d44040958c20e939140e042a051d2e8a909203a2902d8a14c474a4859202f70c54962aa89774310814e812ce84c817350c57463721838191e311e08bc88cf42200111822b4315d0c58891f02148256d19be86704338a1958195e065906a3819d819fe31841d15214000a080c6e4323031dd0e148d5706c781b601bee06fe0603a9d346d641392164e0c260ae13a2614750b4f432a81a515b94315d27b298a812f50b4f462ba1995199e8656032e01a501a8e0d4618c206384522e8c4e4637230bc882c2c181d4e8eae42d42e42c6982870a470b2385d1aae0d5a035701bf80ddc0dee0603a30190be005ba429e0174183b41149c3f4355c0bd806fe180f045e5cec2db1d0bb20694434aa1a591a5e86560657819640cb80665067b819f80cd40cb71888a31180c4439e01c71210f810f613dd0467a14304ebc1179111c044802290233d08128502024889bf9cda0e6e0737c84481ce909d25cdac22981d5cb57d1cd32337d0ce086560657819540cd00cbb0336010257124842802810e5e911cc8a5e02c88adf822b2c4310cd08eae432b0337dcd343339196c06721cd30eae821f021ec1d5cb9a6466fa9d250cac0b06045381148732c0ea743aaadb4db73416a139921a1503a523a59721634c143852385d1aae06ae037f037b8180e8c0642f81482822f21954197c0668066d01025119e893f042f01430106c88fa429a02cbc0b4c857c4378a355c6edc1608089436f21b638e2f14cec8c7a134e1863448f014049ecc124420ac3ffc0d10069c05ef0aaf83a22a2d8729a582a6d8886b6435c21ae56d9c317806ab8357c0d620e3643850379c0e0209a70603a301972b685860723ae574161e1c5208a004f2707d062c45a7242202d34c4d472988aff1ca9213c8160ce47a72a0b94e1d0f394e04f3394884f3162a8278162a9ca18e51413cc278a076783b781db4e3ee1d0e89e64f15045e45a7a114009e4391e44230daac725c886f021c01d700ea888ae42b201995199c8656065b01a500d0a34a3316d392c724d38ea180d392907a3a269dc1f4e42c1fac8b077243391a5c8fae42c72428b071ef705a6459d38be9b6d8f3a87bb03a981f6e0fbb71f738fb5c8803b692c548b16057f83edd176c37b21c7987a19c8322c18626a3ede0b4c8b3a71af06f146f3a355c1abe0700704137b203d0a269c626a0fb745db2ae686f3a357c0e000c075c6d8c06883038f68322a18482dd416991674d8be180e8c0653c538f284d3a9639c4d0dec8626a076644d38e3ad15fee3a6289a283f71cf0ed645db29639b92862c866fa195819ce067839af0694434b219580cb2066503350c43022b41bc571a88d57704108e70ae50b4e5a60a1650d3cc1bc50de48de646ab835680d5c06f506fd01c280df80e0f0b5d89d34444618a60c588a9e05a721699190c0b2e48332355c6efcc5e07000d0d669e40b4f5c540c4306de8866546672333d0cac0cb6032e0351c0ce40d4618c202569522e90d4062722e5db9fc2d3d0cd08cd6432b0197019be06a0035302569522e90da58c202e5c21c0313a6f6436ab189a8e255108ce1d270fe8aff0583388f822f2c4302d34233e61743eda08bc891e02808618d29f28cdf43382991c4ec6065606578233d19ce067602151cfa9c10b8749913371698558c26021b42c1c7db4117956f42b95448f89e2c26c0256e1f6c8b0761750fff07f781fe00ff287fa039401ca41d6c0eb703c201f000fa207ee073f2e0f10a4804860483012100edc88df46bf21b010d84b80006ab81ab80d620f4646cb81b940dfc0dee03860279c180e8c06493205aec0f5884d21b8403cb9707c0fba5bc416b88272a2719091c09b644ab224e84ed42ed8160cdf6a702a84701c1aae0dc13ce1dba24dc09e61e5d38330c57876e82280e0786fd6b82405830dec81e8cb6ab1817a10046bbcb21f17d42c6f10a325c4a6f6436ab058302ed941241bd40e14dfde6fd696bd432aa32dd0cac065c0350034bc160cc2ee6fe80f2e493701db913ce380245830e0192d7a8655465ba19580cb806a00697b0bb9bd90daac60988416452537a51f750d576feb0d7e436021b091aae06ae035881bf81bdc070c0603adc5460342a795cbcde1d6f6404791b558df241f8e8c0744f30dfa9bf34df3c7dd4df381f748564058337d783b72df6118ec351d0d4a8656032c8337c0cb006961a51a35682722df58272c211951841c309324147939f42ed91cd413d04db410016f9e87c14be02df0d0b12ddce626ade2a45248a7a1bb4a16106f7a10d61bfc870146ad01ac40d6a06b93a330400421aa1ad96f7a8d57053d123882d422a781adc8d6f46ad01ab81b8e06e6054ba2e1c533c9d35bd64c5e021ac24780a0226fe169e8490048f90a8836401b646d641396110e13920ff0909d4487906085e38de810ff087404487b1fe9bcb8de491d3c0ef603e0a1ce5121e040042c33773878383f790e7c890f1b89a09b9bb383adc0f0a0e7e5bc521490120c04846e9337886eed36da180d05840fd50a9e046fa35f90d8086c246ab81ab80d6206b4035b01bf81bdc070c021b2301d180cb71510b737706ee5054c498e84009bb8377182002dda440fc35590d608d57035881b940dfc06f86e550a7a0a5b04358200216a16ebe8917024601cd1121e20a60961374d43992243c6e2605861baaad3050e14b72f1c2f0d970963062c42c304a68169c85a642ce0428d190c5f026e82890702428149011be8d7e43602355c0d5c0d97037f037b9ba04dc4db9b4dc20603c2d3d18ae869406a3816c5182c31ba08bc887b021f101982c302d390b4c859c059d0d8bd211e8d57035701b940dfc0dee0603a5ae06034195419f6128408130b4e42d3232198afc117908480425021301c690e388e3742808285d8b2414706218a67e189d043e081305a84959862c8378a37991bce8d5703570357c0dea06e603800301d56e2301a0b5084b142592ae780b8816ea1ceeb4ce5b4b2bea109ec0694434b239bd0cac06590332819a9888c2d390b4c8594255308af5a81a351834a21a591a5eb15c432b019640cb804490332819a8196e350308130b3702c305a69b712cae83cac2d3d18aeb6a9430281818181c06326d4b2bb21e3f14850dfd0efa43b92aec8773c1e450f94abb20f3d06f146f3a355c1abe070066e306b6435ca355c0d62070166e336be17d4352785a7a2eb80bb216c60800884e086905ba45d3895f873badacd4b1c1a510d2c8d2f5b58219580cb2065c0241019940cd40cb76aa73181694705a842e20936822f21a5962b886590447926988300d9a821acda591e8e8f2f44d3ab559ab92c39c0c4a86a046a3219580cb8065503340333c6d2e07b6427b073b83cd4c36587542a784f503668039e22cdc6c583544428f0d9bc0e6ab2fa5b3ca1bf90e008d5706af835f81b9c06e80385038781bce08df42a70ae6d6cf085f9064da2bb855fccf0d96ec18b10dfc870046ab8357c0e140de7063ba16542d2c12a5330cae8817ec05ba425a9492835b2355d9b8c2a7815cc364f458705adc51b60f2754122d0f4687605a645a72d8bd0b380d570847a1ad81bbe06fe0357037b821b80c0742f88d0d05974d29d6c9407e15a1e8d90d83ac2cdc289a05a645838d8ec0f28b6424200b5de9a6aa14c069d08656032a819a04cec73ba18ae84f603d8299d862228668466b219580cb806a00353063853a0435f80e142b9b11bf0b0e51b709a7533d0fff0268829382246b5f21b098d8586850361e07ff81fe509b239fa6c340ffe07d703f9db08413641cec073e0743360687ff81f1909b21ce61ffe078a426c873487ff8d8181d7e07fc03a0a13580f4aab9015bd05a41ae6c117909b204d504d701cc80e788e7a473721cd9166e0b0713ad8ae400b4c96900467a1bc508e00d5706bf352387ff81c4509b2396e080085a8452d0296c0f98a8b7059b816990de28d5703740560858387e995d887a485838fdb822f2d2285a7c2cdc87f42d3d6b5e8539020c8c5700b628a5f133b022bd115c84821886219a10cac06621a32a183022043ffc212884701a91a1fb11afc86c246ab81ac40de2070c6983066546672333d0cac0cb6032e01a501a8e068506a30c610151e8c4e43132297c19bc0ce66a450448133b08af9ad10d62d621886684335233590cac0659032e034180d400696035335988332a3339199e8656065b019700d280d470342835186b1ca45e19be266444d3895a820c81068115e8a36188624d7c4ad42d3d151e8a5f32d70448115f2fa8434a21a591a5eb15c432b019640cb806650335032dc621804486aef0dd743762355c1ab4070a037934c18204a9e2c56324176166e26590b4d0b4f462bad5110c0a060606330397c0f900b5605ad01d0961ce31510312a1a810d4286a246a321958195e0cb6032e019540cd006810337019c80d0a0ccf0457ad5456a0611750813354c176da10250ac8053068530401020c0c2fc1fb4b49203cd212b1455e256a0c58b4ce427f027fc1c7c0f7f02350235c0e7295ef46df236fd0dc28d5706ad0357c1afc06f5036881c00250c079045db0d4a12924338113c4ad0a1a2e4aec479dcd47da8a4104855743139146e256e4e4c237e169e8c5759f585b185a7a14e00892117358ae0c57814be05b1456b81868225415da169eb4f20204a14c022e68a6f1a81219580cd0069406a3816c5630835034667a19701a8cd3ce4f1a117a08bc8b4f433281a804f16275d0467a19a919ac8659032e01a580d4c05b158c20828486d419554e70a6ae24b71cee46672333d196c065c0342835199c642d3d0cca0d06035002a3d69b61cee4334a3359195e065c034101a9948cc2d3d195c92fc465782e580d0429da0812b433452fb3fc8697ace5d0cb8053020d3040045730d29d109c0711421a21ad90d708d5706af81c281bce0726431622c1c169c85a64593957282ea8bea166e23178060321a5562b88724497c8c1d517ce16bb0657811140ac8041904170888c1a2e0abe45979eb4997c0d0846920b49469410b4f45d7817682d8c11795f508694434b234bd62b88656032c819700cca066a065bb20097d4211218ae4d19c160ea0fe6884345e420081179169eb46d42b2062f44e62273605370830d1a0c8685432b032d80cd0069406a38333862182917422c25a40115e88cf420c020b808e2047210a6a297c0b628c2f02e4a0af8793a1cf14fd2346703f0a2c1d3f441bc5233a379a0cca0d06035002a3d189c8419028e08af9817ad10118ae85640c5e89cc44e6c20c34204a34191a0e8685429801958195e0cb603340351c0d12069106670c4306308045853c5831390824290c155f2824535781cf14fd207e1458389fa10de28de746ab8357c1afc06b8046fa215c21a42d3d0812865546572cff10cac0caf02d4834180d040a76151f05640c5e81590452ca6864342a754cb4842d3d0ab00b3719c221754673484a919810cf9514be053019fe010256786b38b19cf2ca6c0f5498a0466fa19580d2805b14a268ce2c0b4cb39e594d81ea94eb609a608f205d754ec60670545d232bc69fc2d3d18ae8655432c232dd25f88656032c8197019b60cdf035001a941a5e318402d8a3139185e0b9706372256909588c17455f33e359c4b397822f2cebc6786944d19c5816950b22339e425b0ca6c0f54a75b04d30cd65669605ec13b18102546ac8602588609e2c19be8be70457a233d0cac08f7047b0339c0cf00966132f32fa532ea16a10c5886f143792355c1ab406ce037a81c280da2338145bf8180917ec05f9025a831dd0a10524a0b50840119d08ce901cdc8bf6030122dfc397e8d570378a65d99c58ce7965361eaa134c339d59a5a76395d887a084d30a97423c82a3e6706073559c5879485a7a1a510d2a8696432b032bc0cb20d06035001a080d4a2919151f0b0721fd0d4718dd069458ae2195808320d06151f337f532c8c9b532ec16a1574016ea66040c0746032cb740bd80be705fb017e46666337019b8a355c0de226a90b4d06f566512bb1079ba26984eb6333e19b28cd2c66b2a76318860ccc422c41a510d2a8d2f432b032bc0cb80cdf068301a08196e175d053b263699a588d594ec60409466fa19c162180530032b032bc08b08d0e03448104939cc2d3d0caa8658432b0196419be06a0035285d7412b6b18402d8a2dec62746281093c0cdf432b019a019ce0678188602598115e882e132d32fb45db3327822f2164408e405a54467a1bc508f20d57085981c2893243c6d0f1c84d202eb0bea10d288695434b234bd62b886560657819640cb80665033a81a200d200679033a0343c196e0a9b1984810254f16042915e30cc115b3473ea644c041804170c8750a2a13320a600429155d0a9e037f2355c1aac0dce03740153997cc2ed839acaec439b498302004100108bc8c57454f0163016340b1b02308231818bc0630073dac9a50ab00b3719360c9b40f2ab2ba425b0cb4c65ba86fe46ab835581b9c06e84c1b05a843162301d180c85f102f8017e417de0c7752d485ba88300cae565360f5653ad86281134c049e066fa195819ce067804b30cb0117ce04ca44cb228b8105c22be0b50860245bf872fd1aae25750fd12bb10f4304b619428ca6c1eac89a61953a2f9c6554865603300339c0cf0043104b3024ec4cb432fc19be0688651b05a8454f0180916fe05f10e5fa355c1bbe06f102d321695160eca3a0b508a9e05fb018094ce00b7f02f8816990b4a9cbf45838355c1bbe2754165d0b4f4bae826980b62895b42df016f0124c72de169e8fff034a21a551a5e9ec2432b032bc0cb80cdf068301a200d380682065b898d908128a7642a0816a40b980bde0256220985574821d8ddc1754176c31bb0f2b07e242b20aee0648e302f4204a12d80a60325942ea8bea10d2897c0432b017b00d102a9e169e8fff13988830d1a0e86854657832d80d120d3a066701551154e841205ef2116116ee051c189d0b4f45370c8c04e6220c35366034190d0a8795432b032d85daa0d16034a03338210c855c455d2297c105c05b14457a1724940c1754176c2fa843caa1a555daa0caf06032345c17ce15720d288696432b019640cca066a188630bf83f7073d17d44c7f9907c279d7dc41368274cc5710d2886964697a22380cac0659032e019940cd40cb74d11045e58ce0c7ec640289db1902a13d81ece0e97038e31e7822f21d201e5e071863cf316f086b040953c5ac9982d4218b10bd45f0208bcb1ed4212010980e5404020be0217b00bb005d617d4285240d2890b5097931e918ec21d215e4a3a5e1e5eaf251ecf2fa8458301a510d2c8d2f432b019640cb806650335032dc621816bd0457a8d8164cc117962fe09e702ec017585f508b06034a21a591a5e8656032c819700cca0cdb033a819a80ce80cb718de8c6f839f4842a02148233d2d201026578c24ba0bd85f0213cec6ea20aec36208bc85d802eb0bea1160c0694434b234bd62b88656032c819700cca06750335019d0196e310c022c2c67d0802044610a48233d2f80842a02f61cfa822f2102510f4b26608bc8c5742c602c6c1fbe07f003caa1ec509ec17c048cf8bea10bd80436434a2213c0cac0688055722a1c2ab41d951e4c8f1e458b162389478c5783caa49b876d42d3d16bcc5465f5090a62d7b045e454f019a0119e847010b705a8431621ad90d728d570358b167822f210a4085440660b50862c435b21ae523a20d57035883c6d0dea070a038092b582690427d219625de123e042909730c9721470d1a58ad0d1b834a21a590cac06590332819a8621822be1ffe0565054d8aa782f70c7f85a7a315d1ffe0b5f0302018140c0c0c0e06330319c0e5c0e5f03b101e300f9007d903fb03fec16ac07fe43fd21d090ca8090f026c82b58624e0fbf42c30100120ae106a1895a1bc51bcc8d57035703558a1ec169920e62d3a0840041e0813312303b8249b8176c1e6a08a009e7621731154335219640cb00bb6187381e69115e84f603db2112061b21026176c079a427b01ed908bcb10c022c222bd10f6b26650f2117a176c079a58738c4145e4a1eda0890102661b230e4187a25af50caa8cae432b032bc19ee06a01862219f80c4885010517826f908a2275a115e8fda587521958618884b602240c1d54cb20b07207f065503340c2fc204c117909020482618f06654667a19580cb80655067d83518081286244224028bc4eb4108586acbb54180c85f924a5043e1865a1999199e8caf032e019f01a8c09be428d0624822f211614f160481028e0233d4cfcb5fa19b60cf70350012585de2189208bc9690022c221ec467cbea114e410d50d6c86b846ab8357c0e140de70809283f89e992a782d4218b116dc0b6f02f508734be042c1c507e86f143792379d1aae0d5a06af835f81b8e06ec037e01c0011be8c0742ca0239c4e9a158c0ae506b6435c2355c1abe0d7e06f38c1e046fcbea01ffe229c458b8393c0eb20f0607bf83e7c0fdc8fe643fa839ed4dc027a8032a010d50d6c86b846ab8357c1afc0de7046fa1fa10b280b07169d2e751d6f0b4f462ba3ffc5f70304c45e7817a00c680635072b83fdd1ff40fef473fa1f911e8e8654056b013640ac8305e17ed8aec8797c1179085404290204a1955195c8658432b032bc0cb20665068b819a8119e84810457a11f011ec157a08bc8c5747ff8c0bd18cc0c6703ff21d091f9c87a6426c815905db68bb617dcabd2d085404290204a19550cb08656032c819940d40066a16bf2233d0a38ac661ffe30034563815900e480fcf07e3a1ef00fc40f3f439e21f9909b2065418048c0745fb62bb15f730b4f42a90154408520409432aa32b90cb092fc432b032bc0cb20d060350035380d0406a50547aa31c172c29da176c2fa857dcabd2d1a5e842920d1045e57f6a2ed85f50912317dca1a510d2c8d2f57d3a19580cb2065c17e3019940cd40cb70204a10a008520412079d2bba87ff87b085fb4871e03e021f151f1e0738479d21ef115ac0654026c8aee00812842917ed8aec478fc12a57d3c11795f8484a908918be9d5f8c2fc9468321a150cac0cb6032a819a0199c040953c5810495dd42d3d0a92ac54298b07e243d0aaee00852102608bc8c5757dcaa09116340b1b0463018c04d981f8a2246b09a08bc8b4f4437810e00eb8076003aa222b90ac80665466721958196c06940342862d921a22d3e169e8fff17a583cf80ee80e3603d103d191e7607a547a701d280f4827f403d303ce81e8e07a1039b23cfd0ca8056415dc010250a602f5215ec0be0d09ec278343ce217600bac043e02d8a6ef020ac11795daa2f6d02a4a7ae84e6c0d064683a1958195e0668065d81a240d2208cf420aa2abd08f2043e02c881e815eac2c9a08bc8b4f42ea817600bac0c0742d8a17b00d288696432b0196419740688033501055155e88cf421f0164408f207a0503521e71160e063c141e8b4e822f22d3d104e2f1d114da17600bacaf0a169e8c57571ea2f380bd805ee05ed8bc151ffe2f3843ff21fe90e848fce432a02b580ac82edb42ea97c087ff8bc185e48871e03a701de80f7007c047c301f151f1e073843de22b580ca82bb80204a249c0f5c84f6235d2f0942980bc74453685d61788839ed5e34117918ae8d074342a32bc196c0689066709e2c587c858c058d855487ff817540bac2bc643f723f994dc006542f810b4f4204abbb4853c3ffd78143ffc5ce22ef74563815901f9e0fc743f281cf11dfc07cc03f321950410e5f025dae0409465ba19701a5e2ef05dd1051a09bd0b4f5776016c50bacbb7a1ffe07fe43fd2195177341d0857701cf2169e8fff176f217540bac05b143ff22b58be04bb6c577007e244730b4f462ba18140c0ca8c60a602bd85da706fe48ce8dff822f22d3d18aeaec317502163016360554434421a250cac0caf034a0341c0b6285d645370b4f462ba3ffc0c0806050303030381cbe076203c601f641ff607fe43fd21d0954628654056b01754180e86fe46ffa355c0d5c06f506cd0462909ec07b64280810f809bc8415467d232d832f42d3d18aeae96432b01a501a8e05b1463721758185e791608bc8b4f462ba34180d100690114da15190bac0b2602d8a15510d2a86964657819640d54066a068781a94119e8a9b4637215680ab20a1f27bf0fff0388a2b5872dc10010b5089170246095f8200221dc1d5c8b0715f7045e45a7a315d1ffe09f704fd81c780e9c077a03dc01f011f0c07c547c703e3c0e7087bc456b019500ac82bb80204a14c05c9085d502eb0301d0b6286fe46ffa1a511aae06ae032b01bd41b340cba020aa4629087c04f60f5d05494f5d0341d195e0cbb033b034fc082a84b9421f028dd0fec1179169e8c5756b20b8b113ee09fb03e103e380f7884bc42b2019d540f2865602ec0175939bc2d3d18aead7a1709217a00bd2063403f2215905c288675433b233b919de86560657832d80cb806550334019980d24068a15c10409825e214604bb41179169e8c5756c4214c05b642e0542c602c6c0fe82ba445572176165dc315d5bcc2de8462d83f390ac82df216f6a19950ccc8ccf432b032bc0cb80ce7033b0351839f4851a5afd0481028e028d85afc91065761045e4457a81a90cac066859330b4f48682dd6822f21a510d2c8656032c819d40d1006900335019d01a1e08cf4e7d212045b48050440d12dc0432b019940cea0d06035002a3d0a92856416e5a1464e89c22bd5632103c4334a3359195e065c034101a9814ec8ae7522f045e432a819a019ce0d0e0467a12045b481e0255eb0341d15360caf03448555822f22d3d16b405d615d20b63d0cac06680673834381a8e08cf42408b6650ac80a9b158ca1999195e0676034481a4439f48aae42820b26862bab1513d740d07548ba32bc185e0676063721410e7d42d3d1a0c06a00547a2e58410c8a370c4d0409432aa19610cac06590331019940cea0674150a9cfa85a7a315d0c0a06060c490b4f462ba281c5ad6097a425e213480bd209674673a19d10cac06590332819616b2c19d50cec86560657819540ccc278b0813045e45a7a315d091c2cf2423001184140e048216850b5390bd005aa03f22b3dd0ac80656032a810250a60278b5664055585a7a315d1ffe2d1443028181816ac07fe43fd21d091f9cacf7432a02b580ac806561518a195419ce067802ea810250a600827049389e2d0f6c866646672333d09ec0caf065b019700cd80676034481a141a8c08e642aaa15190c48859102ad02ad81fb48a2f051b825dd160e096745a7213311bcc893a0357036684afcaf1808128655465ba19580cb806a0167ba34bc0bb08a72169e85ac05ad016a40bac2cf7432b019541a8e0409429809e2d199c8ccf465b019700d0a0d46148c0a8f83328336c4f160458443d892e96430117918aeacdf44fb827ec0f840f8e03de215905770040944138125420948694432b019940ceab0fe169e8c575663a17a00c68062e03f22159059a48656034401a40164c155a08bc8655033401025119e85300413812040aaa8458539d0689822f22d3d18aeacb942c602c6c0fe807e255d2215900bb0055642d8a49a834441179169e8c57564c218140c0c0c5b07e721590594a8656032a819a0081288cf42980209c0902045855e68666822f219940d400624428e01161115e88270204a19610cb2066a044708cf822f22d3d578c0409432aa1961196e8656032c819700cc406650335034bc119e85b14240812514b742d3d0b580b5a02d48b1400f7807e2161f0175858a8ac690204a14c0104e0a8f45cb0b1b10cac066806a3840f1522e848106a3211610cb8333e0cca06a00940845885a7a315d0caa8658497e219580cb20c2f05cb019880cca0cdb06a701a94151e8c6e429802a7c542a0c9f114c8c7f85a7a78090a908b9625f9045e462ba1590586689f704fd8175857701e024204a341d0d0a88270657832d80cec0cce11920977822f234190d0a8656065b019540cd00cce0204a233d104e5ab208bc85d615dc0ae903c048409468321a15104e0656065b019a0199caeea18ae8fff079721c641e6c074903cc01e650f200796137183c9d0f2a0f1b478f81d201e5e079a032a01590577004094214814c0580085d6029b09cc43c04a72c0882234190cac0d47148ba30bc18dc8c7a4f59045e45a7a315d0c58abc615ec0af590bd805ee05ed89cb10b6285d5034a21a59180e8656032c81bf91bfc8cba033501a941aae0d5a020aa233d18dc8d7e038501c38087c04790323031dd1e3c8794446fa16540a127b5210f4265b4f170b4f55e5016c50bb027310f0127b111a0e8c16065781a240d2281a20d289d08432b0141103541179169e8827024a816c50d288696432b019640cca066a13c5811610902233e169e8cb74c5ea19700bac05d823cb0bb604d3ab70822f2315d195c0669033b01a24081289764298027ec155e858c119f07e242b2208293b385a8842d0478859b82fbce5fc16a1173e05d2180d062c42d322d390b3842320d6806b6315b045e55c30ae40119e9690510d0b4f4334219a90cac0659066f819600d2c095a4e7b2b728e64a337d0cac065546c1045e4467a120408b0841402aaa15510bdc2c9a169e8665466721958196c0655034a019c93eac42782d8c1618b5c41179169eaa5242ac0ad55101c080f0437810e0118e046403ae01d80115c866546672333d0cac0cb6032e01a500ce40d4604ad273d80b628b9752db045e45a7aac610a540a56052b816c01ede07ce07d303ebc100e0b570547a34191a0e86844342a1a190cac0caf032c832d80cb8066806738351c198c06760344834fc19fe0cce03510339812b4895b4c318ac8512de04b804b70259d155c898f15928233d0904a7c618ae8481051d231e896341179563a2a8942151ceb862ba17b818dc860e2a8b088e115f045e45a7aa9a855ec8489048b01de00f02040505ad8256d19be86704339233990cac0caf065b019700cd00681033b033380d0c2af80467a9d7414ec05484547a15400aa225da08540a070973045e45a7a315d55102ae61571a10a4123e095b4338232bc0cec0976425ca2f3813eea58e18ae863607efa963822f2315d558489f703e10118008c4288514362ab30151e8a5f02a8015445520a98f032b025690caa0668034a01025094241425592095a4e7b2a83866fa19c10cac0caf131f219d817b641ee169e8c5754b1a2f380b54062e155a2aa0c12b48cdf432b019540cd02a5d08132a90432b019540cd00409554e21999199c8ccf4657832d80cb80676069f819c80d0a0d460c3181521151e855104bba18380a34313a08bc96900467a10a8140e048204bba22bd0cec84180657819c04ad419880cca0675068301521151e8551150a8977822f22d3d18ae89fb02f4a963822f22d3d18ae85cc020d0a1d4081285b1482501955195c865845e7017a40cac0caf032c819940cea06820335029d94eba08cf4215287685a7a315d16be060503030a95454c2865603500625832a8102554a6093f12b5045e420c8106812b48672465b033382d20a8d2123e095b4884067285a7a315d54608b5e05af818140c0c0c66063381d801f9c8564152124b3d442893da1a0d045e5519015211a0c8685434321958196c065c032a819a0199c0ce6143e04098467a1208457c29b83d741896169ea9b315050a84519be86704339233990cac0caf065b019700caa0cc6033b033380d0c2a1242b209f410a9292cf024482458542a04ba455304b9828c81404140ea5ba0efca712169e895a44ada618c39ec048a048fa9eb822f22d3d0a540a56052b83dbc0f9c0f974547a15901a0c8d074342a1958195e0cb60334034580d120cce14f80233d0854048202aa211c822c41179090208af447b011f055d42d3d18aea9c442b209f7d44200bce05e7817a00bd2063403170a72d08340409432aa19610cac06590331019940cea0d060348019a80a92a9ce42150a1e082a4a70512ee8a07164d05484683219580caa0d160204a20bc55dc1ef00fc807e250190b4f462ba173008340409543a819550b62865605e7017a00fc8868802b20556822f22d3d101c080f0437810e00eb807544457215900cca8cce432b032d80d28067203428256939ec054842e605b1822f23ffc52c684240213011980e208716039003969080408bf14b22211852d0a6160ce086724657832d8198c06760667025dd0a32050152dd2977434a21a590cac065903310199419be06a003528256930c629174274296f85a7a16c552e60c3652db06a2465b019c80940256a088022ba08801162522e862646a3a327c0caca34617b604900e7b249784bb49e28713c2d3d50c2288514858a3c1080205300211010a4123e0a8f44ada337d0ce08672432b032bc196c0668033c01a041a1c0d470354832ec0d120691034c834fc199c06a2020aaa4fc523aa91b45878eda822f22d3d18ae887a021f0a4c50b180b1b062f02ab917b605b1430702e58312c1179169e8c57454d8a454119e8a764240817300b940b960457a23d808f808f7026604f650a34050403240c6e85a7aa3cc15362915053b22e5818ae928f0c4d045e45a7a315d14de05b145ed82df9155c8472031f0b26834a21a5950ea8656032c820fc19be0675069f01a800ce818630e7b025693140041a04b382a3d0a90855002a8825dd0a34050443fb0fff078303e7d4214100118ae8fff1460a1d641e0c0f9f07f3231781cf687e253c503b69108c28d21468a19580caa0409420b02cdc955c2cdc0b4c86f146f3a355c1abe06f5038501c01443c2c1c3f442d3d19be0d3e03500618c39ec095a42d8a2e5c0c1c18964e7090da45ed81410182c0c9f18ff2784514f9cef8a26a83f85a7a2a3d24ea0a6f4c7f078003df01fa545ac2c1c7cdc2c3c3a2411792d2008cf423801208115e8458420c821ec151e8a5f145422c1c75742a784e4c08df46bf2355c1bbe06f1059b82c1c0b4a8b2e431e01838abf410010b508fff043b81d781d7e8eae42b8a16e90b8049920e688b3702d321bc91bce8d5a06af81ad40d700a9e315b10dc24c9280308130b4f468321a190cac065c032a81a5019cc1cef4fab095a420c022bd0902a1de08805ab20904233e140e25de0d288d2f432b0197019be0cb70e7781025123e256e169e884602a4a152114be263e432b0337c12b485cc020d21f493efa211839de8655465ba19580cb806a006978a159161e9a5650a628444783229c87cfa29c9425a355c1afc08df487d241cc21f22d3a153c06b4035b035dc0de2043648cc885b87ff88a711fcc8e7b4b150eda82d321671415c18b10de286f246f3a1bd11aae0d5a06af81ac41afc070a037e01c000dc408df463ba9e1d0a0c43760c5885a645a722c9c4fc241ce169c859411bf0fff13fc0a0301e7c0774071b03d190e6c87a547a703cfd121e04d9032a01590317a27d0468321a150cac0cb603340333839dc9eae1ffe09a713ef83f1d0e7887e64487813640ca89fc2169e8655465ba4bf10cac065c066f834bc39ec095a45cb85b193fa2269c4fbe26ea1f8f0fff07a321cd915ac1e9608bc8c5747ff89e101e7c0774071b27cf8234258b82d322d390b38062c42ca02c9c4f1298ab18ef251b39930b4f42b2062f44fa08d064343219580cb806940673073d812b4895b42d8a247c84f45b4496843d190e6c87a547a703cfd0ac818bd13d5a9a19452ca731139b022f809020d074342a1a19195e0cb6032e01a240d220cce0673022bd08b084460204a14c0104e041204ada2abd146e0b26431f0c4e93c507668a7ca2f6ccf2411e408d09c9a169e84094298010a4123e095b466fa19c10ce48ce6432b032bc196c065c0340832ec0d440686020aa98d910f4043e053b29e09172c44564eba08cf424111768587962a87e303de846fc42740b508a9e21572749399327680ecd045e53ad8991c4ec608cf4240822bd088c04094298010a4123e095b466fa19c12afc86560657834380d120691069f82a6c164c060e45ed8aae93578f3f830122e6c603c19a9363e06684335219580cb20cdf034b235682408223c457c1995199c8656065b019540d28067246ad0a9e035b037dc0dfc043443012215c5f3416a10c588a9e219f1a15462ba337d0ce48656065b01a501a8e06a20e62031b90c324aee09ea04f904f7027bca61c32bc33342a6c557490ec5a7c1a502d8c315d4e582273464f831ec62741a893d748cb6020081a1514c42d3d18ae8bdb02f708991447c4b0e1ffe271f43fe21d010ca80ad6026c9458932ba276c148e0525028f09b75158e26e0137529abc1ffe270f1371a27bc1dbe8ad61ccd0c5747ff89bf115ac0edf44f701ed529be84220e77a20fc450a901e462d0327c182e22820503016490e64315d1ccc89ee0737a537d08441cef432aa8a1528108656062d0327c182e228205030297c280087321ffe26e603a0a159839e43ffc15ac0ace0fcd0fff039aa2b583ccc3ffc1fcc8ad61cf70b3a022f2315d1ffe2685135b22c6816360fe64318039ed0fc48564134b81e554d98267c1db50fff0423062f4452c8d064342a1a190cac0cb6032e019801a2c0694069d8333819cc23561191810c01574855e429b05f69350a9aa01ffe26ac535781cf14d2e1f9a0ac88c4e0cac0c16438707354953a4f4d160e1e520800a686039e210d5254e86b6444f1239934e212a44cf8267d4a26a69687ff89a2513de0edf473329a4934a41699160e1db24ade8b0738ab0435435b21ae51aae06b1037a81c280e0210f34d0f267c0ecb2360119f16bb180d056447350fff1296039ec0e82a6614254899ed33ec49503344399913dc58ca4a3a0e6e45fb018804ce09976199e9d5b432e032780c320d460c4d0a9e0378a37991bce8d5703570357c1b9c06e806fb01c000a9c464a19b60cdf049784ac87ff81d050e6aa659111305a6892a0626820aa4c5433341bc54bea379e1ffe250d12c5839ec0e82873c432a02cec0acc264b51740279c733498e1224684d5131d0e6e85a7a1955196e8656032e0337c1a5e175d0e7b05b185a7a19540d2813e9081322e8128e8e66931988ba0733473bc08128530151f0400454f098290a240a270288039b94a3a0735530d2355c0d940dce037401bd40a9c05624879849490ac08bef06ffa1ab81b3424c409630400454f01bf824a486f646f721be11ab406ae035881ba41b9e06b002a7015810a7c207e4bbaa5f9039aa21184b248d5706df037dc0dfc05284282897f517ec96360b508c06430122dfd0aec97c00a508dbe4370a355c1abe06f5038501c00940428380a0a25e546ab837dc0dfc25ac42fc830190c0485e042bb062c454f037380dd0070a02a7031dd0bf2158a0c58a59a039aa97111aae06f50385043cc24c88dfe46ffa1c011ab406ae06af836e81b3406e106f3812c50964852842d2a19104498142a0800862c46cb81b701b7c06f1037f014a10b4a86440285296844b5885f90603218094b5090f3426001bd912bc8d5a041d01ba4563418b118ee9252495b0e17860321809177405e00260025792052886a17ec0c064301243cd097c06f65112a159831622a78108c259246ab836f81bbe06f144030a9e06e701ba00a9c258c128e0e6e85fb0562928b095510ca80ad6026c88c7416742566076ba1f884afe11ae1e4f084612b8295dd0a24251c0f530656064f8305c93e495d11aae06f14ae306c4047fa2c1c9e9c2c1c2d348af80c588435435c248bd1abe0c6f06f388a45190c169608009057021aa94b10d6c86b948e8823ec1aae06b106ab01ac80d8806ca06fd01c280e0211f524c90fff07f301f99159c0b3b12a6a29388d0c16a1153c253c0891810d54a5886b642890289c1aae0dce0374037e80a9c056242b0217442fe43ffc153c252212962135809a80f5b52982355c0d6806b6042d886787ff81b1037b8251d1dbf0a9e021aa4aa10d6c93d346ab837380dd0054e0577856087ff828f80a24251147ada2118342a8cdf433921958196c0655456309e604f38448c4a228654452b0fff03f323b7d159c453a1ffe055802b208e7c1fcc0741527f2148020248e16470ba35680d5c06c506ada2248fb8a4fc85878edf925122ce80c588fff12558930d0a2408fb05138144049ca079951cd03b7d11748d7746bd2355c0d5c070a06f3031dd3e66169249c485e104efa4e19047a1fc83162937418ee863c49130fff0385238591c2e8d5706ad01ab81aee0d9706cb01bb80e080dd6045d03b7d449624cb1047a1f38200216a10b6405c2061f825793d68883a09510fff125303b7d4734079944f3a4bc8f8f86ac925d2355d221c315d0d6806b606df021990a509f1c03100875916ec14081239231683bf8830e286835de1ffe0a3e0891a8e681dbea4a346ab835dccb1c1b10dee43ffc486e2497451f0448d47340edf4cb1a35dd1674089b28690b3a031623ffc48da8c6f031e09224491486ae06bd0658c1dbe89e7449523870c5905a847ff823ec0a2009df1142891c81dbe88ba46bba35e91aae06ae03750376c1c0e0de602d222c9c0ad8057c457d22e9861fc7a3114dc1e024f6107ae9184c16a10c588fff1228223ec144e0c774385238591c2e8d5706ad01ab80d6806b606bb8365c0ddc0dd606f70658c1dbea39a03cca12c90962a2eb0e8ca12642dd43ffc48868d57035a01ad81aee0d9706df014a132c60edf51cd08fe83ccc35580d886b86169e8535088a043c125748a5f065ba4bf10cb8061a23cb062c47ff82a7847800edf51cd0448c0f32a3df1202a289c481c0c77520ca1c191c1c8e0f43842355c1ab406ae06af81ad41ade0d9b0433212c909629d2a424c885b8316218a918ac864102d221bc51bcc8d57035701bd41b348d960e148e1746ab81ab81b2e070606f7018a946ca315a47f28e0e4707a1c211ab406ae06af81ad41ade06e006cda3e08f8e84b282d4218b1153c062a462b28efc47c88d57037a81c2846ca8c774366236690c380d5a0357016e90de00de60308a112835a01ad81b2e0dbe0fbc04b282cf011f811fc23d5031523159478e236e0833249191b2c2a780e0c8e0e4707a355c1ab406ae036201c280d6a0d6f037002199422e216e0c58862a462b28db80c8423654e8a0528859d23b88316219040c8405a4429421bd10d621b8a473c062c4315231594752864103080307c0b4886f246f3235680d5c0d7606bd1a50831628e951aae070a2d130a9e06bb8377c0de208bb51cd85a4832a23498384a1ac40d7c658e0adc2cba08bc88460279062f4452c8d064683a1a150d0c86560657832d80cb80668033701a24199c0ce611af88cf8370037980a5086440b49040042d4216c80b88081f4300a2518106e0bfa451388ff8200216a10c58859e047f041990a508c870300a174841fa2fea0c5886f546f72355c0d5c0dbe070b814a10c8431de0b5084b24258a2e9c0b8c16ea13bc73a6090408af422c221e810f6047202388102508308d42169e98a00bae826984580102608921026169e895a42562269c125e8a5f02de0aaf822f2315d462e858c058d02c6c1cf68ad6026c88c741db489e7118e234191a0e8685434321958195e0cb6032e019541a2c06890667033982d7a043548e881e5546460409429801551104c041204ada28d822c429b81574882f041702569146c22be23b648de453622984c5ea2118235c1e5613be22da118803999461e229b117022989183a34190d0a8656065b01a500d441dfc4e621e8a8200216a145c61123039aa2ce8113620c946bba35ed1aae0d5f06ab01ba81bb606f506fd0366c21e604b1425928bac0b7485c4040fa88b5128c083a443f05a842ea02e9cf5a42ce8161e089b045d2461c2d344b14259e0409432aa32dd0cac065c0350034bd14e42b5809b211ae091b88ab9457022cf096284b3c4420229f08130b4f468321a190cac065c032a81a5019cc0b3a0e7788af81d9c89a60bae8479112b689260b63062c454f01448086a8d6e510306b88423062f4452c8d064342a1958196c066806671cee84d3892f822f21d9545448d064342a1958196c06550334033382d7a1ce9119f229b110808a610caa8656035007311142c14c008421526182e24ba2d7a12c4081312c53c050ad608e7846b83b2c4158a42416a115ac0435435b21ae51aae06b106fd01c04180e860245cd8bfa862ba19613d0a4bf2169e8c5745ed031ec193e0c4e435021a890cac0cb6032a81a500d0a1cef0baf05b185a7a315d1ffe226446832341d0d0a86560657832d81a8e0d3a0351031b944ac2f7a44c28a6e041f054885a7a315d3d741e02432c262f50cb204210352888e518dc8b772a8b0d7746bda355c1abe06f506cd843cc096484b1424c9d2a912307a31447e8a6e052f9fd5862ba316817b41dfc0a040780114dc780a44602d3e1a0c8656034a0351c313e16c6169e8c574204a7b083c8a865842d8a1964185e7a0e3d188536053721f486bba35e91aae06ae037a837fc21e61806160e39ea1ab4369e442c10020b50862c4324817405fd416a144360bfa42e81eb490ff062c82002207d09509d3b0d590b3a0d6f88ff82008247c3c04926712b706944697a19580cb80d06065b81025258a0a6e1058076586ad0357c0de006e106f3814a10b4aa0c50b4d06493d69060e189d0fff03ff039681d7c078903e281f581fcc879e3d8416c6169e8fff10a22122443a007fe072d03af80f8a07d607f303fdc0ff807f9505922b1c0ad220954310016a143ac8d5706ab01ac80dea05ba42e402e78173e83220b508d97037d02579173e17920a107466178e21b810e1086d9043c315d189c86a04350a1958195e0d4706a7831fc6374327c93e42b1c15ac0acf03fc01ca01d6c07d107dd23f1d42f486be1fbc8ad6417105a84316217a80ff08ad6032a0415cfe84100121e686f5437b237b91bde86f846ab835680d5c0d5f035881ad81b2e06d0036c036f80dbc06c006cf0385c1b5e06b004af240482bde08df482ba2b5817fe0fef03fd01f000fdc086650ac011d811ce0f4642942207d20522113041b826d80a289dfa02708277c0c8c076e47b321250ec34235c08d8046810a803fbc0ff007fa075b01f000fa207ee0fe5a1bd51bdc86f846ab81ab80d6206b4035b0365c0da00d9e070b81ac012bc901210a88855c7e3c18b1153c0c8717cd0bff42010512133f215408010400421aa2ffd080c83e5103e8946096b0acf086b0ad6032a05161043c4411155e8a6e0c98868885a7a16c5125c8694432b0cdb87ff884f50e508e56072d243cd15ac415e0b508fff1052a1500418c8ac7106f21bd50dec8dee46f7a1be11aae0d5a03570357c0d6206b4035b035dc1b2e06d0036c036f80df406de0360036781c2e0daf03580257920240b9f0af7884451fbc8ad61fcf062c4294223fd0a10418a41fa1002165c16920c4005e4456b02b3c17fe0fef03fc01fe81d6c078403e001f440fdc0fc75078a11a1080483f8433421990800a0fc44a3081f854f012d410b6862c44c3a14140a100a3b07b3231dd0c8c77a6080088df42380219911ce0476040fa40a40a50883704a3026d8116c051442708277c0edc86460efb0f6682d423ffc3f968ad603ff03af80f1207c503eb03f981fee07fc02dd21720173c0b9f04af2365d1aae0d56035920c8858788ba82002811040fc83050624191105cc415cfe5c5af42588780a0b50862c47ff8415c416485ea03fe21950fe842c1c59743ffc1fce9fc7432a01bd5255a826e0b50a0a9407116bd0a910d160693034dc157c8b9a430d059a82d422e7c12bc90c01b352092504a8826020ae8282182c313a0b508fff02dd243cc0bbc3efa0c58858e058f05a587ff81ff1178e1f7a1ffe0ad602b48fbe87ff81fe5178e3eea0b50862c4247012b8400e85ea1033a2ffc20ae43ce0cea06a004bd214683134117918ae858c058d83abc1db485564344281bc344c117918ae89f704fd83a681e748ecf425e219d50cec86560657819541a0e780a11f4233e0d10069005930aaf8200216a11ffe0a9e03ff039681d7c078903e281f180fac0fe607f383fdc0ff2a04207df280bd1aae0d560359037380dd006f502a7016e90b900b9b05cf07f100fcc8564040fa811115fe80de082c1fdf107705a8454f015a40bbc05ba437aa355c0d6c0df710158436882b85ba82d423ffc405e8d57037a816e90bbc202a1f7d0a9e035b037dc10cc84c10be50fff058303b7d23b68ace10078805411be889b045d235dd1af68d5706af835580d6406e4037a8366c3cde915323cf0d7e43602355c0d5c0d7706ad9e6c854f07c1d248006bc443323568098206fc0be5040042d423ffc153c1fc146ab835580d640dce037401bd40e1410120fe387f2d103e84160fe801ff81cb40ebe03c481f140fac0fe607fb81ff00b74854e02e40177817360b9e07df27f10107687e642b207f7d160c7f761ffe1fdc02270edf85a7a279c3d741ec202d8a297c39881e454f44a186408421dfc0a9305a84316243cd15ac0bd63f850fff03fc043cc3fcc361c23c43ffc0fe410f31fcf0ace0ac30b3a0b4d10600c050fff035a01ad80d740d7706c78365c0db00dbe06e30375c0de206fa037f01c080e1a1fac43fe21fe10ca80ad6213b0400431623ffc3e3488d70236011a03eee1f7607f781fe50ff40728075b01e100f8007d103f703d99178e10f347dd21bd91bdc86f84278835680d5c06b106b30385c0d6010120fbc2289c11f60c77421aa18f0158e081f420b020ed0a681f7d03b722c18fbdc22e9245422da3c8a9e00430c9dfc8f8e8528824c1d198fa6a7dbd3e380436456b03ffc160e1fb20b509f5a0fb1a385d0d5c0dee02dd22e783ec8052845a30435847d9f328316240480a508a27063ba10d50b4406454583861682d4218b1194e0bbb0314014a10b748a2706f7210d50d5c05a2070b9ef682d4218b11ffe1f1d0f95814a1144e08fb047f010d50b488ad602b487ce9177605ba46f721ab81c2e7cd20b50862c47ff81791173c1f32063ba2c9c3f6410011c2c8e1746ad01ab81acc0d5b240904004809238591c2e8d5a0357035981ab60dee040fa6b808a9c38591ab406c511ff0866454f025fc42dc3ffc3cce07fe072d03af80f1207c503e301f581fcc0fe707fb81fe53d4e84700f8103ef93dee8aff07ff82c181dbe9e460fd90441117705a842b481778086c85ba4477037b90d5c0e170809016185a741500f7ac191463bc16a10c4005e442e402e6c173c09df07ff87ba41dbe8b0f0ef508bb854f029983dca8ac7086b040047ff82a783da684160f588207d0fcc86ac46ada2b381ab406ae03748373c0a9c0b37157f0c260c8b0b4f4f5d07b080b628a5f043323ffc11ce0857047701e950fd89ec4430502c1c2b943139193e7af20d288d2f432b019701a0c0cb73c050c5748b21546835021a890cac0cb6032a81a14f01415f915fc8b070ad90a6e041f015211a0c8685432b032d80cd00cce0b4810948200216a11ffe08df46bfa1b010d848d5a035701ac41acc0da7036f0356c1bdc070c02dd240480bbc0b9b05cf03ef93cd81e6f076fa279c3d04207e3c009dfc430c92c3862ba10253c8a8658430c819640d4a31ba082c79fe18ee859c19370a9e021aa219910768ac7042da25fc12f6052844cf0227c18ae85144323077f039c0780a0800881f4227083b820023ffc15fe0b060ce00edf831622f18178e10f3437b237b91bde86f846ad01ab81abe06b106d3836d80dbc06c006cf0385c1b5e06b00809057bc3c9608df42c702c781fbc8ad60b4b08d60f242215c433412d03c86219a088422ee25f812c33c0504004316211d811ce08ee040fa12710a5084160f19018093c628ad6064b031dd0c8a8c260fd50bfe086b0602456382b581fde07fa039403ad80f0807c003e881fb81f748f4644cf0787d15fe0b06045d876e83162786018ee85144322a1380113e13b20c588646063781444136c09df04e3218280c289dfc0f0581db90b0a22ee3c009e02432aa5aad28108656054302f6c0d302dfa081296bd3159054842a2a5af514be502239a2315e10ae13163a548d57035b035dcef5c77b914be05d803060756c3baa759e0dfc9d681bff0b4f4ea004424ec3422d911ce219a136e1dd24879a1bd50dec8dee437c2355c1ab406ae035881ad80db80dbe036281b000d6005284ea126c5c43345af516fc93ea0cab04f1020022a783b12076e4ecf074d13b6c052846df236fd0dc086e146ab835680d5c0d5f06ab01ad41af40d9a035c0207d096288370433222d911ce216e0b509d480259212c50b881dae46ab81ad8ec3c10010c588d5606bf01b10103e9d52041b81805192e08ff046fa11d808e80866489608b6831627629093205f002592745c1b2e8d9a42942355c0d5c0a0f06ab035f80d880dff046fa180535900c9711ff1d810b511d8345bb1d86836e1d428ead850202d7a759e0b509d344eb5014a13aec8bee02dd21bd51aae06b606cb812c912fe219a3adc04b246cd21ab81ade0dff0300a1308433474dd09800d57037f060186df21b811aae74ea08bc98bd0e7485ad808128a6e022401521115e8d06424081958951c315d0cca8ccf432b019700d280d4706a31cca865b0cce86ff21c010e028d5a06af81ac41b7406e1035c8750829441b311b348d5a0357036e81ade050a423b08668697a60710cb80cb72d7b1ce9202b0d5a1b2d06ae06cd074a8258c13000c029d2a25071d240259212c53a5e8d573a550d8f093905a8454f1d12835a835bce8cc10010b508d56037a8207d094a16ea0b508a9e06cba1b311b348d5706ad01ab80dea06fc06ff9d0b854f0216c43341b810d5c0d9a0965107a0dc10a3612f50d5643582355c0d620df7037f01be017cc05ba45f70601834a21a591a5e8656032c819700cea0d06033a032dc0a8c8a6e0204a10a412f484bc42690967841b881f84d3812404adc1a5139c886560ccb0f6642781cd2821110ad822f2211839d208cf4447168f8241022bd08b08448043d04098c0e2120810f6116215ae15da0caa8658465ba19580cb2065c035001a941a5e732a12cc132a117688ba42210693c46fc63d87b3434190d0a8656065b01a501a8e06a20e620c6e84d38256d12b48490048f93dd85a7a327c0c4c8c4e461b10e082d422a781b9c06e8037a81538157e8a7b0b750856155d085e044b1b3e8200216a1159e05fe07e3a72700f5898b146ab836980dea05ba4e4f081f832aa1961196e8656032c819700d3006a5069798d9825304d08b62840084d3024ec142e095a466fa19580cd00ce7033c0405512cc085f09931c7f0e3f01fb831ec9ac903d6226981276095a466fa19c10cac0caf034a0351c0d3218b231b307c0456b071b438b605a8437a8387820cc05ba42d322fb81bce8c9b46af817380e00301a317a10260d5c1b0238c018b20800862c44278215c098404c104bf0207d082c1c54456b07171144e0c9a046fa543c2d3471611aae06f102ce05a686bf0419811be93d32a2b07c003f7070201ecc8b4f42d421398385a851e05130289c0f5888df44d3024ec1afc86c044ad2355c0d5c0cdf433821b601b5c0dee032b032bc136c05ba432a81a500d3204e242e4010250b62860a0298024985bf42b9837428d5706df014a113dc076e4583070740f5885fa0c870267d362e86d546af8d8e84d3024ec142e095a466fa33990cac065c032a819e819f6068103430102509b40530027521525151e8c3602b20a7684db863d9359207ac44d3024ec374c895a466fa19c10cac0caf032a819a00d280d47034c8102531be087e046fa11e480ac356d0d6086ae03588385c0df06b6a36720b0603b721fa909ea1b9f44278215c37b686ac46ada35680d5c06c5036006b5046fc226c47fc10010b50881f420b0113837428d5706bb81be80dfc08b7421e06e980f5885fa0300a6f0916ec05e545cf829f809a0883b436a21ab86b3c2d3d377484a009eea16c532d48694432b0cba85a7a315d26340409432aa1961196e8656032c8197019be06a00352834bc12b48c6e42d8a28dc182e0c36188f09a6049d825692634193119bf0d7e03621b1782d426ce836e21b8346ab81b38370e86d146ad035b81bfc04364300a2b3c17ce05fa05f703f1d0f5885ba44d3024ec16ec19d312b504c5425aa17e831a818060b5086b6036801bf8086c84c64300a2b3c091c0be702fd02fb81f8e87ac42dd2269816ec19d312b705a84db726d406ab416a10c589b5542e7019280b7485c202e081700098c86d04368a1b491aae0d5a0357035f80d8806bc06ed06d59088408b742bd05718d7088df82d426d3029868bfe0da7a355cc68c35f81c3c191b11bf167c45ff062c51aae06ce06d30635c0b5084c54263212d50b8405ba45cf84d0832a832f808128a6e21b718b20deb07ea461d06c411aae0d8f036801bf80e0c1b16437b237b90df08d5a035701ac40d8a06c006cf01ac0362e04c54263212d50bf4060145df0937832c865887ff819541a2c0d3b0204a17d814dc2afa360e10020b5090dc0300a18a517dc06110b75040046ab035f80d8806ce037a8387821b81b02442b8237d103e85a0044f08ff8d7ea1ab80da40dff0d7384c582d421b241c1e06294308816e917dc0601464da37f90b400d5a046fa1b44126e5b12358e9ae2442b9ae5836901b80098a9ae30a51060142fd04b5858306a643b74289825ac6b78c87c23fd0800889e103f1ad946ab835f80d886b6235ac16a21aee6b4e11be8a2735a905f009299ad0844d98f78a0188ba835701b009f5c2d3d32341ac903d622698314016f912b7098e329d1a4f08011a4c058301db90fd49aa00d5686afd1aae69fa0c588d7e036701c2811be8c77444d814200be208ba435e235e91ab406ae036401b440dc01a220a51062c442b8283c088408bb46bba1af11aae0d5a03850361c08f0859618ef05a842d902dd80be01a95442b9a9986bb88bb892008668368a35680d7822ee0b50862c4d39a170834fc8d5706bf01b380e1408df463ba226c0a1008ba435e235e91ab406ae036881b80130e8528428904b58316235dc1b7c1a784284196888d1870c8294222e911f6044e08d008df8d30a355c0d6c0d77037c81bf80e1a06014603a2f9c158e0acf07e3a675417f48dfb46ad035fccb2418b11afc0dfa03850237d18ee98a6444d81420159e08ba46bd21ab80dc00dff029424280300c111045dc113040fc1ab81ade219a0fd49a364507869090e149a1f46ab82ef80c22070618ad062c463ba17c4183e05960322a1c350e1c8d5706ad01bd41c1c5a3a0c589a000d0f831dd0a1005f1060f8684d21b886f546f72355c0d5c0d8f0368036f80d800d9e02942237d0a2404b5049b898782d421c291c2e8d57035701c181bdc10dc02dd230ec315426981276256a0b508c5643832383d1aae06ae06bf0376c0dea06e006ff8237d0b7485284300a30ec0ba208fe047d857e82d4218b10b6405f005df0184418ac87064707a355c0d5c0dfa0385037fc18ee8c074300a67b4159e2fea0a100c1e062b21c191c1e8d570357035f80dc063ba169e850104d38247830c694f949eca339908520aa6032e064c00d0c05b1429b1036825b0674519be865629ff04004316266bc11be86c0436121ab80d620d5b0386031dd0c7805080309019150b2219bf0a9188ba87ff8147809ea14c345ff053fd32b80656025621a200d3813dd45ef014c0155e884f10cd0b4f462ba18b10a24089b045d2148409ea14c345ff053fd0cac0cba068301a80330a0c77431e018480c8a996202d8a1a550d2c8caf032c81aa80d4a0c6e430c832780a1a06484597823fd0d8c86ae06ef01c14187e08b7456d0afa820022d3d1c2c8e1746ad01ab80d8a0d5b047fa2cbc10cc88b74427810f0103e84160cb504f740812895a465ba4fa1146e065c060b85010623c30d82d8c12440a60105618ee870c435881b0811be889b11750536025002a3909588a5e02470b8f820022d3d091c049105c7a2978103e9930020b016c508128536032aa41d0547417b029f20f464ca4a1218c87c18b10be005f10c9aa1bd50dec8dee46ab835680d5c06b606d381b001c2e08df463ba14480bf4099f44bf086682d4216e90bf01913325113da081306944697a19580cb80d06065b840d914dc10260c589924063ba62c838542898316405a846bf036981c3c08df426822e9c0b40326e19be8670432b032bc0d280d47034c98cd84bf0643811be99050583076e8316235fd0d848d5a03588369c0e18099f45130c778200218b10a24099f46d3a1b551ab40d5f0356038581b1c081f463ba11380b4023fe313c076e4243062c1159e056a07e3a54587dd444bc46fc10011aac0d7e046fa207d08f20416080aa102509220530043f0415864f8305c62741b010d8486ae0358837b80e1863360dea070a319b06d146ad035b843341c050d6206b910cd0d8f0368013190b8424de169e85a8462ba18b10bd805f002f8816e918ee85c80323016c518dc8492052f818345bf42d3d0caa8cb7432b019701a0c0d2f02a4a152114be05360b630d57035b08668c54a59f10b0a1faa10b610d20a6015260e1886b10d851056314d05ee050f0c6e86bf01c282bd89012028f013d4a2bc26988ee430bc63742d3d2fcc18614281021ec090404584332a1999199c86560657832d80caa0694065d819f00ce406850c3183d1930e6186e4c3d01025082c18640bc1016c50b90175d03d622fd8300c0fc74b688fba85a7a12442f7c042804dfa16c516f41056158e0acf02b503f1d29aa3eea169e98690c17010252f7c16c6169e84160c320614830a816c623a81002134e091e12b7040045a7a5b742e8e17bc07a32607030401847420b061500b6291d430a50492049f84ac8200216a10b9005ba42f8048e4080086fe03012404922b6385e169e85a84c17016c50b9017be0204a19610cb2066a080aa11e411be8d7e436021b091aae06ae035881bf81bdc070c02dd240480be0180a0924095b451b814600c180c4e435021a850cac0caf032a819f00812843e137f0b4f4c0c816c5301c5e0a08bc86964bd097b682e405d742f7c07ac45fb03f1d2ff284160c0785e0c7dd460190dea8dee46ab81ab80d6c06c0046fa241821ac10010b5085ba481c817c0103e8d5646ada355c0d5c06fe070b84048603c5dd808128fba432c219640cd41015423c8237d1afc86c043612355c0d5c06b1037f037b80e1810392f1d0b4f42d4211c0090816dd07a32215c2e8e17404b9d05e341f7490390bd485ed82f78178202d8a17200b7485f00bdf010250caa8658432b019640cca06a0033504055090204584be0219382f7e04ac45cb862688300c0784dd8c4e8248812802564337d0ce49699432b032d8087c5abe0d2886964697a19580cb2065c0332819a8196e10154204a1204087c116208bc8b4f420085a642f04179e02d8a1a592e2486590240926982d4217200942175d02dd212b10f5885f0024705b110da086d146ab835680e140dfe080916bb8bbda10042d3217820b7382569134c07ac45fb03f1d0ac85cca0b508b760249016e912b685f804d307ac82d425d2c2eec05ba45bb175b8bb2a19580caa06680204a4055087c16b642408159008b08fc7466722fd8196c07ac4339175d866f834182eba07ac45fb03f1d0ac805360a9109a6049f095a85a7a5bc10b628564034a234bd1f8e8656032e02fd819be0cb703d621025134c049112b705c805f785bc10ac83f1e158e0acf02b503f1d1f7497320b5b17378b9ea40492e721c2a2e74172f0b958c06837aa355c0d6c10d22de08409429b0195520e81522258a8d064b6b8685881c83ee92e5006024380a1ac40d7210d2169e85a842f602dfc0b7485c805cf05bf1080216990b85228d8146e171202d8a183009240a5f062722df90d428caf0d330694434b219580cb206650335022bd088c4056169e96d044ad21248083005b1434a21a590cac06590332819a8115e8481202b16f042b205bdc7e3c1244092442a2153c0434435b2355c1b9c06e802a7056185a7a5ad808128655465ba19580cb80d06069794c685a7a1284093c05b143d621a5117ec065607e3a3418b68c269c123c16c344ada337d0ce48656065b019a0199c5a460a02091e12f50564258b095b45a7a337d0ce08656065781a500d3205b143060297c5bf4105840fc283c2634269c123c5a9a0b508c0742582171024e420f8084210260c58935e02fd0c77886285a8827c11d5821f014c00a928d064342a1958196c0668066704055090211620caa9408432b0297c1a0c152612b68cdf433921958196c065503340333808129015421f01204111c115a19be8672432b032d80caa0668066701025202a8446024088af83162437018ac862a4b44030e863bc16a1183c0c3b0b750cbf034402158557c16a1180c8602464da2dfc0c3c16ea20aa8d5706ab059dd08841faa0800881f421aa35bd0d5c0d7a022708b785a7a186413ae8c4742501105862ba18b10a0005090507831dd1e8c864604d38247812b68cdf433821958195e0d470663019d80cf80c6e460b817b8137e897a4209087f830c8c6e85a7a315d0caa069406a3810250b628c6e424881830193e0a0605bf231fd0d3486590d510b4f46832341d0d0a8686432b032bc196c065c034a0351c0d3206a20673050442d8c13d409f2530e2b8e18b224dc15440b05a147809ea517209cc15f00b050588c0f6407b407af15e6831622a7813dc144d02d322d39163c16104235018e02bde8dbf4370235680d5c06f006bd02cb9110c22ee2c16944d05a7223b8225a466620d457b20800862c421c810e810ec08da046d81d780e9889ee022e235dd0d788d7a46ab835680d5c070a036c837980b4c8b4e4ab9218b10c880641138d09b72bd5062c427f027f8294449b8246e237e0c5886200af121638a8fc49b82a88144d0abd05a68aea057642bbc87c4251d15440a268169924dc07982af50400421c81d2513de1193117704004316212a42aee15b40adfa10e4087408da0753a1d78255c08b746bba35e91aae06ae0385037981bfe108b0b4d157d4200218b109fc09fe03e203ddd298614b10294248e46df418b10a8015ab427f027f81d3c14c3029424080370c55fd2afa840042d4218b10872087703af05625164e159346ab81c2818ee859c02d321bc91bce8d5a06af8371c0dd80e060380158e82d4237181bae06fe0381056302a9e15c60b508a9e08638a6682d422a78169c86f246ad0371c0dd80570456fa171453343ab8abec553062bc43f920c0109d098da11f811fc4f4608d2046a0a2682d3911de55c60b3831de2a8807400aaca16702ad685941cf5062c45a721bc50de48de746ab835681abe06f5038501ad41b0e070e0380031dd1cf484420aa704788200216990de28de646ab81ab81aac0d7a073d21108a924525030ac2a782a1c216a19be8672432b032d81a8e06a2063723278627451340b4c8b4e42ca81650a99411d40b38108f4357035e80dcc0dee2969144d05a7211d411dc059502ca152d883004265213a0d5706bf10738a958400889705b1884ca10d91aae0d6f46ab01ab81af408b74227081f87ff8546c3a0c1650289a2d3a0c320bda18dd058a0fd90b0f0a2683ffc169c85940fd9056429bf05a64378a355c1afc06c4047f88df884806f182d4217c40c8a86024603a1700173616ea188e89bb04dd0239809d49015433f232bc334c2d3d0d280d3702d8a30d80a6c512a0a0209a7048f0256d19be8670432b032bc19ce067604b384ba84d3824780bdc095b463fa462c33842d3d1ffe0a5f02a1016c50d2a8caf068b81a7883e45349193e0c17062721a810d448656065b019540d0a05494962814c0204c2d3d18ae92d3430c830d818dc8d474352a19580cb20d06034b0152514be16c61674237e0c588fff0a2e227fc0f8287c403e321f240c700639039ca2c3ca4d4475081cc1531216e35be116e9039057b054c821aa10010d6c8d6e46b7a1ae10d728d5706ad01ab81abe06b1037a81bc01af406e606f381c0420720b4e42a62510c083822de29028435435b2355c1aac044e29070b8602e00c0782d4217c0180e85c2130f0b4f432aa32dd0cac065c066f834bc12ae84920b630d5706ab0207c200417e02dd41001153c0435435b235b91ade86b8435ca355c1ab406ae06af81ac41aac06b20365036981bb606f506fd0381c0de00d7a06f381c04116e8b4e482002cb915b4081f49ad2266d133e85f8041d030fc57dc3ffc28ae87fc43a02418084ec3ffc28a00ffe03fca1d05161e1421269b144647fb25124743440806f3c26fd0a34311e09402e6a161e14210835134b8a11050ec73f411f846fc18b1153c0c07454d2321815b62cba0dcc1039263d14310587850c811be8b3a02d321bc51aae06c411ff142d0c59045a03162226c11be8d7e43612355c0d6206f1038601699169c859c063ba2c9c73d4500c9e8c4f4c98dc315d186c0b9a44eba17d0145e0c6e460b8c4785a7a504427ba05b144ad230d80a2c275e18ae860c024902df912b68bda051b831b90c32311e169e8cb7497e21970186c47960800889b022710bb85a7a315d1a0c069809628151508128536032c232dd25f88659032e018640d4a0d2f0637216c5182e0c7e02490b7e844d88df832b0698829c85b1862ba32b90cb08caf032c81aa80d4a0c6e4286832780c321922169e893f025010a8832b0655866fa19c10cac0caf0673819d8852411f887f44d98204c4d4115fe134d07f781fe80e500eb603c201f000fa207ee079723d99278285d505db132d89dc03ee920ae103909dca41551aae06c4264d132511bf0400422f218b120d408df423c841551aae0d56035901b100d940da6037a837e80e140435447fa35bd165e106002d002cfc0d5c0c7747e3a35e80ac808b7421e0207d082c135a44c704d79270c84304330219850cac0caf065d032b80cd204094467a12440a6004220214041589bd010250a60042209b3224e8107684d0429a02f9c206c9075157d045e45a7a1955195c8658465ba1958195e0659032e033dc1a2e066a06978411c119e85b1428101830092426fe08bc8491098d21088085004ac4467a49a066fc16a1180c8c0742fc10de82d424d50180c8bfa42e90174441dc16a123d2083b453f11eb89a724d343c244ce9161e1349046fa2ce8953c18b11afc86c246ab81ac40d740d77037881c30116e85a645a72167008888b2718ef0fef03fd01ca01d6c07c003e881fb81e5c8f66498e21754176c126c07dd24c9411be905546ab81b100dea070a2615040046bf21b011aae06ae03728356c0a988a7a103f1314083508df8248814c0084404ac4956041586578cbb823c84be824d80fba482aa355c0d8806f50385040e40b50862c421aa23fd1ade85a0083001ab818ee8c07437302f7c0a98853c0b750655493f92cd882b12f682d42479c252029fe0d88070a047fa2d3d18ae862c42d002cfc18ee8fc7431e0159025a68c36030c831b91a8e86a54353219580cb2065c067b834180cb00696066b04b14081285b1480aa12440c180502043f09bf896184b14259a04094298010882a4c315d0caa8658432b019640d4006a525790c9e18dd083f05370548862ba34190d0a8656065b0351c0d440c6e464f062682b2014d4246a92650a9106ae1bdd0c064603a17c40be00c7745f705ba82fa05b1882b903986ab86f189218cbb82d3248e4378c2c9c83342cec086a88ff435b2355c362419a0467c18b120c01066421aa301d190c06b8487d8b4e8379237991bce8d5a03570357c1b8e06e603800432854d41744603432788cac18b109fc09fe03e481ce50f2089ef0294236f9233a1b820944275e1bfe907a0963051c0c4d10f324c90656064f81a8031341a8062741a810d448656065b019540d0a49be19be8ce6432b019700caa0686092e840984f791db858787848587816207dd4195834a419a8467c1958334433990cb81a1a0a6042b60b50862c4603a301917de05f921bf12450ce1083f029c0a8f832aa19610cac0659035001a9486d42c3c92141958350417202dd416a10c5890f30603a301917de05ba45ef8171018ee84b243852355c6cbc32bc33b4441833e432bc338410d473f410d51ade923b4357011381af422ea080086b646ab8355840fc11a0113648ce0ac805350a8b0fff0918046d43fcc46d491642a781adc91ba0d7107f8082b122982c2844486ab01ac80d8806ca037a837e80e141012021aa35b91ade86b8435ca35680d5c0d5f0358835d81af406e10380822d9117491fe0603a30192406040042d4218b111fe8a27063ba2f7c0b7485d202e8820ec40fc18b111fc0c9702942321c63bc18b10b0a11f642d0023f818ee85284507044482002207d0b5088ff42880289c0a2411e9041da14f8173c05ba45fd118c82d422e7c4a7416a1173c29fe1a5e16c61a0c8686432b019700caa0ce60204a20fc093c256a1ffe11b442340473c0ff007f948e88435837c2207d0d621ac20d6c9196233f062c454f046d511f6047e021aa1ad91adc86b846ab835681abe070a037801b841bce101202d2a16990a50864421690d5a06af81bc01bce0b2e0b4b0b0f23290fff08cb84048235a07f803fca467c21ac41a811be843546b7a1ae10d5c0d5f06bd0379c161e46660d6206c211bf1197202510ba080106b646b7a355c0d5c06f506cd118a845da11d45a744158385442848094327c637422e9218035ea0b508c0642b0a180916fe0b9e0bcb0b7f0c050caf1a9f10f30258a40d4259443486f342d3d195c865a465ba32bc196c065c068f81a381a5e0ad702d8a18682ba4100109628947103f087a08b1083e022488af85a7a4450151e883e0210810250caa8658465ba19580cb2065c035001a941a5e4396169e8d474352a19580cb20698034b016c517b62dfa0d5c0d5b103f040044738207d116c8d5646ab8d7782d422579107685c205cf05ba82d4218b1153c0468059d810d50d6c8d6e435c2355c1ab40d5f06e701ba01bf4070a037801b841bce054e0809016990ac0856242d2a16280ba20b2e4637819100bf885120a510bda18ff043646bd21ab86b7c2d3d1a3e911c4657817600bac06950b630fff088fa26bc09b21e661ffe0741426c0735868f2347d0cac0caf035001a9021b48c9f0c4d0b4f462ba34190d0a8656065b01a501a8e06a2086d2316c872417582d8c1895196c1a8a195e1a860c1816c6155e85454344a32bc683c2c5821822a5a086a85a6435c2357c6f3c16991bcc8de743570357c1af406b8217b05a845dd017802dd42d3d176c09e602a2a34190d0a8656065b01a501a8e06a2086d2327c0c4c8c4e430d030582d8c31dd17be16ea0c9814a2219a16a2127e20da169e8c57486a031b90c0a06060c4b0c9e030c062683570d7a82eb017602d8c1900170c2f9a177c0bb70b7510790ceb05a8454f0299d170e05c1180f0a9a42a622e1c0ba216ea0dcc86ae06b78435847390b6845da239c21b4237d103e86c043570d5b835706e684770adf832b067582c50b2e837aa37b91aae06ae03788423c2d2c20fc204c356837641809180c8b7f17cd040942d8a32dd0cb834be12ce12e60c58905221330d570e15051217f504d2132f04a1081305a84316217a817ac180a153c06b606ef810d911dc2cba08bc8fff03e283f98467c355c6bf418b10d800e17207d059518ef0b4e4603a3019190c0c9718ef0d064683a1958195e0d16034481571154e8be720c30c9a0a5105f6157d0490097506ae1b3506560cf1045e43bd03c18467c34590cac341a0c588b3a02ce0237d0b2a08ee063ba10d920421c2a20ac35fa196e10260812865c196f062c46bf01c2811be859e18ef05ec0c050701435881ae421ac11790e9c0759119f045e439c039ec467c1bd51aae06b6086b0a5f029b105086ab81c2863bc1179169e904a0467a3f7c0fe816c6169e87c207c705b182d4217200a6c05ba455f22dfc17ce180a161e0b370b4d0c7742ca88df822f21ef00fc4233e0b508bbf02ee05ba82b20a8e8200235580dea081f42d421294086a85ba435ca17100d620701180f040042d42251c0948081f42dd21ac10d621be21aae1ada1abe06b8086b045e47ff81f140fac0fe60204a233d0cb086590cd5045e43e001fb8467c18b11ffe100803fc01fe51fec07c107ef019400ca431de0c588fff0328832980ca80ffe03e303f9c0ff831de

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17907 22002 == neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17907 22002 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 43] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 58, 10] (by decide)), ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [61, 49, 41] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 1 [62, 50, 42] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), ⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 6 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩, ⟨(m.bitC 9 0 0 (by decide)), ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 34 0 1 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 49 0 2 (by decide)), ⟨(m.bitC 49 0 3 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩, ⟨(m.bitC 54 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 2 1 0 (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.bitC 2 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 21 1 2 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 1 2 (by decide)), (m.bitC 22 1 3 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 0 (by decide)), (m.bitC 35 1 0 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩, ⟨(m.bitC 42 1 1 (by decide)), ⟨(m.bitC 42 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩, ⟨(m.pairC 4 1 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩, ⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩, ⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 25 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩, ⟨(m.pairC 21 0 44 1 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 22 0 41 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 55, 65, 77, 84, 96, 121, 132, 136, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b48 b60 b66 b68 b71 b77 b96 b107
