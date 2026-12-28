import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))))) (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 43433863536647) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857)))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 79724190736521)) (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 97316510998665))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 18143619768341) (.fork (leaf 48929945346069) (leaf 48930482233367)))) (.fork (.fork (leaf 48930482233365) (leaf 84628054252196339615170568)) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 88521357615255) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 90068884532266470469812234)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 130572843752768134553338000))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64324987412501) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 69823350956079) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575969)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 136617030286623793684693124)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933703852103) (leaf 48933703852101)))) (.fork (.fork (leaf 57730333810761) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 121509793849541)) (.fork (leaf 121509793849485) (.fork (leaf 130306960629957) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644899552838074382) (leaf 122609439695047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 51132995510293)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)) (.fork (leaf 134704470319253) (.fork (leaf 119311307415701) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122610110882003) (leaf 135804250415303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 70926084202577) (.fork (leaf 70926084186193) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 151125025727869210456785076)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775456441)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599003) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4342097) (leaf 4276563)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 4506033) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4473285)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4522497)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 12080341044) (leaf 14698315828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14228676692)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (leaf 37716295688)) (.fork (leaf 38924746820) (.fork (leaf 39595999320) (leaf 39730249820)))))) (.fork (.fork (.fork (.fork (leaf 39864483934) (leaf 39998783592)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809)))) (.fork (.fork (leaf 5210739) (leaf 5292669)) (.fork (leaf 5374599) (.fork (leaf 5456529) (leaf 5538459))))) (.fork (.fork (.fork (leaf 5620389) (leaf 46847615557)) (.fork (leaf 5800635) (.fork (leaf 5882565) (leaf 5964495)))) (.fork (.fork (leaf 6046425) (.fork (leaf 50337702479) (leaf 51143107153))) (.fork (leaf 51948511827) (.fork (leaf 6349397) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166b05d18210c18861f1306498972411321ea89854ca52417460d6b05998202c76512729840a85e5276530be9065487ca41a521e270413826142fb217110b688c4a612360d1b0f75837ac19b609db13504e8a6128a2a298f7e8dd22645308011ee482dc2785322090f314b0a610020b710bb5823ac14660d330485859ac12560ba304f687c741486169d12e48f726611209d106e8835c24b93080105b882b843dc21f270fd38259c3ece0da70f8c85b34104e17d90b8885b441236171b0f7587fac148e0c071500821b25e93164305984dd2614b2170b0f85828cc3c661eab0b35878ac1a06254985d18e5263e3a09ec94a4c798c3e3a1f831b2482f8a5c930b1106444d926128a1efd0681829643d562249851985c2a789309fd0b9a85c0a6893171705638379c142e1e17064b85a5c3dce1fe71f448ee2661122b898f31833cc2de61ef30519834cc3e661eab0b35824ac19d62a089f44c2bf45d132f0918444da2662120afd1d44c798c1ae617730479828cc1a661f330bb5836ac16d62d089844c2dc43e920b4905044bc263cc60cf30f79828cc3e661eab0b35833ac5a130d031a84c368c17461fc31484c7c4c17c5310986b98e9c411e639f10f9987c7416d60ba29504c2e8c13da22098f8e87e0c1a061efd05f1490262ee20963063d829ec3dd60deb0f4d8296c148e1ffb19208a80410da0bcd06e68322457820b129cf8c798c1ae617730479828cc1a661f330b1585dac1b560b6b04f68340c17461efd1278c7e0c17c538f18699824aa51e3166d1510877f444e13f718b368317466e13771869e824f43cbd3b7184f68290c17453371852e87e4a46e317fd069a8783411a5357186be826a43d3139718400824cc3fe6217192e082e027ce31f69067c4b9c612c60dcd05c987b5274e309ed0519858aa64e33d3104b5489c62fba08d29e38c368c58e30be9040582ccc1ad538719838879aa50e30a330b354c1c63c6617ca9038c258c10063a2097d8c2df43f2537b1869989ec63fe60de89dd8c5c6c64a21feb06e68f6c6180e0a6c96d8c7e2411a135b185368373476a139b184b187a6c2f361eeb060d82aec2ff60d4705d2829b418da0dcd16f04f2c62ee21e491af082e941b9a09bb05368306c140d3f318fca8bcc61b560d3306a549cc62f423b318b968252256630be90f8187fcc7a630d3306d54b4c67a220a4706a387bac1836091b0bcd8da827c6317711ac8890c43c1232911a1885fac67421f8f0bec8d94268630bcd13d0490c62ee209631e7089f44160a170505d789b8413dd27d18bb888b842fd608471d688ce8418c60c8f1a0887e1464a233910668831b410a236d18bfd89b4647020c889d68c5dc412c61f8f1a0887e1464a20cd10428832243d36179b0f758306c2ff60d4706368ed46165a0b1295a8c5dc412c60d9b0b5d8201c3c8e27a10644831b43c921f2d05d28b9462f260b129b28c30043f1e0bcd0bc28c24264a3177104b18246c2e361eeb0ff587a6c148e0c07064482c4c3e5a0c6c9bc8c7e544f230de90ba587ccc181533918bb88258c1aa6386105894d646180217710fa082f84184e16e70bec87f4c19a233a10bf582c6a552308c505894ca461802166d063285994179a0a6d16908335251230deb053d4c2464f420a6d0bf587fec180e0beb06f587fac10b6171b15084f44618021fd304528a804133e0a470f2382f343dd617eb048d87e6c17d62a118b688334417120ba1051082b026823177104b18db8414da0c6d06e68d78419121e9b0bcd87bac18360abb06a382e945bc31f5305894d7862ee209630f968792416260ba5052387bac157536e19f3085dc24dc30ba519d085fac2d7532e18bf58201a45c335610bb84f3862ee209630bec826943e1e0c8f0f4787e3c674217eb06cd8201c3c8e27a10644831b47ac30dcd16b0c7cb416253561858d8366c100e0cd106448592418d93e618bfd8301c140e1eeb0ff58306c3d36171b04dd8322419a20a4905d24e186148e0d470f758306c1236179b14d0833424f4308070f238ae8654020a6c99d0c59b4120e0847058e8d68618c616dd0b314e6863dd617da94d0c5924191131a18bf585cea43431771058d8366c6d433b01066849a8614320a989d50c200413421ea1043c48a86121a3ca18bfd87bac2bf534a18fe98265c3c7e0db51850c78b4414316cd10904fc863e721e430fb24dc8610020b71057085b8412a133218f318be0445821f029690ce70414f535218f1987c2c10b139218495834cc11d531218f4687ada42430da5150085eb46c430a471310c7bac2ff53a2184c985df254430b2d0efe834d244431ec30f2b4f0863cc60cf31460828cc2d7a1ebd12404c0862cda0d9d042e8598a5f832f8118e04df0613da081513c0878aa57830cc504a44cf061002340105b84f7067c021e7c96e0c7fa43c320be892e0c21a41bd139c186f587fea538316eb05604c7063cc626c10f5e8f30440820be29360c798c160617030b5e88b062da60be29e60c798c3d7a39409a60c2dc41192174905044a3063cc60cf30b7987bcc14660d330f9987aac12560ceb17c082f8c2da620410b818e50615fa09ec94a0c2864133131418f1685b342f593e418b96832225c831e2d06364d90618da0a6d1d20c5cb4179a0c889920c5dc42d9209c906444b10654020c6c9a20c2b0c1639244185b88798c17e217f105f1481062da60c7d0f814be0615a61efd0b8149e063c66164a9dc0c5b34156a0a6c99c0c78cc135523818f7587a6a7b0309ed05c082cac3e6617329cc0c28cc2cd60da298c0c791c54023e81858d8366c100e26818b6882b442ee20c6d05368592413120c889a40c7bac2dd524818f5582c0a71030bf9049e82fa261030ad90fcc4820615b21f9905628a4026e030d9b05688ec0610a20c889580c32241b220ac09180c59643f320afd0ff4827b414fa0c989480c29142d8a0c39059c4f8062db20b189700c29342cde0ddf041f8a806600209629900c200416e20dcf0be78d00617020a090499834cc2de5300186e985f4c1625) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe9060882f1419312fb586008200c177e2b65067f82bfc2dfe1eff04ff8e0d43e42353504af85b34131a29350fdf85efc4f4209a50aff85fac14da1dff05f587c1c3ff60c070560832f41bd61feb0488831fc14f6171b0bff8335411a20bff061a821fa6a6b0a4305d18e1c41ae929358b6682634426b0c0113d085fac17d60ac1048885b441236171b0f7587fac148e0c0715d04e0d6100232d50519830cc14160a4b05c087fa42d5239d495eac7dcc1666080b05f44f7562fe60be896eac2b442da2085117244e75617d21ff30605834cc3e660dab0ba589d124dab27a105fa8ab562fd609fa996ac2fcc3d560d030bcc837a269ab0beb05604935663ca20d51f4a8c1547ea920d58bb2884527eab080104f6858ac3c560d2b0595828cc3c660b330f9987a2c3d5617ab0b35836cc3e16168b0b998f1241b460ba305c085a442f821fc105b285d0c178a0b39161c8820260ab08010f36896541b821fc11dca49e562e860ba29dcac7b14178a2e7905198242c11563dc119f44965610020b810619828cc2cd63c949f4ac2004140221151f8a8f2542cd60a330f628b9e2792b389506d14b2563ee6349585998202c1bd138958f628b9e47cf20a3305f94fc5613da162b0f15828cc3c660d730fc5859ac18d61f6506d182e8c12ea0d71188ac26c42c45211584b182a741aca1e9d044e82e8c12be1e6b0b66878cc3d660d0b060887c642d1e17d90b8885b4412360d1b0b8d87bac1bd61feb0523829ec180e2a010f6a821b416fa3b5098f2c2004594a1e6d15b28839414021ec51f428de142e161f0b0519878cc2cd60a8b05d18590c107120e584008c11414660c3305258c99417012b65843e829f43e3a168f05d185f642e221e6b0b68878cc1a3617cb06f5835d414f6095f0b6687b5264cb3ba50bca82d2c2e960b330f99835ac18163f849832c7dcc11e60b330f998202c16d63f849dd2cf69412d60d3306d58ed127b4b0ba30bc18290c2d3a095f0b668aa943c660cb30f598342c454a35450b474aa9613563c491e5248a96178a17189e52c592c10292ca5925287b1450f124a58f628b092714b0b710f3187ffc140a16050f02824141a0a1727045385d5c14ee1e770f57829bc3cde0d6f05b7823bc19de0cf10f7885d8c19c6084f06e4887e4510a23c51612cb9e414661e4b0f558cfa4789209ed0f15878cc3e16164b1bbc85e52578b09310f1885d0a478b1e6d1bc289b146b8b166b04b5835ac14660d3305998292c5d8b0dab05a589d124d8b080105d185e0c1486169d043785b34508a0a3306198292c17022b450f198252c135627458bca8ed167892081495a2c32cc3d660d0b0b8c85c3c6a8b0a110bec85c44104216d105188246c1a36171b0f75837ac3fd60a470f7d8301c54021df505fa85fd410d9284585f982fa2608b0bf30b358fe1617462f858b4e82fa26f0b080105008fa142e16088b0519834cc3c96166b0bc5829ac2f2a0da31d508588a7d0b080113bc85e5412960b4b0f1982ccc14e61f7306b582e8c2c860a4317024a21610023605054e835943d3a176505d1859ac3cd60b6b0519878cc3e660c330b85829cc131608f305c085ce45c0b0b3111fc4d81610022e790519835cc3d161f8b0bd5859ac67d20ba304f6878ac16561e330f9987c2c2e6635f905c087d9412ea23f986b8822842d421f989afcc20042f821fc105b282ce42e8521f9843e8d6e45cf20a3305f98792c3d56166b1e248368c66f20afd1e608300c3c561e330f858592c3f2a3779840a89de610020aa104d087e6266f308011f3c827b46e921e2b0f19836cc3e16169110bcc328410b13e798fae837a25cf309b30b85858ac13da3cc1052c8216416d21f5d0b488368c64e23c48943ccbce41466170b0b158c2e413da3cc10bca8216416961f5d0599835ac1b4535b98f8e829f4193a0ba30b87879ac2fb217110f1985b441316091b068d85ce43dd60deb0f678336c13b6098514a04c2e613da3cc1046e821625e7308010f2587aac2cd63c4906d182e8c3e3a17950bae827b43c561e3306d98215418063749055085a424c7308011aac87e9410ca0ca7056b8a76258730bb9061c4d0e616ea1742921cc5b4417120d1b06f58216a40730be310ec85daa5fb31eeb048d4df66162627d986e6878b410d92bd9858882f3417121ed5062d87fac3cf525d994488346a73b33c490b484a76661120cf310ecc28cc3c961794976cc798c2be61f6b05f187a142d0a1ea8916ccb16419113cd9860085dc466b21eeb048d85b4415a20911042885e441912275985608366c56b317eb05f54cd6674b2177091acc5d2c3e660c0b05f44d566100235990be487f241b8e0d97172c4f966148a1622972cce9a414660bf30f744e9663d360a5b064485cb478b3085104a44b166179a0b889a2cc7b14169230890579878cc1b661f0b0b488c2026f330d0b0585878cc1a66094b062587d942f292d99843c8588a6b33080105b88a7a4523216e10f708289c2ece2c69057e8b2642cd60a330b85831a418b12c998f318368c17461f5d0fe1831642e161f0b0519878cc67d21f6b14844ac663cc60c330499828cc1a66166b19f4823ac6a1129198f318d0644c323ae90641822dc59d12619840082dc42eda201904e88295c5833368906b84d06610020b7106e88efa475d220199d34828cc2cd60da313f4c25745d113be98f318320c59d133e98f55859ac1a06095d06d14d7a617c6166b1cf4c28cc2ed529e98f3185af43d7a1e67069b8dba61a0626e996b487aaa75d32c6905138295c54d224e91674c2e8c69d32d690b35493a63f061f1d1eb44a3a63cc60c330499828cc1a661eab0b35823ac1a06336986d18314c17c53d699ab48b5a614663a689ab4c798c3d56166b06818368c61120c530f7982f8c3e660cea9d34c33cc61112a6984f68c9a612562269869985bcc61112c698fff8ae246d1220690533878dc61112069840082dc43cc60dc90f168b0a464520ce1057085b843dc20bc70f938259c2c023a2905f18c2a413da162b0519827cc1216) (ReplayFast.packedGroup 6 0x351d0519859ac17461f131d8e4e38e6c9235631a8e828cc13e60bf3048587aac2cd60899068182e8c663a0c431ac14d58e3cc61e6d1ba4827f46b460a330b3985c2c2ed61f9905f18a52417462f830f35825ac3c660d330539820ac15d61ecb06d587c0c67461fa906d84ee8e14da362105894ce8e1ae22da30f3a8fc725b471fff17514d68e3ffe16cb0f55859ac3e060ba3054e8ba8e4efa08b49b51cc22419e60af30b7987bcc14661e33069987ccc1ae60bf30f2585b2c3d56166b0f39824ac19d60da305d185e0c5a46096d1e144b48e100217710f318258c3ffe2f430b5e87c4c17c608530fe18be04104609ed059a824bc3f4a08650b5387b5c1b5e0c1f0f0f82c7c193e0d01044085e541b620def06b88363414620be90694834e464021ff9146182c4c148e0d470f758306c1a7617fb0bcd826e4114a0d851261c31b471870d2d06444a30e1b9a0b8513d08c68413712f43840087ffc1a061f0304fe8f3043f4a086516a1c5e54116935438596831b24a87177104b182d142e8a2143864482c4c2f363643860d8351a4c871eeb05234e90e10021fc904148371c3e0234591844827f46a420af29421c59f417c5304386d58810e1a6639709fc1cce041a152f838f3182e8c2cd61e6b0519878cc2ed60aeb0f4982f8a6b071ea905f44960e1a661ecb045a4a60e11ca16cd18014860e2dd60beb0f7585fac2ff61e4716204aa0e12d60d330f65836ac3e060d0304fe822d271070ba31d148d7a261070d330ff982fa27e071e3306354bc0e149a0867051b87bdc2cde0a1f06ef820fc173e1f8d047285b341802166d13d085fac17d61fbb048382b04163a0961044a8295278071f1d064e8feb2680726fd1bfe8e00e199217169401cbd241745300385fa89b542df6238119204dff619920a171dc44eff62cda08e50b6688484175a17fb040387bac2fd615fb0b0387eec3e1a0b1d0b6e831524dfb0cc905634ebf63ffe0ab5065a87e7a45fb1fff0b6f87ad4173d34fd8fff85b7c10ea0b9e947ec7ffc1b6a09b50fcf4fdf63ffe1ea7043a8299a4efb0b71146e8f5f43fe2080911ce4f5f648fa397d0400887741701397d840082f0458fa0a4b1cea4f9f615a22fd904bd4d9f63c96094b0519878cc14160d0b064c87fa258fb0a3314224d1f63f521622923ec200443ba0b810b6082d246b8a1e630fff8368c174617c30fc18290c3e3a169d171e82cd43e6a253d06b985dcc14660d330bb5836ac1a061efd159e82f8c149a0867051b87bdc2cde0a1f0b6f8377c107e095f0b8b837242d9a2edc959ec2dc43cc616050f028341419e22d5c929ec35c41a921ec505e287d245fba263c971ec21546c7b2f310f81498f616e21e63111e834147711223d8f318e0f414663a6906718b572707b08b30b598242c104222a505084bf763ffe0a4d0433828dc3dee166f050f85b7c1bbe083f04af85c5c1b6a16cd1c6e487761866389d0b194bb762d82304505198292c4f3a0da30be18e3741ae21f7305998b27271bb16b11fae4a3762e6a3c491798821527ebb0c010f16826344f4217eb05f582fec158217150f864b57610020c3304d985c2c1496086b05c089e741b460ba30f8e85a7440ba379d06b882dcc3c660cb30f598342c104217190508481763f32085904fe85a426f3b1fb90b1149e7612d60d6b069982ccc5d89239d840082dc4571230890b7087b8416021ec51ba4827f4693a294905d1859ac1ad60a3305998292c593b0b4b13944d2762ed61f6b1c4ec28cc3c661e4b0b2589ca27e3b1fff0598833342d0a1e929d8eccc7459323748998ec798c3dfa3cc11c9082f8a6a3b170b0b158f30414b1291d8f318c1b44c3a0c83057185b8c59d1261d85b88798c3ffe2ded05268378c15ee166f0b6f8277c1bbe083f0578827c416c608e3197a8372415fa2e4d1ef648fb614663d8c9ef6cb63460a92ded84008ebb43f920829053b87c046112345906798f1244ddb0a330f554ebb63cc624ed1976c278c53d122ed85b88798c3c0a0d05042c493b616e21e631d36858143c0a09050682833c43de2176306718b9e4510a0a3305f98792c3d56166b1e248368c66f20afd06018a5d46f821f949d36cfa2454d12a6d840082dc43d0209d106e882fc42fe20d37045b8b06260db0a9d0f4e8feb658e20ba297d6c2a74113a0ba3193887c0a575b080105b88798c3ffe34491c52898e4149a164d0f26825342f4e0867041b828dc15ee1ef70b378207c143e16df04ef8377c3fbe083f0578827c416c608e306a78372449aa0dbf053f859fc3cfe097f06bf82dfc2efe1f7f047f885d4629a39cd04f6858ac3c560d2b0519878cc16660d730f2587aac2cd60b8b0b25831ac2d1617951e248368c174608150f5087b142c460d711d5089736127208389ce6c2bf44a9a20cd06d1859ac12d60d6b0519834cc166609b30b85836ac16963c490bca85a4411ba30cd8f6285962419b175d0fae85e543c960d4b0519834cc3d8a09b30b85836ac73b2165892a6c2f9416d2294d93c885e52629b32f5057e8b6345c9b0b69164a889324c9b0da3066e859ac14661f2a9126cf6341466170b1dc6828c4409a284d85d18c136692a0d6a9026c5e0c12ea095f0b66826344da93b8d8400835c43d8a08a10b2c4f63617e60de896c6c2004691a0b810619828cc2d660d730fc5822ac2cd633e9060887d9417461e7d0f0c825d47419348d840085f041b821fc11d06835cc16e617730479828cc3c660d330f998282c1916098b0fd5836ac16d61fe906818368c174609190611830e46bf13a0d86b887b14178a2bf506d1859ac12d60a330699826cc2ce6170b06d58f1242d2216591dfac35a41b612bf5861187d741b6216730f39825cc14661e3306998242c3d56160b0f1582ecc11163c490b4888c0265eb080104f6858ac1a560b2b051982ccc3e660d730f4585eac2cd6168b0b998368c1746297505c085f041ae20bc51afc85ee4187129758400828047e2921758f3685c745f6a0a9d0f4e822742eca0ba30b35879ac14661e33050587acc1a16))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x397096bdc26841701357b986d8202a4af717231f384e5ee3e460c6294bdc59b4189a0a6d06368956c6cf70b3d0b9e82c7274f716c3058e4a9ee1802166d04b1828a42c5209290f5c85de4198621da983dc30cc6d360b809fddc33cc2de60a33069982fcc126633bb86f48200418d225c104f688c6c170139bb85ba87dd411260acc90ddc29f413d93ebb861e8ef6a5d771f330595827b24d771e630b15824ac14660d330f55823ac5f02284319904e2ee4b820be9185dc5ca4170120bb85d282aec3d761eeb0ff58f16c2e3616d0999dc21543f2a1703169dc22741aba09ec929dc5ecc10e60a330f9985dac17562bda971dc330c3f25363b8bf9878cc1a153a3b86f482f8c73d20bf2911dc9bb419e53c3b8b368258c1a461723058982c743c8e203b8bf58241a7fb70a7504864bf6e19761f230bbc49f6e56b627a09dedc58f413d92bdb976d87c0a67b7096313d0829b42fd617fb19d087bac19860a4705894876e1a460b129f6dcf58419112edb8f3182b4c458126db8bb5823ac14660d3305f98e5c42e520be89a6dc7bac12f61e349c6dc990c162528db8f16858d261b70b330fb94836e19121f9105684bd6e4ae6171a9badc5b444bb20cd49dadc2c4419a92b5b8bf587eea66b70b110b6848d6e6026164e9eadc24b416252d5b95ec8cd626ab735b106364956e12c6166305318364c42b70d5305894f96e14660d330bb5836ac17c6167d0f814c96e18360b06912dc966c15813c5b860085dc42dd61e9b1c2dc2b042c220c88982dc270c12fa1f929fcdc5dc41b361e5b13cdcecc419113b9b84b182e2410da08451da84f66e2f9a0b1296cdc3144149d359b869982c2a4b3717710b7582fac3dd617eb048d8dc025d370dcd05894da6e10021e630b85858ac13da3cc104de885e414b1349b8f3185af43d7a0d02944dc79b451d62ceb0bd787ffc5c3637fd0f288f00c55063d1a918dc2aa417d13d1b86d182e8c2d3a28450519826cc2e16086b1a3e881725c37080105008352460360d730479828cc3e66170b06c5821ac16d6241313754c06e75d60a430b218d7ac2d6224130b85828cc3c5a3af30b3585f0c1b4535eb86b882cc418e60a730519878cc1b16086b0f3589bae79d60da29d75c2e8c1ad60b3304058970279d7391316cc4b3ae7ed6089d17d687cd4510928eb859a8beb45ed63f6b9bc289df25ed71eb50bd74ddae16e21e630fff8c04c149a164d0f26825341a9a17a70433828dc15ee1ef70b378207c143e16df04ef8377c107e0af104f882d8c11c6300b14d582cd43e061eab06d5828cc1a66162b04b58368c174635ab054e8b8f475f935ab84f685d746a9622fc94d5c7ffc6c160afd04fe8952c7d9624ab04f6858ac146616cb0f5587c0c199208b49255c5c7468061e5106e48dc2c12be352b17e587c0c3d8a1eab06d5828cc1a66096b19e54d4ae3ffe2e2b04b5834cc3d960dab045a87c0a5c57080105d185a74508a0a33061982e042d822f029615c5dc417d621830bf585cb41b3627a104e6832225f971ec516e582e8c2d3a2c7d19e5c322c1b16086b1ae54b72e3ffe230a9ae5c368c174631150b218e44c10722d989f65cd52c3e6a234b1836820042f2a3d7d0f258252c16960a010f62828cc3c660b330b8587acc1ad60bc51f42830441746169d1b3e48d2e13da32f510ec858aa6a973f310f814952e68061e5106e48da2c7b16364b054a8beb26c97080106008d4d44efa095f0f9087a84134230650b66835c414621e2d04c68860c4f420ac10bf58279413f60bf50bc18a1327b17080104f6858ac3c560a330f1982fcc2c96081504d0837a26d1708011e85828043d4209a11a45827b447da162a9a45cdc2c5116306506b84a22e2fca0a4b0519831cc2cd628029b85cd4d45f5a1fff052182e8c4617258304b54f42e3fca0a4b0b25828cc3c660bf30b35878ac17462f851e604d82e1a061eab06d5828cc1a66162b0ff9825ac1b460ba31f3c8be1413d9300b9e018d64c15fa0d49040088ccc3e420a0105b48f1cc2d621ea1132685f0c4de60b350b81836ac1a660d4b0fca88bf24de728f31c014ebce1b1a0c150f86857ec3bf61eeb06f585fec2c8e2c409479c794472e60b9f16b989dcc523a294c93b9c30043c422b73856085bac3dd60a1b0bb04b5ce575a096514a6495ce3fd60c069cb9c363418021e2d060a87c34430615fb056087bac1ac20ae505dd8295278e708011c598becc1b46264d0b3582a841466170b18664bece2eba304d05d18b2541ae20cc9051888fb415660da105488d2cc596639cd0fff822d440861eca9b59c7ffc1b560bab069987ccc1a9609cb16a14b2ce12ca204c9a59cc10c2e0524b385e68eec271670b350b81836ac1a660d4b04b58368c1992175d0b8b87e5469f923339c018794465a639d31e198d8cc1b461f5d11f6826cc5a2630cc9b19c59ac1ad60a3305998282c10162dc09e19c20043d8a08590fae8368c2cd61e6b05b5828cc3c661f3306198342c195608f305c0835c4178a0bc10f608f70273a708010b8587c2c14661e3306b985eac2cd616331a29835c265a724530f628dd4c1b461f5d0611836c412e60d3305d98222c5a2616589ba9c7ffc2cd6096b05b5828cc1a661f3304d98282c2e160ccb0f65836ac11e61fe90b81834643c320a711d06822d45a261659046e85f5268a7385305d14914e3d8a28529c29caf14170128539dc98368c2cd60a330b3985c2c77ea08589dc9c7d741846085906d88222c1a6609729ac9c200413da162b0f15824ac1a560b2b0519878cc1a660b330f99835cc17e60bcb0bd5859ac3e160b8b06358782c2d16173306d182e8c6a260b8115e282fa411521fc11a1c4b44e13aa16909a89cf9645b8232129c89c25a42c45291386008291c3c8e1eeb0bf58246c17d616d11509c2444158132139209835c42c46096912e6821e2482708010b508228461013013840082dc43cc60d49066487b14178a1f4905a48e90c6d461681057085b843dc21e670b0082c046d1238e31971879b43e3a0c7d1c414cb8e3cc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd470f7585fac1836091b05f585e6c7a4d302f840082dc42dc21ee1052c4df3e18a20ad1048d87bac148e2ece91e7c2ca43cf93dcf8bfd8301c3dd61feb0f4d85c6c7a4d31cf847285b3411a93ecf8bfd829b25d9f09631b67c2c4c2ffa3a8e9d67c2cb42ffa09349967c2c6c66b636a69e67c798c6e9e0be30bb5823ac14660d330b35824ac584e0da29ba7c798c11fa0c5304f688e3c1b45234f845482e027a9f1e630b8585dac17c61efd04a282962629f0a6d063687b3476a12e4f86038f13c3fd617911527c5c6c15a1324f8f168263418d93c4f8bfd8301c3dd61feb0b8d82b442da208511e2d4fe3e3d122e270b684de3e2c0e1eeb0b834ee3e1802091105888896a471f28710b154f63e2ee20a470f238351c3dd617eb060d8246c17d6179b1b47c2b444c4e3b009d47c314412c60ad10f168246c2e361eeb0ff5825ec148e1f470603834d454020b13063687fd4118a08d29987c2dc43cc60905061c4b43e11e63a890f998257416d60da29887c7ffc1599210f84008798c596e2cf7065382b5c1a3e0d01044087db4104a0cc90fa482d2461120cf3057987bcc14661e330f99831cc1ae6166b0ef9833ac17460da31b7b8208c3f720be306218210c16620d709b7bcda8c2ed126f79a738346c77620deb05e682c44734d2cf7907b82e8c1ad60b33040587b64710120f7840082dc43db2327704e88374417a20d37133b8795c3ff20d570b34835c41ae608f3051987ccc6b6e0b6b1d0b499de18862eb705e282ce264ef3fb714db8a1dc48ee34779dc38c22248ef0d270ffc8789a50ef0c43159b8e20240ef0c15052a4fede2cd229b71ddb828cc676d3bb79adb8208c78e133b785f98e202476f0c6d05368b6de1a5a21fa9adbc798c2c56176b1f8b4a6de69360dab069987fcc71012eb78f3187a2c13160a330f19858ac2ed61e6b18ab4b2de10020b7117eb826041ba20bd1069b8f0dc3db229371c1b8f95c566f1e6305f98202c14660b330b1585dac1ad63156949bcca9c5cae1ee905f987fcc14660d3306c5858ac1b5633970b3c4f0de17460d6b05998202c7cad3837972b87ba4562e0bf31cf4891025faf08010f318b05c2d021e67106b87b643dd20bf30ff98202c14660d330599858ac2ed60dab06b582e8c1b46339717534cb5e1baa15fc916bc5dac11d60a330699859ac12560ba3188b8368a41af1e63172b87b643dd20bf30405828cc16660c8b0b1585dac1ad60c39178b8ca9c17c53157978b82f8a42af26210f4d4f95e3db21ee8972bc798c6b2e1ed90f7482fcc3fe6080b0519834cc1666162b0bb5836ac1ad6205785d18368c672e0be3062987f0c72920d0299cbc798c3e261f8316138340a6b2f092f0ffc8373a732f26970fd685fec3dd615fb06c382a8c3e19269784c6836341b3d2a9784b18291c3e8e29669e4bc831c1a5a21829a4bcfa0456b22b669c4bc5c6c64a21feb0f668f6c27e2f24f104f64bc5e17460da30b2187f0c13d92b178f228208c730229a69e8bc28cc3c662a1704c582a142c620b38988bc590c184609ec9f0bc20043f920dc706cb8b05a742f082306d14a85e16e20cf306c58fe1c14112c178f6c8b962682f09630b5d8791c54ce0ba4980bc78ec19760a390bbc4bf9e16260cc505d249f9e3cc60cf30f79828cc3e661eab0b35833ac66d217029cf3c971c19a129e799338798a63cf1e6305298794c5dcf0da3193885c0a4dcf3e4106364eb9e2ee239b1064487d14796233c69673cf71c18d934e7860082b442da20b9115094c39e4dda17029073c7c0c7f06171897b3c2b442da20c010bc88a84a56cf0c01056889b1c17220ac096b3c7d143f220ba51ae382b4252cf08d305894c59e3d36179b0f758306c2ff60d471d33cd56c12c52a678fc282c4a64cf1eab0b3587c0c3e260ba29a33c791c7b3627a09c33c3624174928678f3182fcc3fe6080b0519834cc1666176b06d5835ac2e063da78f8182e8c1b460c5314844e69e10b60b8894d3c798c1b16176b063c8ba9e10460be29b53c5dc416360d9b106d4aa9e130a0ba49953c310c624e272705d14b29e2cda09630bac82d64144a08c5047482c4c163a0dcd182d49c9e3cd63b278f198262a564f0c010b30831843eb13d27860085dc415a216d105c887e4470b531278afc8310c2d0a17389713c5c6c4ae60a6c9313c30041b6a0ad10b6885e442c220ac09613c257413d934279c13859aa484f1eab1c13c28cc404d282785f18e48413d9202786798d3027f8f0ad10bac8e684123527c7848885b544bb216d099e3c31b4174a3dc785038306c137535c78f5d8971e3fd6171a9ce3c28647d8d29c78b36829543dba1e549f63ceb1c18012ec785998db1e1ad60ba29363c78442da13ac7849082c84153132c78bb885bac17d61eeb0bf58246c1b3616d1068883222418f177104b182fac430617eb04968366c3c8e27a11ecd832225a8f0ac70bec8209a4a8f1ee70bec8215a528f0a170bec85c3a428f3ebb05f4894ec2e06264786f48327416ba09ec9923c2eec3f76087b0f7585fac3fd6160705238201c188e297a9fc3c7ac42c8a08789bc3c34f4172927878f9a837ba770f0cf30b79828cc1a660bf304958faec17d12587860085dc42dd61e9b0560832242d823a069b43c30cc126617330519834cc3e660bf30f55823ac16560be9176d8c21e13da0c9d0f814fc1e157616bb04dd87bac2fd60c1b0b038291c108e0a0714bd4d41e3d7a0b029283c59b410363407060d85cf4167a0b07058e4d81e3e5217189303c78cc17153a0785448cf02540f2d6905f94c81e6ff61e63054185a0c18f134078b7582fac43061eeb0bf585e1c3c8e255b13d04dfee47da0d8a93fdccfec2fce0dd90ff34cfee17b217d905874f7ee1b160b8b0519878cc17e61e2b1f5d837a243f70c8904968f66a5df7226904994dbee2d2e0bd906674ebee192e0bd90fa74cbee3c2e0bd905274f3ee60f60800967dc200416e216e10f7082b1c1a4e0bd9051387ea4148a0de918408adee44920bf299bdcf5ec46f732691f5d4f5ee44d2) (ReplayFast.packedGroup 6 0x17eb05238211c92430a632d108598aa2433b81204085fec2fd61eeb04238291c14c652210b31598862fd608070f238e99ab443166d04b18248c16463cbea910c59b412c60ac3046197086163a1e2305895308611862fb0ba10c59b4120e084705318598c16463440b410c258c8102324f0bf585fec108e1eeb05318598c148e77c184918230c162567c18bb8821b4179a0c8910d08214416aa0934a9e0c245c10ea0beea1e0d5704174a5dc18bb88258c108a0d891dd15570612c60abb04dd87bac18360a47050382c4c2f9a0a6cb0e0c20946112223b0b8157b062f6e08f70698822e2ed83096304e6829b42ff61ffb0f75837ac148e1747058982114118636df19d0573063c5a0b150486533064f0e1e16ba60cd19c12c554c1867985bcc14660d3305f9824cc9183092b3da05c3062ee20d9b041d832243e8a1f910bac5bd061036325b058e5dd063c76173b0b1c87ae28e831f4506445ed061bd24b4117375ad0616460b1ca5a0c20041bd2231b1a3f58d061b6a3d8ea1a0c5f243f921ee8aea0c258c1b6a2e4f1ec78dcbc5ca20a6ca2a0c2ad462cd79418f22829e2b2834941059c5a5063db27140a4a0c5a743e717141ab208269454025a411acf8375abc831ee712a382f644d760a56ab20c77e488821eb506eb9690694820c253920529063f8a0d70b920c35cc2ee61f730519834cc1666162b06d582d2c6ebd54418bb88a9fc12c54441bd8085f5cd9020d49204085fac184a5d813bc0827b42c560a3306b9835c2ef034b810f5b830143cae0ca915ea835c2d7030d15056052e06421e169d05d182dac3e6608f306b857606cd021eb706b8835cc3ee608f3051982ccc3e66162b040582dac7f0a09ecb0c0c5c74674217830f618795c195208b9109f82fa2cd030d7106b987dcc14660b330b158202c13da0be90b8e832a4444233a0b640c79741a920c252c408ec7c3d6e2d0f06b8562061ae20d731687828cc96021eb6b040c8afc2cc540818bb88258c1b3608070f2389e8418da1ecd04e68c9faf60337ff268056c062ee2630104b152c062ee2096306c598c06fa027e0110cf5f4062f861f231f1f8355a9a030c2506b8998041ae62d0f1d385e4063caa16550f0a82454163a16e505605840612c63d7f3f00c5fac1b3608070f2389e845b6e0c6cb300c35c41ae60b730bb987dcc14661e33069982ccc2c56176b0be5820ac19561fab06d58202c13da2edb06f482fa416ba0d03178f8c43c2eea23cf05a14bffe3e46219e9bffc5c741a9233ff1fbf835c267ff166d04b287a741aca0a9d06eb8d5fc163a1e15197f83154167a0be90f5b8202c3da62ec6997fc5dc417761fbb0f7585fac3d36080713d08c3fe18da0bcd1c614fdfe16e61f730f1982ccc2f96080b17c287dd246ff17eb1ebfc241c108e21be9abfc5dc412c61607048387bac2fd617fb06cd8791c4f420c6d153fc2f347db5327f96b08322244ff1f29053e8267258ff167d044c4d1fe14d20b80923fc798c3dc632ec943fc9ba46935307f86008941c7f7f096113df4befe1bd209311ddf49efe1ac20ac09ddfc20041402231b0fe085ca42ed20b5d06818887c3cf929bf85c0879a413d921bf8b3688afc60be16630b2a879542fba0a5d058e48afe6cf6166c9e5fc2c743e860b129a5fc24f43d3d24bf9bd8836aa717f08010f3187e9410ca1eaf040f8347c1bde0d9515f78792c1a960b4b0519834cc1666176b06d5835ac7b4d213f9d9385fca7c7f1669168f4b8fe173a0dc29b1fc7ce43d16098b0519878cc1866162b0bf98d0fe43be243f86f4879a417d20ca904f6480fe2f6a16d09fefc29745fbf179d0b314df7e182a090c93efc7c4417113bdf84da8225a57bf1e15058e4cf7e3cc60c8305418268a5bbf1e8b04c5828cc3c660c330bf98877e10020b81045482fa26dbf1f43181087e4a75bf166d0b918298c13ba08f89e6fcd6842cd92cdf86da8345a69bf08010654822a47b0128df84b187d4c2ea60d349fafc7b7412192f5f8f2c828626ebf333b0f8149d7e15ca0ac09dafc2244105a0b8899afc30542ca9235f84b187a6c2f361eeb060d85fec1a8e0c6d053682cb45ca12e5f8403829b26cbf0801042a87f0417d12a5f8b3685bac10361eeb060d85e1c160e367b05314a17e10ea3180982fc211c433e0b3d05314be7e13da0a231f81878aa773f080106e087f043cfa0c85058c4b67e7c3e1e629acfc7ad47b1e211e9ccfc21d42fd63e8098cfccb8418d9219f8b368241c108e0b1d053182e7418c52a9f8b36830543c5a0a550b2a831b42f3a17fb058e87bac2c0d209f8b0a82b027e3f0ce5052a4bc7e3cc60a930f8985dd2763f080506ab859a41bd2357b06b84b47e12f216c50b3c4947e3c5a27ee9c8fc94bc5c9e3a66988fcd07c17c5211f866487b9a7c3f361f06b18e7ba6c3f3cef10f74987e3d460ba30f7c8588a643f2e4f05364887e3cc61f130549823d2683f176b0475828cc1a661e4b0f55824ac66752fef972789f646f9d27ef86da8b93c18d92bef8f258352c14660d330bb5836ac5db617029cf7c27b4799e30e70b15487be3cc60be314f3828cc2c5635b704f682e8c64e220409e77c5dac11d60a33069987aac2cd6092b12a487c0a7edf1f130ba14bdbe18a616229bb7c21545a761f949db7c798c684e242705d187c0c2e061f130f8e8f33a72df1e630b7e833f417c6204104f64b9be2cd209ec9b37cd36c2ff5266f84968ba6a74df16cd04f2827d264df166d04b187a0c13060c629a37c258c3c460953057487d6260df091b0b8d87bac3fd61e9b060389b9a775f0c010bc883144738e0ac09ed7c5dc42d123f8e9ad7c258c545e2a911b974a6be2ee20963048d85c6c3dd61feb0f4d8291c3d762fe7064448abe5d36086c9e57c258c2e3632510ff585e4c7b6128af8b7587a6c560120af8fd2821941b292f2f9d3887aaa6e5f2d6705d2882ec3d760b910ff58a93a7a5f17fb1a408f73a6a5f39c10ba3494be148e0d470f758306c123617fb0bcd89a026c5f2f171317c28f4107a09ec9517c291c3c8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9d05f482fcc3fe6080b05da828cc1a660b330bb58f53c3f660dab06b582f8c144e37210b8183764158e0c5306e485c4413460c510573833443fa651898b8d8eec483131feb05e68f6c2bd1379090f3685c74e14208273e8482234d112089d064e82fa417e61ff30605828cc1a661f330525858ac2ed60dab0ba585c0c172a396f040a5a2263e06253b06d58dc841a660ac70ff98372417d20ca90fda85c443c4e6b09258487f4c83e16b098602907c296131e8d1f1882a3415ce1ec306d35f426aa121f03171e836ac3d3a3082aa84c2274193a2359042a5e426ef620827330482234ba625109bf048357416ba3790bf04c5c0c57de0dab0fca834cc11ba27b0b304c798cace25cf13d7885c0c57de1eab04d5836ac17560a330f19834cc3e660c8b0b1585dac2be6098b042587fcc10e65b2106f482fa46e420a270bd4823742cd21ea905638b51c172a1f9519878349c3c720dc906a2836d418a261f132f88214c17c62ed904b88fc82cbe334170bf582fac3c760cbb051c9fbc4151a0da6b0f8c201483e31e8d05735fbc6180243c12ea082de4712e17a106688784415817af186ae82d741bd217f30605878cc3e66084b0ba595242b9e309ed0b15824ac1a560a33069982ccc1ae609f305f987a2c3f161e4b0f55823ac2d160de905f487c0c2e066d710f5459dc63f6a171106cc87b6c13b61eeb06f587a6c148e1ffb3eb8c29b4bae3544106365b5c63cc65e710fca82154b2e20be30b7e8df02b2e31e630b4987c4c3eca0d310f9c929041b720c38af38c2a343eca0b9504ea8df02ace31fd30573961c43e061703393887a345b3d72718f3182d7411fa095d06f482fcc10160a33059985dac1ad60be30f898268ab0e31eab06d5828cc1a66162b0ff98352c13da0de9046e87a343f2977b18b0c9dcc4c5620d2504d28a8042c8e094706f587fac3fb616db060c9bac43d560dab05d5828cc1a661f330b1587fcc10e65b2106f48dc84144e17a9056397ac618a20958b758c7c0c2e0672e10b3e87df4663a09ed0513858ac1ab20a330bd48f632c5631e632698992c4b9631f030b819cb842cfa16531413592c63ffe1eab06d5828cc1a660ccb0615858ac3fe609ed06f48237416ba0bd505165dcc6111a7d310f55836ac14660d330b1587fcc1a9609ed06f4823743f297d31b970974c65b3e6d3185c682b9a9a637f612e18964c43e4e09670fb399742b26363913f18944c4d6224e30a898c220c15de0cbf31a85f8c63eae0b37065b915429c63765139189cb84140a08a70f3b826bc16de0cef26c85c8c6100209ed0b1582cac8c2260a0ae18c20042ee209630fff82d342e9a08cd0fd3830dc14de1edf061f9ac443e0617033970821f42cfa331d04f68da1c2c561e2b0519878cc17e61e4b0ef9837a4c122176904d082e54156a096505d68b48411a965d1840082dc43cc66351064087fc42ece1601058097d443e0617033970859f4663a09ed0b15878ac12560d2b0519878cc1a660b3305f98792c3be60b8b0b25823ac2d160de905f482f8c2ed20b290b7e8314c3ca60839053c879c4102a1f94afa8c7aac13560dab0519878cc1a66162b042587fcc1a9609ed06f482374a92163518fff98e448aa24d51059f945429aa3515104738583c153e4d90a2a8c7ffc138e0b970b6b878dc1a924c10a8a8dac443e061703043e859f43efa46513b28c7ffc3cde6d90b328c5fac197546518400830042ee26b9106f082f842fc21fe104539cb84663a368704f68589c2c561e2b0519878cc17e61e4b0ef9837a4c12217a9059385da41a8a09a1046c82e54156a17db04b287bac18f60ad4b5c8d4e449b221e7736c854e46135e6d90b1c8c7b4411ae0ab735889b646e5c22a68a6c8c798c1a924c11378885b8c2eda1f631503837a417d21729040096a442e064e91177d82e029d23080104d09924414661f8b0f2595242b52308010f55826ac1b560a330f19834cc1866084b06a582e0413425491b60887e52c9231f4b066582aac12aa42a0b448c2ca4190a0be9109f85ce2c123080106f482fa414d230bab788dac443e06170339889828413da376f05ae89e42d6231eab3ed08e9c2e6230b710f3185c0c9c221e5d397082d7412ba1e0504828f7ec18f20ab50b1794444100a1e8d0f77544463d1a0a8d0f77821bc5ffe17eb204053846100209ed0b1582cac8c230a330f9982fcc3f161e4b0b99837a417d2172905c082684d82343a105ca5304610020b710f318374417a20bf1045b878042e025de10b15878ac125626bb0519878cc1a660bf30f55877cc171608eb06f487c0c2e0672e10b3e85da448820c533ca05778613da1e5d397087aac13560dab0519878cc1a660d8b042587fcc1a960de905f4859a411ba0b2906ab87e54172a1e570ffc87d94156a0c8d2d8087adae5c31e630f8185c0c2cfa0b5d047e8e8ead9c3166d0f4682a343d7e08df17ff9d0843e463cdf04ee9c3863d863016a870c33242d2d60e18b66878b417597f6185b88798c3ffe0a4d06a68378c2f4e0867041b828dc3dee166f050f85b7c1bbe1fdf041f827c416c608e334d096c8413da0d4f3ed087c0c2e061f7d05ae833f41aba0de9055a82fcc2fe61ff30605828cc3c660d330f99826cc14160d0b0425832ac3f66174b040c8ddbc172a546106e48e00aa8c3357f172085fec3ff61eeb06f585bac19b617db052385d1c183243a1040083004140216c11dcf8370413220ac10be78254414a2171705ec8b29a87430a8d0fb25f68610021eab06d5828cc1a660c330ff9837a417d21e69185d5a6861002162b0f1582cac14661e330f9982fcc11561eab056585aac2e660de905f487c0c2e060b5d215082e042e521e7ca150c2004194209a104348cb5a99430ab51abf94482a9431ff3118d8e5c2894317d905ec85a3c1a9e48a1ad909c28614fa1f291598582861002162b0595828cc3e660bf30f2585ccc1bd21f951b2f8b5eab6433cc104f685c0c18d224bea990c5dc41b6a4321863682cb42e5a74c10644534863c5a0c6d0bfd8201c3dd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e550b2a82b94413d41b9be5c8f73c69ce6d391e5753ae6180279010b3655ae63efa1758b35cc37a414d221debd5cc30cc2e660a330f9982fcc3d560b2b184382fa2f97334e7137b8f6bc77614cb9bc0c87ffcb6426b110f15824ac2e061e330699827f4145608cb0b1682554d3415f399bb58353ade736c59184453ce614aa0ce52b9cc2c742dba5538a39cdace43f1d7b3986648265ab6730cc9054b5ace64d7626db176d92282a6730b1104888ac0286730ad1053082b02ba730ae5103b5b4e6179a0a6ca69cc37ac3bf655398f168df7aca730bf9229ccd30419e616f30f79828cc1a661f3305f987aac12560ceb271c5b8e62d7a3506a71ccbb6c2e0646390f81598e62fd64a38a31cc991c770d7a3984038791c54023a66a51cc791c9fb172398600859b42caa1e550b0a8285419ca6f4105605d0e691b25d5915008291c3c8e1eeb0bf582eec120e5658a81cc295417761fbb0f7585fac148e4fd9950095162efb316f31e108e3c44c5d47d98f81997643cc55bd98b7582fac3dd617eb0bfd8366c6c8143d99d20831b2fbb3097b06bd87bac1bd617fb0b238e99acbb342d91421517662df209f905938249ccc4271d98b368241c108e305f115f85c8c74f61662a76cd988489b176d98bf587eec19f60bfb22ac5eb662fb61fdb0f75837ac2ff6099b0b239f5c285b317030f81823f443756cd98bf5933662ee20d9b04038c3fc14d944d98fdd8f5faf1b32b5b0403563662ee23247308052366176a357f2a2c975642fd61fbb2b2c57d6612c6166305318230c42b557598f7287bd2ceb316cd047287bd2f6b3096305e98274c16254b598f6a90d6418f62643150050d6614da2d210f6a5756617d621830bf58366c3c8e544113d051566fcb27959853a925642cd969598510832c292b30c150f1683154121a0ce535a05f96611ca0c15062a5b96614660aab0afe5d96611ca2076ab2cc30042cda1e550b2a8339415ca6b81058e5c966122a0ac0a92cc5fac3c3642598600823842f021f60b62cc33cc4fce0a3314f3551661b3608070f23975c44f41585985238351c3dd60c1b0bfd85e6c4985405986da8c87aff3332473ecc57e663f521e78b7ccc5fe43c7a38bebbccc34f46c7a3786b3cccfefc180147998bf59d082f73308071aa194e62d73317eb04839ce66457e4d20a9ccdd30456a1639999238c1fcfb333d7f2eccc5facdb330d9b214c53666137e326f0f4b8e67c108d459984548d1faf333087528345666686820800b4ccc20042f923e16b8ccc3014100a17b7043b87b6413d26e9985f98f45c2fe576998b7582fac3dd617eb0bfd8366ca6416a998400830cc2c565498a94ccf9f43c69629993218246a8533080729905f2663c5a0d0cae4cc7b3411860bf4a64cc248c125a090caa4cc27b417ca0b80a24cdac642c6978998b368258c13060d83066f878b4171a22a119275fc662ee20963058285c142c2e09ef05d2878b4171a0db516735ac664c42097aa58ccd30419e616f30519834cc3c961eab04958dd7a9a331ed33e84944245b3d6519be8494424c14209ecac8cc200416e21fff064082a042d020ce10b7087b8413c21ff10f6382f1c3e4e0aa70fd38299c12ce1f670b0082c0411e216f10f6c91062b83317112a0c5b066125a08c53a0cc248c11a55419862883342c83363411500510663bf26818bc0cc29f43e5220e6b40cd6ba419a61ed3176d82b9c2ed608eb0519834cc2f660bf30fc58792c1256372106f482fa4158e0d2906e4927a413da0c69046e859a4144e0d2705ec820141b6a69e92a4887a9ad3d30c4d2834527a63e521e9d06548209c5a8e1e2704c2830143f6a1711392482234189a08550f5356ba6bd121ea720d48dc84158e0dc91fbe94da43cda70a104138b51c89d2088d3c64513a61b1a7f69150087f4cd9920ae705138d87c63ce2a28bfb4d81243e060dab069987fcc12d60be9065485a743c4e0ba3057383014a0d15369bb949eea4ff52596905f9910a450ce0a33041382b9c2c560c4d2654565a618020de905f485ea4d0d20ae70626941a42c4a0c0504028789c1a4e0b290fd4859a4104e0a2704f6858ac14661eab0b8187df418a21f590bed87f6c3dd60deb048d827ac7f7e3496b434cb67c16ba1f5d1773541a660fe324711bf8fa02ff532a010fe99b32415ce0a2716cf8a19c18d20de8bdd4c2234a392087d3d548229454020a4704a39b3243dd61feb051387b6c2db65b21135d828642c560827051985a6417e60d2905f4506a62f661fb30439828cc1a661f330b1587fcc17562146bd54c79447efa77293d9482c94e15208273654828cc17e668a8b654c58ac99535b2105139b32418a217111d33962a65eb60cd0b454c2fa41a526770b854c59f488520de905f482ca448ee4e290b348bcbaee532d4705ec8289c4d765b20bd94c798c12c660290413859f488520de905f482ca43c4e4e290f55828cc2c56176b1ea7827b417c60a270b348214cd9920d27058983514170a43c11d73538a63cc6170339708cc7413da1e2b0495834ac3c660d330599877cc171608eb0b4585da417c608390629879c4f281442985f987fcc14660d330b15836ace5c209ecb014c5c448b9272491a08834a4179a0be9053682fcc3ff60c070503828cc1bd61feb060d858ac13b6171b04dd96c8413320cd105d287964144d45c9860085e143f0a22e1192885faca29151c9860087c0c4a761eab1b90828cc158e162b06e48fdf4b6420a2705ec9b32454023a670bfd8f4bc3dd60d6104b08a702d9930c010f238a8bc2fd60d6104b08d352f1930c0138508209cc0921f03129d87aac13560dab1b90828cc3c660d3305638b51c2ed6082b057587fcc12d60dc91fbe82fa41a520ca90b4e8789c130a17112f249c92454020a470f2387bac2fd6091b28a4c2fac19a216d105d089efabc931e630fff891dc180a0ae704d18208c2d1a0be3066682f143d2572499a0882f3414da17fb0ffd8301c140e1eeb06f587fac18360cdb04ed85c6c13760a9906688bd7c174960498f31831f43e3a) (ReplayFast.packedGroup 6 0xba3127489fa413d97a9584009ca543f4a086514ec5ca56184a75793e4a90a5617b27d04be4ad0c145c9e634127bc85b3caff2337ab24ac200416e2098104e8837443d6e0c252520835cc11e62d0f051987ccc2c560b6b1db855c5612620b6505ba51c56100269c505c056c5619b617db3fdc52c5615761ebb0f7587fac19b617db0b8d96512da2b3f7104be87b52ea2b2b7306005545619d21778b28ac256473424614bc8ac3054b829591584d28a804c5320cd0b88ac78b4faf20c15224c504562d360bfb0f16954e41a1a5c150f918214418e146158bb88246c157617fb066882e9414da0c6d04c488d7c7c815c158f168d9bcfaf14c15860a83432e82b6799269c827aac82b16150f9e85952f02b3013056756056182a1e34b40ac8afcacb14815beb28c73ae02b16cd053685fec100e1eeb0bf585bace4c94fe58b368258ca3ca0d1d0f418360c93ca79e51937936643f0e0bd90bec837ac159e178f0f7d89b6cceb22edb38728337af3cb08050b579a796a9823088a4f2d9e64d9b20beaa8f2c30042cda5d591abf9eb64b1ca16290f1491394f5ca48e5067b5eb962ee216cd0472829b42ff61eeb0f4d8c9a4acca0bb7062894214e40a095904248322289cb17d926d2836dab1cb6799115f9d0e291cb0c253872cc9a4acca5964b072c2c44652140e58f9e83152fecb30130f2757d96cf326340b7b2c30042ee21fd1061885adceaca1fd6bdb2c30042cda16473664837ac2c521e290fed97ac2facb0a7b1ce0829b2dacb0bd91a735359660260b4ebab2c5b343f1a08e504fa8ab544f4159659844833cc15e63b872a60828cc3c660bf305e5822ac3d561df317df559967f763088b332c2b7cf8ca094ebd32c7e34a8b25d590bf59c996cf3252658fdd9d962c4cb0d0f05db9f1963da63012ae32c7ffc3fe6258314335d19618a25cc4aa32c30042ee20de105f0859042ec208d0a432c24d43c6a1f150ffe5819618021771265082b042f2263a52dd2834d42e5a0b2d3b6083222b74b0c010f308218466b20b11046858e962cda0963040182b74998a219ea6d2c5ca468ed75a584f78c04c189d65a5860085dc412c66ea53d528378417c21f0905b38339c19a2629905895ba962c3e1f1f0b4f8267ceaf245250ff75ea961802177104b198294da4a0b4d0ba6823342c6e09f70f1f9d5e41abe098d0bd685fec3dd616eb04bd82b042f2217150f1a582961802166d04b187874177a17bd0f9b85afceaf21f5f0b66826343c5a17ad0bfd87bac2dd6097b056085e4412696d25bc9285adc136e75790feb914962d9a6424bc92d8494eaf25125067b8337ccf8951258b669d092c24b0c010bb88258c1a1e09bf3d8282c4c148e16470f238351c3dd60deb0bf58306c1236165b05f585e6c158217910bd09e712e84b78250f0799096131a1e2d10905e0961802166d04b199f1413060d8304c6878b42f5a17fb172787bac2dd615fb2c6259f161802177104b182c4cc2f20a470b238351cc6820ac10f75837ac183617910bd08246c2cb6179b3ce2c33441622279ab4e2cc22419e616f30519834cc17e61e4b049596b12dd8b16cd246253b162d9a084d202c8ee04ac8a7e453ac256b161002231b05f4837a413da1fc1046e85e52f98b17110bbe57316fbb21e2d0f1a5331612a61ffcba62c314412b20cd1051282c4475cd58c5856085e84161948c584018213414da08070bf587c1c108e08bd043153d169bf20cdebba2c5dc414da316721ec51d162ee209630b7582fac3dd617eb048d8366c15b61e4706689706416220c1906449c3042e5a17fd11575651619a209590b8883062e28b1f0d069a8254c1bba1ffcbf22c30042f220851056089dcc90095645860085dc42cda08030b6682134bab2357f05368c59cfbb20ac10bfd8301c2f2217a1043087bac3fd60a870b8d8334416220c8919ac85cb42c4a0cc5069a9448415ba1ffcbbc2c5dc414da21350bfd8301c3dd61feb0f4d85c6ca70b0ad10b68836445c917d85860c832243e8a0958a6c2c2c44b3097585860085feca10a1eeb0bd08a702b30b0c010bb885cb4165a7e85064487e844eb17e858bb8859b412c617110588832243d36099b06cd82e6c2f361eeb06f585fac3fd60c1b063d87f6c120e16db06a38306416260b59041a82ff4163a1ee53842c25f411a950858bb885fec180e1eeb0ff587a6c2e360cd10588832243e8a3358bd82c258c3fa60dd30be98343c137e3d8f058950c169a0a7d058b6797416611232691fdd53416aff20c0105a487d2467821f21297c878b44ee60911058882b042dd609eb05f597564900a1eeb06f585fac3e8a17fb0b2d835ecb2f2086cb902c2c44179a0cd1048d8346c2e361eeb06f587fac2fb60a7b060382d6476b608350436520162ee216eb05f587bac2fd6091b063d85fec1b3663f9064455fe63e923089067985bcc14660d3305e587f2c1b9646f8b1fcc2c44179a3b5b0668830d410d94df9840087d2461120cf30b79828cc1a660bf30f2582f2c3f96093306e5824ac8df20b8106f4879a4134272f904f651be63cc61fff049882d9418ea39bab97cc35942f2952f98bb88258c18a20cd1048d85c6c3dd61feb0f4d825ec148e1f470603878b410da70f985e68373419120b130fa288dc466b16f798f6c91de29ef309630f16821b41b9a36cea3bcc309448fd7b7984008226413821718a5bcc5b4415a217911dc758de63dd617fb3ebcc2e345c815d798bb88258c171a23b6babccb3a410860a431e678ba2454d1597990d08214416aa09490406878d2c2f309630b75827ac17d65d590f75837ac2fd6091b0fcd831ec2ff60d7b06cd8791c540264790f1699f0410da0dcd058985ff46026094eb23cc5b3410da17710b968322416220cd11dcd830d42dea3b5abfdcc306412b15fb984e68f902df730a452fcc53ee618661733051987ccc17e60b2b05f4837a419522e6eb9dcc5e6c62ce0c1b06a38a802fb730c850594832e2db735d5933cc536e62ee2096306cd8201c64820b4d0ba682eb2d3730c511fe3526e61802))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177131a097ce418a20cd1048882c4415820c890bd082522cf5b0b710f31988b42c9a094d041b87bdc2cde0a1f06ef820fc86ea5d59251c8d5fc2fd60dbb04fd8211cee8a73b93eec85fec3ff60c070f75837ac3fd60cdb05438291c3e8e085b04ed829ec190e171b060085dc4fc5a5cf524fa8353c14326a2d3ae68257c9a5a772d056082444144216210f108334410a20c8905e69263486b20b892796c2c949299772d840087c842f220b81066895c542e2217cb0b47878cc2e523dd4a196c300412220a21162c8db829a5b0c330b99828cc3e660bf305e582cac17d20de90634827b41aca169d06ba5f8b63c4a1725065282f642fb20d4f35169cb34929a61cd39165a8b62c7e1ed31bb55c8b618026b4d0bb8588b68c1a402d05cb87d5c2dae437536fa5d0b617b2391eaa16c5dac11d60a33069982fcc3c96092b2d628e5c2a05b5bd90bb8580b664de09bea016def3413de69c52be682f64fe1a0c4eabe6dfc64100a69e50f175ef36b21a43752ae65af361bd20be912e0831a4d8e963cd85cc9d7343c4a1725065285f64e59975cdac46973d2ab9b5f8d0f1285c94194a0bd90bec9f334176e69c53f865873612c61f510ba89eb3486b20dcd2a2082c4c51e2092310cf5eb361802166d0f108ff7c1bc972cd8b6698194999a09113c265f336d38a7f8d28a691332999b326f24a69819412225d4ca266c30042ee27d05266c9f5e42fd617fb0ffd8301c17d608470f75837ac3fd6326f0f4d91d3610b60c870b8d9ad36929a5d4d048882c4415820c890bd88cd62ba9b0c010bb88234410a21791064482b04179a0b890b9092d62929b302110388ce82a29b0c010b3685d4499b21e2d0bf5831b4120e08470bfd87bac12f60a873e828c9bc9a4263a5069a82c542e2a0b1d10cf9d4544ee630210f06828845ab5784d86008c9bcc0ca1e21051090d646006302110385fe36fe1a08ceafc6c59b4a71a1e1d0b5f973d4d38a30890b79834cc72e208cf24fa9f5e2a71b0c0138c68783c18820941251c9cee4ee8a17eb06038786c3fd6171b0bb09f3d2931b1785054c5c6362cda09632e7a99a343d06098306f682074137e6ec527a259a369472357f39dc9dd142fd617fb0ffd8301c93ea09fb0f75837ac3fd60a47042d829ec190e171b34e29a232b11b16cd2f865a236a11a4df93f868253aa11b16cd2f8685b3cfe1b78f52b3257c36180217710b368200cac8a091104f28288486b20cd1066a8c00cb932085d0428830d4146a5221154b85df419120a251daf514362da224b33bc2564361802166d0532859943e3e169f21ba9f836c1ca177139dc9f764191208510b96878d28c1b0c010b3685a8c3da65f7538fa90dd4a81a0a650b3285b5c3e3e169f3a3288d6aa81b0c010b36977d42c521e2905cb8203c3c1e62653d6c9d5e417b20cf7192783144180e09590ff5858942e3674c4adfac7b5410ba2070a5fadd5e4ccc973f58bfd8301c3dd61feb0b8d9f352bbeb6e9536fac200416e209d106e882f442fa20b37065b87dc4888149f586289af52e3eb0801060087d5c12ee0baf34e29d694eaf20b8105ec8314418de324f0f9085fec180e1eeb0ff585bac2e3640f4be7acb7542ee15cf58bb89016496f227ef05e68246c2e5a26d0bc7ac20042c560b2b051987ccc17e6173310b8503d615827f75848883342beeb77750b998ac645d757775861985ccc14661f330f55859ac16560da305d18ce5c3e3a28e8a1bac2dc43cc654750604828142c0a1e050482834142e4e1757046b829dc3cee1eaf04d7829bc1ade0b6f0477833bc19e21ef10bb18338c2f5e0b8d0f7787b4cc4ea0bd93e3a589d6109e289b2e3a5f1d6de6a2feeae3ac93b459496c75840085ca43e523d80aa3ad11d415ee6998a23ad21d4d0ea0b8d055f5a1d63da6247ea43ac200416e259d5064085a0415c216e10f70820243d8e0bc70f9382a9c3f4e09670bb387d9cad6a0bd916a38289cd36a0be906f487ca418d209ed0495834cc11d62edb32ea5a6d617e617f30519878cc7a9e0d0b0f428b1fabd6b0c85059482fa46c760b18ab5ade754dbaa6f352aea5ead6180217710bfd8301c3dd61feb0f4d825ec2e360cd1048882c44ea2a0c89043085e842e5a0d3519ac87df4188a0b4518178349c2e161fa911f65bcd62ee20c5135ea90cd43dd61e9b04bd8291c3e8e43d5043685cb45c9252f8a19ac30042ee2091b063d82d1c19a20911058885c44ea2a08610fd0958d42c8e094706a3837ac3fd60c1b0fed85b6c2f367d84ab1ac5dc42cda0963201a821b4165a172d05898322413360d9b05cd837ac2fd61feb0fed8241c2db60c1905ac82564106a0bfd051282c747ee27084a01ac258c2d5a0dcd05aa82c4c3c6a08c50bfe87dec3eb20c1b051d5af56180e75850ff5824442e360cd0a1eac5dc412c616ad387c5b7565c9e634127bc95756144e65d585c69175660260ae6bceac7b4cda6159d58f3197b5415c608b720ea82e343d7d41d58f699fb5669d233deaf6ac2e3489aa0def05cf8375c3cbe1ed3256a5eb5619a20c213a8a5ab5617b27f64a56ac263485a972d58588836143e622438a16add5e41b3d7cd5856885b4412220b1106008a2bc2ee164d584a382c4a89ab0c010bb894554149a0837051b87bdc2cde0a1f06ef820fc2c7e1ed32f9c82f6418a252f9048882c443c5a715523a2821b415820b550b8a94a643c6a17a106bd85dec1bd61feb04cd8256c19121f4504a45c556eb0a2e4ea8aadf154acaa4e55232a82ddc1b5e6454a72ac2e5c3eae6454ab2ac343c13de6454a32ac7b4ceaf27b9504c687fbc3fae0cdf067b831bc87297c55859b82c7c2d7e1ed33abc826343ebd6455ac2a99254131a17d6ac2adfe542f4a1ed7060f8327c131a7a950bf75fe56184a5b953abc9ee54131a1fef0feb8337c87297b9584c68357ab72b099f04db826fc3c7e098d394a82b7a872b1ed318099c654ab2a0bd904c699992ab2b0c0130bc826348e2a094f0f908a84ca5f1719586198ac6414662a690b35893a417456e9599348d3a41b46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd791a375330e3ffe58c30f9f87b4c89871fff3c61dba543e7d58c38fff9a30e100a48c3b4f2822bae1870cad04a45430e2ee21ec9056483222fe87177105f58cb1c2fd616091b5355d0e1b920db53aa151d0e629e0962bda1c5dc4148e0d470f758306c2ff6179b063697ee414d95d438bb882c6c1b36368ebaa1c77e480855543b1bc85baaca8717eb22a1c201cfaf17943a8a18291ab2870c010bd09b90ccca23f9aa8a1c7bac2ff67744a0a1c373410da352f182d5b90e180217a10fd0833e2ac874a392eac9cee4fbb277450bf585fec3ff60c0706dd8211c3dd60deb0ff582a1c148e1f47042d8321c2e3666dcac21c7c8cb9822ffea421c30042cda0a650b329f8328087080105b89aff419020ce1057085b843dc21ff1040487b1c178e1f27055387e9c12ce1f672c8c87b649306547506d6826b41a4a08a506e985f4cd03a7bfca4c1c30042ee24a392eac9cee42fd60dbb04239020c19a60d250452826943fa60dd30be98a804f7fa0ae705238591c60261eeb06f5933b4144e091b0b2d82f343d5a0c51064483344129209110bd082b02810777453eec85fec3ff60c070f75837ac3fd60cdb05438291c3e8e085b04ed8321c2e367e0304e285f145db60a030b0185dac3ed60a330f198242c3e160899052c8b51c723e49f505135f80e180217712a019cfd493ea0a27050c91754f56a0d5105d08214415820c890f10828842c420bcd24c682e249e5a4b58aa01c30042ee21e250b928329417b217d905138b3ec8baa494d396698734ba9a0911058882b0419120bb119ac5eff6134a771d15005aff618021771387e9eef43da20d0905848235c146e1f370b5b821043c8241fd066983494134a1fd306e985f4c3db265a4a0fed8bf42e220c570b6c90dd4b9fa7a390bf58786c2ec269c53f868595c18a2497d056858bf6f1fa4cfd066c973f617b258fd0b2b533f6f47217eb0f0d85d8492fa16d0bc7ec7b6486e958fdb4e28cdead1fb0c5124be83342e1fb0c010bb885d043e820de105f087f842e121f0904e38229c10ce0b6706739645498fa0cd9065282f642fb216272a168bb6cd8fa0b8d3d1c85fac1b7608472f3e8234492fb091b0b8d87bac3fd60a4706038e99abcfb727d06f587fec74ce3b8105239eb343dd60c7b04439253415a9727d853d8321c929a16d5056a85b34f5996c7d980985b9a98fb096306688246c2e361eeb0ff5825ec148e0c071bec87b6474ce3acf05968589c10da542d0b668bb6c171a4bf50b735eef63db24bbcaddedbcd4ee896bbd9b1782f8a977b0c010bb88258ca67a0a4d05a685d34119a0d13061b827dc14de161f0bef85f8c102640bd043685fec3ff60c070f75837ac3fd616eb04bd82a1c14f60c870b8d9b2f4a93a69c53f8682d3c18a21e3506688218454256cbd8b368200c17b217d9345e833542daa0c5d0bbe5a2f618020803048882d4490ca0ac0a05ec334c1a4a09a50fe9878fc8e7a17ad3abc9ee528e7b0c070ff585c6c9aca65a506289fdd2a67b0c0105b885dc43cc6679d0604828142c0a1e050482834142eae1e7704d782dbc19de0cf10f7885d8c19c65a5d381e8334c1a4a09a50fe98a8043dde0a470b238791c1a8e62750f75837ac2fd60c1b06288246c2cb60beb0bcd8334412220b11056089cc41911703da1ba940b4ee8a45413eec928e46afe17fb0ffd8301c140e17eb0f75837ac3fd60c1b06dd833ec13f60bfb042382a1c148e1f47042d829ec190e17470b8d826ec83ba1eef0f69989d4c3bb0bd924fa507762d467b5d3d6e878942e4a0bd90bec99b76e59a494d30e65eb7693ea75cd053a9eb3489ba0a252f2e8300412c65dc105898cd645ce217a104889d45289bb0c0104b182e94865a0ac1043082e8419a228df040885c441626170f24a6837345c765eb50f675ed76194a08050602927d4eb9a162f0f678213c10de1fa90698919747bf6363f057e831e412862f9eacaec2e8419a1695d863187da4e1c1715d8b369d08412466c19056e8867abcbb166d04968248c121a0a630f6e8867a8cbb0de915bd88bb2b4bb6f9d04d2878942e4a0ca505ec85f64d8ba5f9d0f775b1761802177121ba940b4ee8a4a3939dc85fec3ff60c070bf587bac1bd61feb042391d32bf3b1ed3313a5be76e7ea771d150090dd474cd679db3d68334c1a4a08a504d287f4c1ba617d332ce58e762ee20a4706a38a44c3dd60c1b048d85e6ca709659d84b19f9b4b93a0b970fab85b5c166e0cb70f5b82c4c148e0d470f758306c12361f9b0bcd92de454da6495052b85f5c18a216cd2c8a94fb49b0a681cae4edac74f43a489d3ab6827baa93b17fb060387bac3fd616eb0b8d8bd9a913b509d374a826faa13b166d04b19dc7454020bbd0fde985b42d7d771d85238351c3dd60c1b048d85e6cf9e96b1d860085dc42cda09630632829942cca0baf0f8f85a7c17da0b1305238591c1a8e1eeb06f58306c18f6088706bd85e6cac3a0bcd0f568322410a21e34ab0ec200c19aa7cc5046a5e8762ee20963360e827bc137e0d0f0b5f984941626091116985b076beea576d27b6957b41b5a09ad26f69f154d03b0c010bb88258c16260a470b238351c3dd60deb060d87e6c2cb6179b29f69d4542f2217a12c8a825245c9153ed860085dc412220a212c8a82e2476014dedbabc8263419bd55edb4f69e054eaf249f518a08337ad3db0c010bb88258cc5da0bcd0b6687ab4a5da73b90589832242c8e085106f5964542cb6091104a485e84ea2952edbabc87d7ac5db4ced18098233c3c5a49f50bd6533b61802177104b19cee416262121052385cb43dd60c890fcd82c44b22a0b890bc882884ea294f6d860083104f549576d84bb82004eb4a69c53abc8314417020c6f0f16826343e4216cd3a8a85eb4122258a8bab6dd694eaf20c51063782b443c5a098d0b6685c6c4ae617acb0b6cc04cd37208cebf36c20dc3dee166f050f8377c107e2e010b1f8291c2c8e1e4706a387bac1bd617eb060d8246c2cb60beb0bcd85dc490da172d064497ce416220c512c8a521b61802) (ReplayFast.packedGroup 6 0x335eabf9c30944dd26bf305ec97414176d6bf3bb798343c87e6080531f9da79418ed43f384ea9b6642fd6169b27f29c7cc176e0c51397987d141a8a0c7128429f5e2e3e71fff27198e5c4f1ea0d330475822d45f814ef386a28bf6aede75f7518098c9a4176e5e73063b83514a5e672f3862899452a5e7210f0ffc9c5cc3f6d7cf385b8923cc17e217f10b6b834dc116e0dd7043a877e43db26df4a479c30042cda7bd321b98319414ca16650f328350417da0c1d29e082fbc10066d990bf587eec3e0e0c55208a87cf286e74473057c83294b4e608752f198a17c2fd60beb0fdd830048a1a4fd33bc25c5ce10026de30454832a4537e0de8af39d6f8cf6816e738536939ce18da1ecd1ead559ce1bd20be90534859a469bd5a738bd78217c173e0c25128f971cc3c9e0ad92e82571ce3db2547304029a7941a5d54738f2f836d4926544738efc87b64ba66507305cf8d3f4c7315073ad599eacc2f5e085f2e828793c17b228fd3b4c9b66418a217eb046d832ec5df63269150398ece18020de93da085ea41a5e0d452cc9918542f421eeb056087a6c14b617db052387d1cb62a1e110fac9db0c19a217fd2ae08f2bc914566b3a4fa96ef28d673c2118445eace10ea307ead59c3094e5656ab38f2782f64be2572b38f318947c17b217d936598278c50fd6cb3af9982cd4fe6673332c5987ffc9c6608b4ac59c27f4b1b20a8f33198340c14fa7e132ed15fcceff3217aeaf99c2dc43cc64b330b02834143de2176306718213c9972170ea599d4ccce66743330f2754cce86666b39054750cce10ea7f98be99dc284d6215d33a09985ebc10be0b9f0f2f87b4c1b6a6ad53fb28947c9267757906cf9ed0c93ea4742a099c21d4a4665e33bb4c99e62dc670bd9128f538ce2d967a330f65558cefc26465cb319c7aac1b567a338519834cc1866162b0ff98ceeaa467166d3b4c9b6642fd61fbb067d82fec120e4eb9154f85b74aa727a65053a5a0ce3ffe26e905f4837a4dfa608b50f8183274d0d16fd396b485b2a9fa70bcd0faa8244477624339052a5ef4e3cc60c83054185a0c15c616e3054f8297c10ea66d3057c832943db272d3040283014155e0a2f3b499a244199e0b8f3f699074e792e6798bf69cc604fe8617eb0fdd8241c457e4eb8b369dda64cf326d990bf587eec7afe72d38f5f87b4cc5a734e90f5150b4e3cc61fff064a9ec4c11060c83054185a0c15c616e30bb38239c116e0ab70b0782bbc153e0c3f065f82cfc1b925653066c82694194a17d91b7d82e3c92a61ebf05c6877e4ed2668910557828bcdb3217eb067d82fec108e75930f618e5ead2a71fb5251c5254e10021ed305fc87a8c2cd60d6b051982ccc1866080b1c5d5594e3bf21ed925298334c3fa62ce90f5f5294ec4a61ebf0f698b3a2c4a70b8d128f95a4c90a55c538b3687c8c5ffe0c63053187b7475be170d051c87b0c14e9485386da9ee642fd60cfb05fd8241c108e5e9305579d64cf68647430bfd87bac150e6d932690878b43e464f1331d28318c11862a96b6c9c2d142e8a5592bac9c29d4b08555938bb89ed0c8e8676c11b685664e18a20d4512bd91854433e1eeb069190f0466b15e93bebc9da4c93ea0ccebb49c29148e2556938b1282014180a0aaf05179a244171e0db5364987b1461120a79130382bcad9270c010bb885ac43d6209b13ebc85fec180e1eeb0ff58cd642e3616090688965744b0d5f138fda9756483714f138f919a5745ffd57138fda85c448a1947138fd48c81af6276f79218956c4ee62639710b628f3eae62717293dbc8371417d143138fff95d0c1a7e173f05338599c3c6e09370efb879bc12de091f0b6f87b7c3db2561305ec97e8afc270c690434827b4d8ea2c7d0b155584e3ffe40632cb187cfc3da6796306a48258c3ffe47e3051285fe46026174f0b5a98e7496f2091b0f758336cffc6082f05c28261416260c190bfe9a6e2ffc734e905d18c22449d20c43153499f8e799e2f08a3f1d838c1a4a79e2adf1c2fcc10160a330599835ac17460da306118208c6b6d6de384058acdc16660c431b635978e17fa09dd0fac5e78e3ffe17f918099d5e42e9e16b506288cb3c96f217eb048d85c6c120e1eeb0ff58336c198e166d04019408cb0c65b15060c820cc2f5269b90b89837a417ba17f304058acdc163a1e33059985c743f560d6b13ca5838e2ee21e630fff85fe4602675790ba785ad416be2d671ad78dcbc96f21fcd0b8983514123608af0f7587a6c191272d5041788b5c69d2326935de5e58e15f244c2acb1d998ce2c60af92c615c58e3bf20c25328c82cd41a924b792451974143ffe48230ba75998e164a1f250512877e42d6a639d04b187ffc184a4b79048d87bac19b65d050ba79618c18a250232bd182c4ab0c71fff0ba7831442ffa69b928118306280c71fff36d197e8e2e9e1df92e8253e8e2e22178510d055e8e170a098f041782ca468ed5ba385238351c3dd60c1b055d85e6ca1860ba4bed1c31a4bb472a0706f45b68e3bf20c510b5a8352499861fff06129408c131e482339119e30c18021771295185f6c18761eeb0ff58246c12b60cd1061082c44ea2a0c890bd09c30aa5470c0137919228c19a20c213a8a87e84962a095905d283064f6b216db0ff58251a9147091b0b8d87bac3fd60a470f5d9ed6417496f238600859b412c6492306688246c1a361eeb06f58336c2c0e0a472d8a829ec18321fa10bac9d45417fa17fd0f1082c741626097d0bc987b5292470c0104b187ffc10220c213a8a87e8412b21f590bf4830642ffa5eb50b6d820bc3fd60b85326a5c88e18021e9b04cd82e6c3dd60deb0ff58246c3fb616db066883064184209590fd09d45290471fff06a29230aa0470c010bb88258c2e220cd1048d8346c2e361eeb06f587fac3d360a5b0bad85f6c148e1f47042d82d6c13b60a7b0ba387aec9d860a25069287d14118a0c890589830b416fa1f9305c49b4541b320b21055c82ea29d8744c33b61c5dc412c67b5905d285e143f0a0c89058982ab42ffa0949046987d64564e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bdbbaed82e7c3cbe168d06cf9edac3c5a0d1730ed994e2ebb71e8d0b1f9edac3c5a41db0f2f8345c2d1a653906cf9876e166a20a0a0edc7a34151a0adf055a882829db764db05cf8217c2f5e1e5f216d994e41a2e6c1b359c82a3c2fb2251ea16dc2cd419920d173a6d9586c3c9d74dba71982754ffe564db8f4682afc2c7e1eef206d87cd4132e4295128f5836e540e6bcca06dc3324611209971e1093dac8ed616ceabadc7f4c9cb617af0546821bc19920a1706da98d6aa6b70d45278958d6e81023c970bf58211c142e16cd05369de142ff61ffb0603878942e4a0ca505ec85f643dd60deb0ff587a6c12f64f1aa72dc798c8c360b35342d85af4137a096d05b68217c69366eeb0f9a87aac13560dab064b828cc3c660d33128f8342cf0b73afb0bec943aad0b7471b054687cd4a5364f9b065282014723e17173aa553e6ebab24a390bf5827ec108e799b1c8f9d0b4ee8a45413eec878942e4a17d904a785fec3ff60c070f75837ac3fd64f1abccdc258c3fce0b173da191d0c2d9a1e2d0bfd87bac14b61f4738ae9564c16261f450b288230c129233a1063183034aeb1529b85cc9741412be17171720902045856251f22a09f7642ff61ffb060385fac3c4a1725065285f643dd60deb0ff58211c9e370a87042d8321c2e364ccca38dc2e7cd6367da3370d5ac6e54d2171d150382fa446360ca90f9482f3c151e0c0504c29fc343c9e0dd9218585fac75ce0cfb05fd8211c67420bcd0f619706c67b56e1b8f279586cec370cc9068b5586e17b23d2f17205186e98360b9f042f9e06c54d22a0705f4832744dd21f02be0dc2c4cb8370a752f2e5b06edc661e4ea60dc91fc19924feb0f369206cf037308930e09fbac19e5481b85b88798c3c9a0d4d05b18238c2e2e69a120f553fae16e21e633d5c9f7ac61121e4d06a682d8c11c617173b259c284b3d6168ebef5c33cc2de63b870519834cc17e6092b06f49a7ac13d959eb8bec95c4ad3d70801064e87a7415522d7b3bcc507ae8942251ebf75c28cc16ba3d8cb775c2fcc3fe60a330699858ac1b56349b04f656bae14be1e8d0f5f87f4c1992169736cc8947c2fd61e2506528dbec108e6ce13b4982abaf1d7166d0f618261491d733a10fce9dd02a1d75b1306c7583ae10020c050402830bc8b320caea7b5c2f642fb247390b6759dae2fd644d8a3b5d7c4c132d7b6b84d299062b6d71eb522b55adaef2d63c970b36878b418da17fb040387bac2fd608fb0afd8581c3f765bcaa2b5d05acf2d7516b15008291c3dd60bbb3b2c545ae8102616b8bf59499282d7166d060a9bf2c947274390bce85fac19f60bfb0483829d4ae716a6bafe58334c1a4a09a5150087f4c148e1e470f7585fac1776170705f59a2ac166a0cc920355a1ae18020c153e4c821c44ebe0a54a035dbeac122e42d32ee55beaecf560b970f73974acc68167ab8f6c976ac3cee1ef70b0782f9c1a1e42d30fbb9ed9484560bb6aed5d1aacc35649ab22d58265c2e2e56aaa2d5d0b4ccf321e5f05cf97aaa93571697216999e6414bd61ab864b90b4ccf32085eaf55d5aac85a667990bd799aaaad570a173355c5fe4b95546abac5594aace5566341064b98aaae55763410b8b54aaef60a0996b155c5fe4c6820a172e55cc9a461120cf31dc3828cc17e6166b29e5837a2b15763410b4b5a2ae3cc66f2b064182a0c15c616e3045b98b4c3d7d6f2b840082dc4ea5609d106e882f442fa20bf10bf882e5c2dae0d370fb89a50419925d2b8f7390b4ccf320dd6ba95d24ac3dee0a1f066485c5c85a65f6505cf524ae3cc65e2b0b5e87af413c626e90481578ae3db20cc938159e8ac122e42d329e09772af4577c2b05f390b4c3eee08753db291acc176d422b85fc8c04af857582b3a1599e6490560996ba15de0acf626099705fc93462f057482b0f2f560ae9056634104cb520ae2ff26f38b815c79dc135e0a17216997d942f5d5fcbb1059c72adf970bb5281c53f2e3cc616bd0f5e834dcf7160c96bde5c7b4c76dd5bcb853a954e49d7216dd154f54f2e17460da30b4e87d7413d95dcb8600859b410060c65053282fb4183a40e505f75672e11220bcd0bc282e22e397714b057c943843db26b4b059a90c2c2fd61fbb067d82fec120e0b71386590b2c17e217f105cb85b5cdbe942cb86648285c2e2e0c2526a58265cbeea210f1934979cce2e60c170ffc8205ae1971e630f718278c1a6e1ff70b8f8325c3e6a085f13748d26c3da60abf2da5c8afc8ab16b4bb9a592d2e19920c96b9a5d592c8a960cc90b8b830949a966f3904cb5352e100a754bb4f28305aaa9748d91abf88afa8a970b710bf882e5c2dae0ab536fa5c52e156a414aa8a5c7ad43eed614b84a48322282974e0b2b258e00ccc956e4b84838211cc101764bb4d0827b2ac970cc9050b5992ea49616d7069b822dc3dce09d90efc9b7d2a4971df93c255892e2d76080713d0831b42ee2096329cc8ad443ea63866a225c7cd49631784ba8708798cbb1616bd0f5e85c7c192e09d923c58217c4dd2349b0f6990c2cd7320abea3c5c7cd4f7172427058156e2e14ea7c98b5c5c33cc2de60a33069982fcc9181438b8f9a99462fb1717eb21855762e3db26e8b06648798c132e1ed31844833cc2de61ef30519834cc3e661eab0b35824ac19d62056b745c20041992091706128c22419e616f30519834cc17e61e4b0499824acee160b8119dd87f9ca916243f040b5522e10020be93da0837a4182e1e6904d08351413da1f290f4e85f9c4ff6179504c29b42aee1770e505f49ed04b58a0b1704548305c1a2e4081040b85face3b1430b8bb88366c100e4320b685c2e947e0e0d16ba85c300414820d41251c9e42e2fd61e1b0fdd82d84c215710b8b618330cb841610b8600859b418ca0a65052a82fba9c170cc905f35d82e16c266390f0d5982eee8a4a390bfd85fac3dd6173b065d8291c54f5620b8600859b43ca242d33e79833042c521e2905cb879dc3dee1ff70b07825043eee08750efc87b64afe57ff38fff822d2bfe717eb0fdd87c1c3e7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x535b056087d3c2d823970abf3c2004195e78eb053488d3c185d6be7841b9779a97cf166d066182e1491d563e78b3682c8c7ebd7de7ac2c85dc2bbcf0b710f3187ffc149a17a70433828dc3dee166f040f8287c2dbe09df06ef87f7c107e09f104719cd9c95ce0b9eab73c2e84850d66e78f9485ca4537d7ae786e49074ab5cf44d90bf5936e295cf0d8d2fb35cb9e1a926a6aa973c30042f420c70a173c7a6c1b36179b0f7585fac1836178704838351c924178e79920936e42f3617eb060d8241c60be6e4b06a396882becf0cc90b8b83724eecf087520e996daacecf166d046a858d41b3a0add058e52d9e457e4920b9b3c32541992171706e49319c2c7e1fd3363382cd41a7a5743044682a345c825d592a2c8d5fce7727dd904af85fec3ff60c070bf59ed0c3dd60deb0ff5827ec108e0a87042d829ec190e171b31e68353cc3ba742cb633c7b64e8cd4c678f1e9521ae8cf16a30fe995f1c10020c01069e95d0c111a0a8d04af93a9c15f20ca50602820142f9e172f2b3993ee417e60b81051987c8414d209b105598362c10d649a705f2836841b6a769919278947c19220ac106038308473cd49a786008288cdf721fb506a78f25c15820911347e53a9e10021df92a53858ac165678f5051987ccc1a9e0bf30b99837a417020a690b979b6642fd6084729ad5529ed64e0a3305f98792c17d20de9069495c9c9e4e1e5d0b3485cbcdb3217eb17ff53c9e69be6c7522e355c9e100209a10f3482e543d3a09ecb593c200418660ab304d98362c17021f2104ea830042cda080306da9a084db3276991927878b42fd60ac10bfd87fec17f61f07042387bac1bd6085b053d8321cd04e171d045e8ce842dba0b15056e8230c2d9a091104f282434552e1ed5057a828943c4a494d2ce58d042d04f09ed354c879743cd22fff10cf85cbc2f8609b137dc87a441b4157c78b60834f4ae86088d05468257cc78e0ca50fda93b12c78f51c70b15828cc17e61df905f4834a42e5208a922e3c5a3c2f9e17d90b8887ed4130a7248a8e3c77e4f98e09ed0f2e9766418020beb04238867c1582092306da8c93cab2676c10bfd85ec49d8a1eeb3cc35f31e1802171d0bb288c6c2fe61e330b9587ed481023c970bf582b04e84233a10bc185e8c44fe64870b4785e84b3d57747869e8909cdb0d67479bb89112a8e8f4c47063791e64100d6b47b4ac83002968f1df9229c5cd1e3bf20d3d229c58d1e3dd61e2d0b669751e2ff60bacb6a3d978c2cd94d478b368258c1b7a0bbd0bde8784c122616bf0fe99f11c56b24146b0a3c5ff411a54147860082a343ebe1e2d0b6682eb42ff61ffb0f75837ac12f60a7b0b1a85b5411aa1715069082b02f88f177106cd9d11ad88f4db9251c5311ec1c20c6eba23c201c9b723640b223c337cceb250070b7d5611e1802166d0632829942c3e1f1f37e582fbaff0f0cf30b7987bcc14660d330f9987aac12560ceb131791f62d70f0cb524dc52e1e3dba170cb9c3c300418c21e610f1a50e1e1a7a5a86bec3d65041a86363eb6c3db8e43cc54d878f1682ad4424155878b3682b0c5fbe15f4bcc3c789466b159878f7585fec1b6a7d78b8c3d5d0c152d518785fc8e2fac30f57430b0b5061e1a7a0beebf43c2ed44fb60c54b743c59b412c60dbd0bde8317c176a4814bd43d5d0c3d2d5a8785b8820243cce17672c8c54a1e18b61feb05ed50a1e1802166d04b18200c2f42086138a25521e3d1a7b12b243c59b412c60803067d82fec3e0e0847053182e74117a1fed0f6e85c343e1a0a7504968230c19ea3ba2bd83dcc1c18c60d2d18cf8211ae60f1771063185e1c108e1eeb0bf587a6c148e08070644975e414da09cd0faf5641e2cda0963044187a0c13060d8305c1832dc141e0cef064f820fc1bda081d2c038597ce40e251f0f169f01ae40f1fd304df878f43d1a42d2be03c2694194a0c6d0403834f42fd642d3042387a34c0595807aa3d9e5ecc00e0bbb2803c7bac8af560078bb89cdec8df616093afd9faec19b21e25065282f64159e1df93efd87bac2ff6178705369a1ecc0597dfb864d85d6c3e76551506385d7ee18021e61303d859549d760803066c8329417b20c63301682b3c3e7a17f9383d87c1c19be17eb04e68b97a8df717710401999ecf1f61f890624831b4100e0c070bf587fac3e0e08470b8d82b44194a0c630f9e5e3ee18021771064487a6c1b361eeb0bf58246c2ff60beb0636829b4b6f61e610630829543eaa08d0adbdc30041582160d2d5d5cdee2ee209a522bd87bac12360ad10b6887e2416220c89269c8266a8af715fb2a9c5e5ee3fba717b0fe9824f4137d717ba73d859542c1a0c6d040385fac108e66baa73dc21ec3fd60c47335d599ee18021e550b2a87984a4f61eeb0bfd92aeaa4f70c010bb885bac3d360ac1064495aec1a422db0aa3dd7eec134a1e2d06368f2841619687b84e68337ce0f71ed30b468c04ac0f708470bf58201cda715fbba3dd85bac3dd6091b0b6882c444b3547bbbf5d834943fa63cd931dd87eec2fd65d42b1ddc3004cb760ac1131382c6c2fd61f07040199052cb7716110b6885c6c3fd60c0705e682b946eb617ad0fea82952fd773e812f5dc5fac17f65538a75dccd6c8312171aab5dcc1bc2ee166bb8fee824f410c609bead5dc2b9414a96abb8f9e879529577160d06365caee2cda16eb040d8a97c3dd60c1b05dd82c1c457e1e550b2a833942fba0b1cac5dc7bac3fd61607043d9a052a17742d3044b582ee3d1a0996a05dc200416e2503b04e882f4417e217f1069b822dc1bae4a3b2d1d82cd43e6a4a392eac87b9c2fd65cf522a09f764ee8a08470f1285c94194a0bd90bec85fec3ff60c070f75837ac3fd60a87042d8321c2e361e8d054687adce59a17d6ad1dc3324e4761ee6a51dc7f4c6241723bb6cc85fac3d1a0a8d0f5b85f5c4a3e0ca505ec97904c3025b21052b5e0ee3cc616193e999c284b9624d30a81dd6bac9fb5603b84b1894bce7ea778537edc99bc18d94fdbabad93b6cb7b64bdb055f87a3410bd5bdb8f7787a342f5d) (ReplayFast.packedGroup 6 0x5c2f0bd287b5c16ee0daf3117915dcf85d622fa2b583724f85f0cc90f0b570beb05e0bc90bcb859dc1aee4cf72217d15dcf05f0cc906f3560bed7ce57cf05028235c3cee09af3be7915dcac955fcfb53585a34a6ee086ebbe7c3524b6d557cf8600859b48d9e0c65053282a9c2dae09d705d785c7c153e0a4106a082fb4183a59cf2c239842c1b4a2b5b26dc5673e2ff21ed9345b87fbc2d9a6ecf06d283724a3ee4db8b767c200c94727e870bf587c1c3e7946cf85fc9eb3e959e1767045b9fb52959f0c010bb8859b412c6540f058285c143e0a08850f9387d5c19ae09770bb7878243fc60c132f2783694154a1ea506e48585c13b268b7063785b3411ca4c470f16830542ff61ffb040387bac1bd617eb0bed825ec2bf60a87059d87bec130e1e1b0fdd9d96418aa708f05b0828842c420bf50b5c8b8fabc9f1ed93f879293ca61e564f8b66823943c5a0c150bd69e36414a94a4fae2787eec2fd60807345b8c50418dd5c4f8600859b4e31e68b704d28329418de4c470b66823942ff61ffb0403878b4182a1eeb06f585fac18aa1f3b04bd82cec14f61efb04c38786ceb1e0b610610828842c421ed505fa85ae41b3a0dc2bac7c30042cda0ba10fd085e841a6a0b79056e8e65ae31f0c010b369a2dc18de16cd0472878b4182a17ad062a85fec3ff61eeb06f585bac2fb6097b0afd82a1c13b60a7b0f7d8321ce11e0ac10610828842c421ed505fa82a641b3a2070b847c300417421fa104ac90a1afe1f470f33cc85bacd16e1eeb063785fec6281470fad8782694961d5b0fb98785a94961f701529875cc3ec61e530fb45b831bac61f166d0b6682394f41e5a0f0f2a829541b3a1f9d05ce9b83c3dd6091b0f8d834ec2df6203f0f5c82fd4122208b0b707c5bac8c1e27c72a4e87f542f59460fb92c83002f41f420f2d07c2eec3f761eeb0bf585bac16362f66a107c59b4100629c70f2a82c746f1e1f3caa07c7b641802166d0401907dc178e0b970fcb87fdc188209410bf682874d16e0cf70b668239487ee6bf706d29cfdc9b716bf78401928e4e7ef17eb0fdd87c1cd57543f78401917dc1b9269530bf587c1c3e7a0c153f43517deec160da5192087a6c3dd61e2d2ea3547de2fd61e1b05b0507deeeee4cf70f6887b1c2e6e797706e49a2dcdec946f7867985bcc14660d330f55859ac12560da305d18290c672e67e304f6533de8ad60da51920936e43d3617eb0f7582fac3f760cfb05fd8241c2ff660e127bb95962deef765927bbc29d4ee6d7777a3bb87b1c8aee26fca3bbd8ddc2e6e457725a55added4d6168d0baf94dde11ca4176b1bbc2754b2ee1ed13cbb879441b926f650b4697194d065457786e49b6e2f2ef0cc904f3565deb8ee08e520bb83694648263470f4d505de18027a392eac85fac1136169b0fdd833ec13f60bfb04839f9649a6e1e2d3beb85e8415820c21361b571de180217710b368258ceb6e7a3939dc975642fd61fbb067d82fec120e0b870f168305414ea5c37048685e8415821e210610831542dba0b1d06ce92d64179a0c890fd887e2415460dd304a9944daeb6f0da50b648c9049b721e9b0bcd85fac3dd60c1b0b4d87eec19f60bfb048385fec1a8e4f36bb5bc30042ee20de10ff087e042c820ba7365b9cade2d9a08e5066a829ec1bd617bb3b2c5b2ded16e0ba70b668239419aa0a7b06f58586c16c168b78b469d5e2916f16cd047283352a16f7dd9305bc78b4b02940b784b18201c3c8e6fdb13d053cde14ea6736bb9bc59b4182a4f38b39bc59b412c65c370f1683054aa720bad06e682c4c11460ca3058e94b9c7e3d4d37860082884158216150bd082e84b86e08e50b66984dcfcb15137beec834d2c26f17710b368258c3c5a3af326c38eff448127dd93da1836743daa0d350b448254c116253d705898289482855c378f169af5ad86f166d04b18e9bc2d9a30a114c19ed0c181a0a6d25ac82e742ff60993058e87bac16260add26eb8aa5aefaf166d35eb9f96453060c1505ce8eff2d7af0a75260a52f5e172a38270f2554f5e2ee21fad0bfd87bac3d360a5b30a55375e12c61745066282d4ca5ce3af2bcebc7cd4f79559d7b0eb82002d3af0801064a9055cfdae61d78be485fe47c2d7ed7840087ffcd6ae17a50fd282194194e0ad705bb8307c3c3e0b1f316b87cd4a30d62d786008785ca30e0b350bfc9c15c2f2a301305a58b66c149e0b333359835ac1a4a16a51500964541b461e470588824442f8608230bf5824bc17d6594305605ad5e3ffe43570533878dca2ae50baa1abda55cdaae6556aeabd0b4c122d6d57ad4382cd43e6a754305635955e19925897216987c5ca12d695784b382cdce30e51578f9a9fe1c698141578fff9e95c166e17f7058f834fce30e5f170f9a9dc5af4af08010f319fe5c3f4a0865056b87db498ae1f353a2b859f440714c57a38b99c5ae8af17f937cc85cd42f2a36b318098792cdcb20d02b82bd8e74e7ea7b6b2f6a8e99aff2f08010f319965c17c6176b051982fcc3d566b970be48e202d72f63972c4b87cd4ee2e1f02b1cbc7ffcdb2e42d33acb8225adb2f1f351a0f97c5aeb2f42d30f8b9c25acb2f167d0f429865cdd2e0c370b7b97c5c85a61f16b0cbc7ffc3c6e15f72f8b942eadd2f0801224b85f24105209010f80835b411da20e70b8c85cd412160d0b0519878cc1496086b0f35820544c3e08431bcc5125ed12e789786649625e85a61ee6b44bd7c5c85a6709785639425ed4d6098d058b9fc5e2ff27578af8bc7cd4b50e24270f815dc5e3cc6167d188f59c5e415e0800a38bc798c3c963e5b06a55ac5e1a7a17aea58bd0e1c3d4d73178b318f37c2cda0803058e8de3c11796d1786da8279a9a2f0d3d052f5d45ee8425587058e82c8c970d7917854683094ca316917854685d7a922f176f350b5c45e9f72567305f985fcc14661e3306c58262c3f567d870f18859c417020a69043c5a85e19da085f36c39a9ac3bf20a8d0f55836ac2ebe0a3306999d08418661ff305f4837a4c02e0caf2bf3982441b1d601786009714c10e2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b068d82c6c3dd60deb0bf585f6c2c0e0a470fa3829ec2e8e08473a10a8404fbbe48a321ef8b9434203177104b1828943e8a08c5064482c4c105a57ded700c30042ee20911058882b04191217b10fa2832b412920a5b04ad87bac3fd6091b061d94a8cf9e9ca018bb887ffc2dd609eb05f587bac1bd617eb048d87f6c1b3632cf066885c441622098f23a094a8b18031fff0ba787ffcf2fe60db04c785c45c00253ff0b7582fac3dd617eb050d8246c3f3621a13e7a83344c6be17910bb0780062ee20963051287e142f0a4fa3064485fac10a2742106688246c3dd60a87052387d1cc74a507ea9ffc59b4c9fe1eeb066d857ec148e0a19237f93d7c1a360b1b1894837ac2fd6085b05ad8276c108e742104cc87e7416fa731714d787b0cc6be0ba8a37fd4bfc19a20b1b0bf58211ca1fe7420a97fc30042ee208510bc8832241582162131af94a1c153164ff860085dc412361f9b0668821442f22553ea87fc300419b6097b054387d1c143263a529bf8346c62520deb0b1085d1c158255df0bc890a1aa6ff0c010bb883344b8fe08510bc882f6c19120ac10ff58316cc6bd797f8fff87a6c13360d9b05cd85e6c85ce1eeb06f585fac3fd60c1b048d87b6c2f0e1687046382facc74a16db06a38bd9c14325c7f3e3fd836c131d5c7f86008258c2e220cd10bc882b046ae21621398b82a6411860a25283fddf7c1625607f84b187ffc1b4a09250f9287a94a1865ba30f4d8266c1b360a8d0f75837ac2fd6783f05af58efe3ffe0a8d05af83524d97e513f0fff916fc8d66174ea2dfc7ffcf076098f0b8885dc412c616b506288334412360d1b0b8d87bac1bd61feb0f4d8296c2eb617db052387d1c2e8e1ebb3b61828943e8a08c52cef5b2fe3ffe0d25045282694f6b248a305238591c3c8e094706a387bac1bd617eb0ff58306c3f361edb0fed82fac2db6179b3e9f8263c18326b393e9985d3c2e065d3f2b5c5f4fe2e22453eae9fc30042ee20b910fc8954fe1582635f0644514fe2ee216b5066882144775e3b5f0644544fe3ffe17d93c1d8263afc7f0da5049287c94154a763f8f528258c3ffe71df0fcf83324112e50c32dd190b4c3d36099b06cd82a343d1a1eeb06f585fac16be1f3f3c1fc5e1c168e1fdb0b438231c120e742123ef98e94efbe6fdf858987f34afbd77df84569d062afbf08c31b6f9cc5a8fbf166d04b18314487be6d47058982c743f9a36dea1efc248ca0bd7ddf8b369b51c163a1ee506ce87b52abbf177104b1832b4115a59df864482c4c105a4c20b8efc37249b7232410bf587a6c2f360cfb05fd8211c3dd60c1b0bfd8351c85be09630f1682eb42d9a0dcd3e0d50b7ed1be4cdf3f979137c1b3d4cdfac6f982ecfe2e0b17226fc5b343c5a752eac6fc7a34f3ad68df8f2f8265c3e6a7346a86fc3254d23e40df8fff9de7cb6be1f3eb7afc80ec457d4f5f860085dc415a216d1042885e4470b55b5f8fff9cd7c84be465eb9afc24f4fabe565eb1afc20b42e6227debeafc7ffc13aa0c15345b82d7c11ca0a5505dd87eec3dd617eb0b7582c6c1992089736b285f642e9e098f272fd38cc116a6b38ab2fc7ffcf4be465f86648225af4bf1fff345b82d7cd0be16eb0f758246c96f1425f8fff9430c3d360d9b0f7585fac17760beb0483959643fba6f9eb42fd85ac16360d9b302f5417e115a6146b02fc30042ee20ad1299c880fadf3f68b73b2c82d7aef3f739f3dac877e4d73e0aa50f6c9367ad73f1ed906a49967ae73f0a470f2387bac2fd60bbb05f58241cd0294d9f8efc9967c46f658c2b2cfdcaec89b217eb058d8366c3c8e7d1f368f87ffc1992089736b287ffcd3ca08af344f9327c3e460a63115f82cf43c0e0d0706f587fac3eb608bb049d828e4893d4c9f8bb887894168a2e49101f5127e3ef217790438833a2d13f0c011cbd85b0c19861ec31e1d8298c457e16070f038341c3dd60deb0ff582eec3bf60afb053a98c7cba720ac0b18fc245410e2170cbe8fc5e1cb1760c46b68fc7f74d70e751f85dd821ec3dd61feb0b038311c9241691fad0f9f87cec3e1fd3303782a94b5cd7e1f8f9387d5c1b5e1ed92e0f5d87e3db2506f0f5b87a7c15ce5c1ead0fc59dc2dee521f28378243aa43f1fd330379b11c154a676aae0fdaf9c2ee209630efc9a9bc11120a050582822142ede0aef04849007c3fa6466ea00fd19bcf5de71ef35f788afc2c0e1e070f75837ac2ff60d7b36b75afbe937265430fdd5cfbe199230890b0b833cc2de654c10519834cc3c5e0bf30499824ac100a33bb05d282f64189d71ef8b758206c3dd60c1b05dd82c1c457e1e5505729c8e2addf1e550b2a8339457bd7aef855287a94e57644d90bf58376c16f6080711bd859b4dade6815115f82eec10f61eeb0ff58326c11f615fb06238598c14c617832623859d414ea0c1505919f2643e460b1d0638821742cba16c30f9085a64139e2ddf0f87834c4fb716d6f8b038781c1a0e1eeb06f587fac17760a9b0efd82bec988e1675053a9a1ac182a1e2d3e4c831c414aa0bad06aa9ce1a8cdf09ef0f69824f4b05d6a6fa5d7921bc154a4db90bf582fac3f760cfb05fd8241c108e21bf2b2c87f74d0de1e3f37bb5a1be3da64f2ea437d81bcd75e506f8f699f6bac0df177104b19552c169a0a6d0bfd8201c3dd617eb0b758581c3f766814b5d7c78fcd6d54baf8669836943fa67daf0f1f96daafb5f093d2797576be2cda09630fff82af4177a17bd0f098244c12ce0b370bfb82dbc163e0ddf065f834fc3db27aaf19208266c1bd60d7b060a8a36af55f74af215797cbc3ebe1df93f979c4542d7d42af8fe985afc2ff27f2f2b2787d7ae95f1fdd225787f4cde5d44af8600933642fd60beb0fdd879542caa0ae5392c502be64d2262ebf97c7b4cd16d5f2f8b669ba1ade5f093d0b5f53cbe2ee20963231782934169a174d046687e9c186e16f704fb829bc183e161f05ef830fcca5e752f8bd6836941759652f8bfd87fec100e1eeb06f585fac12f61607053d87eec3db20bf9345b8357c11ca0c1533b3831528c5f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69530bf5878ec19760cfb05fd8211c3bf2dd6105278c22419e60a3305f98792c1bd217950fd482a34125e17ef69909d083bac366b32f89675863ca2d9a14020837bc99820d3d25eb6d58700820bc9053b835dd8782bf80e2b0c7b650ac30c010b36b10859cc20c65053287994154efe61353582ad5c2c248433a8578586c49617eb04fd82feddf01fe618fee82ad4c49617eb0fdd83154830dce618600859b53f4216290f14824a4178e0b970ffb825042fda0a1d055aa6986c49617eb0b4d87c1c108ef4610fbb8258c10060d3d045e9a9ac14c616630546833dcef820a473ef387bac139a3ecefa30c32543bf20cc9402082f9d60c2d8613a6d82edc9de663f2ec30e010446f59861c0208c22464d23ebb1fdd621866112237b2a606c1870082237b5d5082edc18a272f306a287d1418e250853ba267e87f942e5a1059a9892c2fd60beb046d832ec120e08470664aee843d4e799905636ee87374222bf62d066e861bae085f068b877e59b4280410f018bb6c2ed608eb0519834cc17e6093304958ceec3c9e561b062898ecb9b43b5a11297b3a856081b5a1cad09e50df54195a184eaab503cb43c1a161e09d86b8b43624b1923be6862fd6090778d076686176a357f197f9892c457e17eb78d0c211cdc968dc1182f64686a0766a6af0d0c59b4e2160962e0d0de6643d4e0dd7042f877e5b542f6a12cc38291b9d4309070423bea83ed4369530fda8d5fc2fd608477d50aea84cd661e4efd50c7f749241baa1c02091acbb543804135599a54c3f6a73f531ce95c4cef0a17eb063682a3c108e255b0fee9ace3f9430c956290a2284870e8ca10beb82a3542418ca1c250834f4d4d60ab5312585fac3c3642596d906128742420d3d055a8947d00820a8d335991acc129d88a1f590abc843cce0d37069e82ad4792e624b0bf5878ec19760cfb05fd8211c922daf21a58b8200416e280417d908274417a20d3d0efc9a9ac184a5a3afd90c34f4d4d6db218efc830949cb5eb21da60836d4c49617eb04fd8241dfa41d3218b3687c8c5ffe5c530fd8aaf04e60dfd21bda191d0c2ff61ffb060387bac1bd61feb0f4d8216c14f60c870b8da948693ea588ce290c2cd43e6a624b0bf582fac3c360cfb04fd82fec120e08475910b84841a7a6f78f090f048542430d3d353570486132a8e21053a82a35008217d70efc9610cd3ca0b2ec710e01042cea8a210efc902ec5db6176b0475828cc1a660bf30499824ac4a3e1ee719dd9e66b144386c1212c7c8862d9aa2c0d910c799c158e0d3d2e7a91504ee8aea81335985fec3ff60c07054687bac1bd61feb06d38291c10b60a7b064385c6cb119c42185b88798c2c0a1e05048285c9c2eae1e7704d7835bc2ec6c3c10bd7a4f042cea0963358b9a9ac3bf20ab5312585fac108e74215de0858bdf7821ecf0f6192f9cf60e092305899db04fbcdfbc1b88b820037783166d288887c8c79beabc184ee8230c3d86301712a185d14ed8193c1843782a34d62e6a6ae1e0c7ad4c49632475ee0c5fac120e084737258c17c457e8dc18b369248416460a47058e87bac14ba17fb062a8283418d9b9c1f320b450543821727053b87abc135e1eef4fc085ebc5ed6093d2fe76870729821e9f048782b9c133e0cc904cba25043cbe0ab5312585fac17d60bfb1bb89a9ac151a0adf4360f9a05f58316cd053685fec3ff61eeb06f587a6c19b6097b05438276c14f60c875160c30042ee266b30f168286556820ac106108588596820cd124c68ec0369830ab5292c9892b298308010f69a63041b020d774fc085ddc3d6a442ecc60e230415da9f8164a08297b118380c106768799c2e3e9f81042f87ad4127a6b76c060ea505a082d94142a0b6d041bde1e3d5da087b6500820cc90f0b82fe43d1aaa81180985c44d1fa0a4edda0c7ed4f85ddb41cfc08ddc42ff29340d5a0d5b9c1801cb418600859b414421e212dfa89b53268380410f6cad5043ca21fb504ea99acd5a821e4f3bec8c2235a831fff045a99acc9c661e4edaa0e01041a2e4259329c8786c166a7d8ac2a0c20042d029f810f5376506100209814fc08375b52830c9564a0c2ed4a0dd8941843a99e6456b2624ae8a0c2f24178e0b970f3b82ddc3fee160f0687a7e043eee1ed9049ead90417ce087528376d90700826539059a941bbcc83166d452082ddc2fda0a1d0687a7e043eee080328a597fccc4958a418400bf1041b020d770487a7e042eee782f043a915abf883a041682083325f0821eaf068f8227c3c2e1e9f06f787b4c3c7a1ed90f46a0104ae26aa80fc20fc1043da69f810f538345c3db20bf91bb8b7e03e083251f04cb6c10681766a6ae820c5e9417de9f8104cf68106192a58472db560106106e0af72ef36fe0777021776efc0d02ecc4159f81864aa2e03df030963054687fbc9932a781053687bd42ff608c31c6d69e0612c61ecd04e69f79c1625bb8186e38365c1a7a1ed90efc8a81cb3318b818b5187b4c3c7aa381053b82bdcb3ada3818f319af9d5b0216e30bb3822dc2ff241d4f6c0c3724a1c1ad81dac0a0604d0ea09d9064b6d6062ff21e8d40c0833243ffe1ee705638225c3e2e16170f4b85b1c142e0a9704f387b65fd02098d055a9a9ac64822157266f606063ca24c66ff40c2dc419921f4905a482c5c142e46f7050463a062ee209630f6682734428596818668b9a0612c6091b0b8d87bac3fd60a4706039b9cb350359070f4b7aa063ca25742d540da75c111dca818fffb4a04112e1f3525a374a063ffe1e51216982235f9020af934617f2063bf21fff31df82cd4c0feb48105ec85f64f8fe174eda40c30042ee21fff438083494114a7b5905238591c3c8e094706a398e743dd60deb0bf587fac18361fdb06bd877ec2d0e0beb0b6d85e6c151a0b5f327f85c4412220b11060c82b0419120cad384779c0679826eeb3f09833730e0309630fff82a3416be8c010628b28055a021e9b0bcd87bac1836091b0bc382d1c1a8e4b79066885c44e4460a2504629bf7b5a031fff5a8085c455c02098eda80c258c19a2) (ReplayFast.packedGroup 6 0x5ebb26dc6fcc75e6209bf05fc824f51e61af318fe9b3cc6bd767c46c798e0104fe5e564f066f75cc63d2e087506e49641b4e631fff065aa6cc4114e08d7348f879bb36631fff69988239c156e0aef059fbb604b6d5d3318fffa0cc41ace1737348f824fb06630c255e987f4c6554e0c56de98c7b659a61dd3184b18201c3c8e4e7313d0734c6180217710fffb04c416820ce105f087f842e1209c70be385a9c2ccec931055285a94a16dc931c898b90c41b4a16e77d88913632263e4310b7387f4c9db1c1318fffa30c5dc621e37049b857dda861ee31860085dc4d23e083106188342554620aa50b52a28c4816e6f5f0b36902dc2fd61fbb048395bbb5463f2310fe9a28c6fb5e09b6f918f48c42d46506ee918c26dc89b217eb0f23a2f44182a22bf3e4c8781c1bd61dfaf618c7d5c2cee0daf59e8630c63ffe1ec7348f8299ba863096f0f0fb9f43c8630c010bb887ffd008217f97818837843fc21667395b82e9c815e68b6f818c7ffd0082b3d104b79037bc0631fff0f37821d4142d8031843a85b1d7fa30de70f0b82b1c3dce1697064bacf431fa3211f287089bf567a1d7d18fff8332477bde7d18fffb6f4597a21ed30f9fa0104ef3ddbd18fffa010417f2779f0f9f72f47008240dec5e8c3054ea3e1654d9e8fb7442f3ea3d10f5a9707b47a30bb549a885fec3dd616eb33cca774619921f16f6e8f6745eba21faee6e8e0104127a68b6fae8f57442d46c940eae8c27bc3fa60cc90b0b8372410ea5c1f2aa199e63b3a30c25055ab8b443bf20cc940208345c1b9292d111bd830050082b2d14d68bf544d16e0d9f49a0834941ba62a0105238591c3dd60deb048d8596c3c5a21214740ba78410a217a13d6a66b47008216a30fe9b1584100a886106976cb4617b298610f2764b47b0c291a0f168c77e4199285e15668a8a44100a804122bba2184182dacd1c020bf544127a7acefa68c30042cda1fff0632829942cca1e6505d78587c123e0a4106a082fbd16a2091729e0837242ee209632c239a54c2fd61fbb05fd87c1c18aa5dcb0b5187f4cc1ca7de7264c82c4c1b9a0a6d0bfd87fec3dd60deb0f4d829ec19120cd5069687d44121a1fa3714862d463ca20ab53a859e42d06a193518bb88258c169a174d3a9760d461b4a4db8fea8c26fc133e16bf62a867546137e099f0b5f8797c1b1a8550faa8c797c184aa55104cb834f4f625a551c02099d1b8aa30d4942a8ee544eece7b38dca8c797c3db20c253d9c87945f4a280411bb89a9ac3bf2c651054682b7d9ca20b3573408f25d4dc217eb05fd90a55f581ce51c02093dac1b6ae6811e4ba9b842fd60bfb7d6071946151a34a1056f7e9466ee26a6b0efc902eb34a37115062f7a946cdce0800d528c21d459bdca518600859b43ffe16290f14824a43f8e1f9704bb827dc3bee080f0f0783104128217ed050eac144111aa8510efca11441a1e9f8106c687ddb08a38041062687dddd5020c2521c582f9b50a3093d069e8343c189a1f76d828c2ad50082ff91057ca7e44100a8861063b7fe47bf221fd34fc877e479f229f918687a7e04a0de1f76e7c8c5a8dcf220cd904ecb43841b920be6f3c8e66443eee0d3d0efc8200d00820cc905f395d0c1b929a610bec82f641b6e0bb76cc885a543d2a6bcd136d9b66417e617f3176d85fac14661e330f838211c2c561f2b0b95822f42cc60a630bc185f0c44fee700ecc8e0104d6719991864a9b11c2fd61e1b0fddb46441b924e0ae8c8e69843c4a17256748a7a4413f216f90fdb9982c18ed9e91cc3082edc17b20b60e748c2754ee8a0c070ff5858ec3bf2869106db85f649c15869184018586565220b990fec8794466be1fdd0fffa01049cbdb29185db82f649c1592918546bef03c5233241687068a46180217710fffad4441bc20be10ff085c242f8e16a70b3387e042c821fd30f5ab9247112222bf0b0387bac1436091b05b08372419a2a89185eca61842c4d889184b1b6c450e22af110b038241c3dd617eb063d85e1c3c8e0a630491b9c441625af11b05b830543c5a0d7b6c08837ac2c8e5a20f388c258c1b2609930b6a61c46dc96fb118bf582decc16ddb1184b1a74442c0e1e07048387bac1bd617eb0bc3835ec3c8e0a630b3197d6411860b1304a9824d33a2348b7063d859ec3dd617eb0523a3f836a2309630fffba4443fa60bd304e9825bc16261e470bf582fad3bc1e9118bb88258d07c2afe1058287c14110a1e09048487f8c3d6a88110f52878b4182aaa11115f8581c3c0e0d070f75837ac3fd617fb054d877ec15f6752f0b66829d4aa727c990f91bbb83542347470b3ab60443e46c4110f7587c6c1ab61edb069d82eec2ff61e870bc39ad1ddbc20c553a978598c17860ae50baa87d542d72099906d471046193608fb0afd94b9cb715d811853185e1c3dd608fb0afd8ff6b10237d790bfd87bac2c0e22bf3ebc85fec100e1eeb0bf5823ec2bf61fbb3a109e5635fc31eb53c73adf831fc3305f29109b92b6fc332475ee090c2b2fc316e90bf9878cc13161eb56df08d5fce731dbe19920936e42f3617eb060d8241c60be6e4b06a3a3b842f06e1a12f6070f86166abae0c1f0c7ffc12de1fff56f0a7786cf32465ef6f0c3395fdc1ade18b7582fac10361eeb0bf58306c2f0e1e4705839ed6496cd85e1c0209437bf3c31fff402087e7d9502bee0f4f0c32b478b1a9e18f1285c94194af1e185ec85f64ac85d1e1b6b293d7c3c4a1725065285f649999fee18b9e831537dc31fff0fcfa7e043e7deee18bb885e24a5cdcee19fb78340b1dc30aa519209b92c60be179b1b21948834dc34db9204071b862e6e1ff70b8faeb86d88e17eb0fdd833ec17f609072da562b8618020a2105586cb8700823088e970c798d008216bd0f5e82afc3da6093d1b746f3863cc6b9c10b51b438415da16ed064182a0c2d061767045b9438500827999052f87ed4d2a64d172eac85facaca60bfb05468237d0d82603ae870c20056ac2c5610bd287e9410ca0ca7056b82ddc3d5e1ed94eb08785cf3320def069ea01043f6a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ad91abf9dd1462ce7dd90bf585fec3ff6089b04fd82fec108e1eeb06f582a1c10b60c875ca482a35a3c20da6d064c2005ba921fa5043287bb43d3e1fd347a482234189a4474c7a4edd25ee120deedba4c3254d2a65d5928c49dd1462ce7dd90bf585fec3ff60bfb042387bac1bd60cdb05438216c13b60a7b0643bf524151abd490bf77f527008229d8dea4f3e25a3c1dd49c020b69257f02c6717ea887f4d6082695328c49eb646afe17eb044d827ec17f6b949860085dc4ee8a31673eec85fec3ff61eeb06f58336c150e0a47042d829ec190e8649065285894164a0c055290927d515c20a190f169c23cea2a0c2106688214445b18649e730878942e4af1e0ed24c200500820c95492485f243f920c2904879c66516119249d3f8822354a11a249840082dc43ffe1e8104c0837c4172e1f570b6b878dc196e1eb75284837243fa6088d622469126192af708e224da54cbab251891abf85facb1ca0bfb06ebb7e04151a17d70b66829b42ff61ffb0f75837ac3d360cdb04bd82a1c13b60a7b0643b3e2753c2f220c7c4c7ffc166a5a8773c4836d43c6de789e3c482f252611c7898fffaee241b6a096eddc4c36d43ffe173f0afb8787c123ed7d17cf07ce27b282b3898fffb46242f4a1ed706d78307c3c3e0b1f064f9f0bc3ca20dc944c4832541b6a1e8d4020ae625550270570b88a662460262d9b2c8a6e62700823013197d666270082301305278cbeccd658989e544837bbe31309d70f8fa8623a3138041345bb0a246111a1898fff85fe5ad121fa70b7b8587c3dbe0bdf051f85e7d67a21f8d66e88357bad13a6890f33b4b83cd1380317b8469a263ffe8a890b3b835dc2bee0a0f0bbb87ad41b1a8308e544c21d5ee118a898fffa422414ced289c020824f4d16eb2e16144c798c19e60af30b798ee1ca9820a330f19834cc17e61eab0bd5859ac18d609330495837a4687ec8890f3685a74193a09a317b78340b91131e6304f687d7416bacee104d164226127aff0955f8822356612a7f0ff84e01043e4e0aa70fb387a9cb50e0b3506c69503bee130d8d3d73b52c3ae130c010bb882f843fc216e70fe9a2c24154a1eb53c8a66c261b5e82b104f76ac26121e08054584c3254189afcb0d984e0104d16eed08c984c2ddd94a1e30986c6bb74346131fd30626b3cc30613442f6a587f42700821df938cca5f833a1380415dc07b4262cda09630fff87a0c13060d830b9f9911c2cbde509dbf8a0ac34a131fff7b0483255bc12c9090f68824ddd502be0904f372426f12e1fff6528a04241a7e173f04b78247c3dbef9e0c084e95c4f50ebe098f9ab99c3bc1308010fff832043d8e0a670fb3b45c3ec131fff450487b1c178e1f27055387e9c14ce09670fb387a9c15ce5a870fe98313587c18a098bb887ffda012ca5163f8bb0241a120b09049b87cdc199295714f78ab3c3d8131fff5a048247c3e3e169f7bf86d0262cda09630fffb2024177a17bd069f85afc3fa6d809866482a5c1b920875388a7202612c6b0090509aafc36013d7f155f8740263ffe1ed105cb87d5c2dae0c370f1b82cdc196e0dd70f5b83134d4d60dc947e87dfc6133eb7f18626bd343afe31fff0f6fa0ac43c7da7f1fa68acf438fe31fff0fcf82fbc18be179f05eb8597d62e1abf18fffa010419920c251374a55c57de2e5f10f9f9a2dcbeea30894020833cc770e0a3338b985eac2cd60ba306d18ce5c2d3a1742f2f8c59b412c6804158f88247413060d8304df87a5d3f0268b70b2f89a5dbae1b1f1d2b88325583e2e5717a68bb74383e309ef04cba7bc566e1bef18b51abbc3bde38041487867bc61b9282f0f778c2d9da8e1aef18fffb2bc42e7e093704b78247c3e7e08977cf0ab3c485a650c306cd85fac17d667990bc6af2c395e382f121698372559e20cd705d7827bd99620c4d0fd760bc613ce1e9704cb8245d4ae20c9541586b3c62cda09630fffa75c485a6d8f105de85ef41a7e0c5f0b5f821d43fa67114ec78c7ffd0082a0f10b9f824dc123e1f9f0f9f85e3521e3d4b12c61a8a4341e30c014020acdc4118216b705eb826dc10ea1fd32e82a01042cae0bd9177dacb8419e654c11dc3828cc16ae0bf3040283514687e0de91f838255dd4a2fd30d9b8c59b412c69d515ab88247413060d830b2f83135bae374156a58675c63ffe089704f387a5c132e0a975ab8da9ac189aa570cab8e010464d1e571e6e889a5b4ae3d17105f78317c3f5e179f0fbb87a9d62e209d9068b83725e2e3c67135356c5c78ce2edd0e8b8faa056ce2ea7130c382f9c158e71870f8b82ad58ce26a6b0f6ca0104184a1df93f1f6d9c613b21f352d43b99c700820c25258c719c6111a9a710bd7a7e04171a1eeecd38c7b6554e1ea71aeab82fbb54e3804161388375c10be1ea7134b82e35eaa21ed33f8b709c700829f8166388799d58e21e510f9a93f2b58e342d3064b731c7d502211f137e82e35eaa1d471860085dc43ffe17410fa0833841bc20be10ff085c24138e08a70b338359c11ce0ce70fc0859057f62ffb14fc082e342dcdffb186c68269b7f631ed942d882cd537620c954fc087cd42dce16c70fe98372485a67a390bf58786ca8ca0a8d734082e9b3763804104d3b4cc5fb621fd361d8a8ec545220805443082c9b47630af922ec70ec6154a1df972487f6c7008216e70f6982fe51b620dc966e89dadb1b63a5b10b63964559ba20ba75448a5a034b631e5128fb9e8e30b63e6b104d3b52c4176a80417d58b46c43fa659150b73994e42d8dd1b1c020abac42dce1ed305fc994e42d8ecdd15d5082e9dc5621626d758c33242d8e1df9514883295754268fd0b1379ac73f0216e70fe9b6ac5f5630dc9066485b1bb56380410efcaea84f22e0cc90b1382e9c2d8e0bd90fdaa5a03c5630bd94b4068ac63dce80313d7360ac6189ab3d0fe58e8a45a961bcb18fff834fc2e7e1edf539887e7b99631fff04b787dbc2ddeec30ea58c59b412c61fff53988220c13060d830b0987d9c19ce0cb70b5b8283c19de0c9f045f85cfdae6209d90f5aafcc41b4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96990f418260c117e66bb0f6ca51a33d338e99042f8597c3db2bd68c74cf5a64117e1ed96f0c75a663db2cb68cb4cc7b65a431e6998bef87b654231c6998f6caa2630d331ed90f3187ffd5132e299494c82af42d7a1ebd04de8359c2e6ec898c94ce8a6528d1e2998befa846345331fff6e4c824dd9932093d04db772663ffe8c99069f9bcbd99331fd3744c632663ffe9499744c87f4dc13194998fffb62642cce1f3f0f69a7e042ff2a688ec4cc24f42dceb5a8f44cc5a8d0131a8998ffbb29439133176f0b8f822fc12da0b6d5774824fbc133173f048fa6463813349e52ed7602662cda09630fffb5c64157a0bbd0bde834fd28d2d809069e8317bae33166d508cb8c64123a0ce70b5b822fcc05a94690bc387bac2dd60cc90f4ba4c64192a67996a5864c661a7a165ef18cc30042ee21fff628c823041a1209370b9ba51a43fba0d3d05eb8332413ce087506e48c91df3424542e28cc7ffd1232093f048fa51a532330d3d0fff87e7c3bf2fcb0c48cc30050c321f416a38834f43bf2a618d08cc7ffc18ce16370f6f828fd0c31de198f3187ffc2d7a1ebd04de8359c2e6e176f04b682db5cdd2093ed30cc359df96209a6c30cf48643f4e0c370b7b8307c2c3e0bdf061fa51a41a7af7a90bcf748661002d81906c085f243f920c2906e38365c1aee0bf70607a74242eee94694020824f43bf2090f4584aac24180a08770bdb9ba642dd1d819f1f482bb42ece08b7057782a7d17d20a5f4fc087afc3fa64d170efca1fa597d2088d05468237c1a920ab55e70a9b843c4a17eb04239b384155e769306648dbeb0fd38041040283014155e0a2f15038bbeccd71cbe985c69cb9b17d30c9506c6833250062f7095fe878fa610020b7168f485a0415c216e10f9382a9c3cce9469069e87a9d73d2e9e906268faec2c560a330bd982545cd120ac6dcf4c2cd43c06a9e974f4c24f415cda9e98fe9831357a62de690664aff43a3d31e634fb4833b42d7a1ebd04de834dc2ede171f04b682db55dd3e6e9042fa5ba43fa60c4d0f5ab1b832dd3c1a9055f79ba6192a9f81055f87f4dfed21e5106e4b13a4166a0d3d2169b19c4d22e769934a98d5fcf5b251893ba291504fbb217eb0bfd87fec113609fb05fd8211c3dd60deb5ca482a1c10b60c8768f0713a61a7a1df9058190b4c3d5609ab06d58223414661e330699830cc1a161ff306f482fa4c1d6785b42b07fda700820c970f9a9dd1b3ed397690fab836bc175e9469069e87ebc127a9b08cbb4e2da4192aeb6965b4820042f4a1fa50432834f53cd1eb6984008260596d30d3d4a3462da61002bd6904c085b5c1bae9469049e87adc189a0cc968146f5a71ad217a505f7b9424133e1ed378c4635a762d21fdd52b4837bddba20b8d1bb8695a7c612f9690fe98d2fbf2d3d96906268d2fbb2d334bf64b482a943bf28b08e4b4c2ed4d88e357f3b6c6c5a728d20def67d487a7c3fa60c4d6a58833243c2ede6986e4978cb3cd30def6734b3ea43d3dce698b5187f4c171a804106648785c1b921df97be48bb6c2ed60a330f2582e542f2a0b35054685fbcd2a651892eac91504fbb277450bf585fec3ff60bfb042387bac1bd60cdb05438216c13b60a7b0643af52328d3eea94f549e5dc10021fff4fd485f243f920c2906e38365c2cee0d770b7b857dc2fee0a0f4e8485dddff520c4d5fd47fea7bf52bfa9e0d48243bbf531fd37e8467ea6b6721fff47d49197b9f530bf96f5463ea73ba2d7a8fbd4f5fc43da6fe28ebd4c847d535226fd6ad4832553f02b5a90fe9baea537530cc90f4b7aea74ae20c2579d4833242c2df3a986648245c151a0b17055aa9b842fd61e1b0efcbb6a4154a42592bad7b6a700824259205d824943e4a763edad4c27bdfaa1d5a98b368258c184aa7f163f88260c1b06161305daa8c255e5209bed4d4c223503521f672d4382b1d4ae21f35062682b9d83531ed350c4606a63bf2dea90612a9423bd531ed359c467aa63ca2b6a8f754c30042ee20b410f8485f1ddde1b6a9861287ffd55521ed1061b878dc166e9aa906eb821d5dc519aa9cfc0877e5ef91aaa9860085dc43ffee729046087f4410620c31068482c243d8e1797049b87cdc2d6e0dc95854832553f02ea8104db822343fa60a8d0feb877e4da2e166d6e9885fac13f60bfb04838211cea2e80415f946c2a700820bd7043aabca4136e0c4d679482be57e530805060282d5da5920956d794c5fe56711cf298efcace24136e1fd339cc98de42c0de72984b187ffd36521e13069f877e41b6ada28cd94c5dc412c61fff4f1482d342e9a1f4d0fd385bdc2c3e1edf051f83725fc520c954fc0baa043c7e088d0fe987eb42ff61ffb040387bac1bd617eb0afd8581c3df6f129402082be4100a0c050f97b4b243f9df1298b3682a341abe742131f382c741586179d0f7a7f8a62f3e82b150c4b5fc33c53ae297714c77e5b451ae298fff82cd4b50ec629055a85cfc12de091f0bdabe7838c531fff0afba742410ea1776ed14f48a578520d970b3b85fdd3a12edc90b51a8623a4530801064087c9c12ceedc90b51a7e054311bc29e61485b5c175e1f1f59c4bb72398531fff5c14822354a1242d379c4ace243eae1e37059b832ddee11b8298fffa40a43eae1e37059b832dd44929f8179c4b40a74562d4b0c814c59b412c61fff59c4bdf254a120bbd0bde834fc2d7e0dc90fe99351d34a1f7c9c7c4a89254f920bc905e3a4c234f93177104b187ffddb920b050b8287c9c2cee0daf04b785bbc13dea50906e4a49243fa680410546831bc649e0a07060d826ece7ddedc98fffbe7242e7e0a670afb8787c123ef9e10f9fa9424192a088d6f787e7261b92b1c90bd2835dc2d3e099f528487f4c111a4842d8e4c59b412c6e2c90f418360c3ece0a0f064f826fd4a121fd30446a6a05d592165f05468337c1802324f3c4c87fec2e2a0deb3a8a87bec14421e210afa7ab27008267990b7587bac2f0e79e5193774b269f726b8b184478b261002a0c9054085a0415cea5090fe98223548921ea734a997564a312) (ReplayFast.packedGroup 4 0xd69904d37fd66189a093d0b7377d663ffeeb590f6387b5c126e1737055ba1d64189a09b70f6985fe43db2d288c3acc2f5c1a7a946975408276413cdeb59f34c87ffda6b2091f0f8f85a7d04b1d3598fffa456506b20883412c82cfb06b31fff5aac824fc3c3e1ed96b4ca51a43f3e093d0bc687cfb6ab3aa59612cba66592b2d6990f3185af43d7a09bd045f825b416da1ed95774725663db286190b2f83135835209bec8acc7ffc157a0b1f065f834fc3db294696b4c8317c189a6f2ed72cfc9656cb20b1f065fad1636cb3e6596b2cc2ddc2c1ec698f32ce19643dae0ab75a2c619663ffe9a59059f8787d68b19a59e52c8239df8b1aa59864fa096394b382590441bf163e4b31fff067087b1c178e0a6704b3b09663ece82598f6ca1863f8b31fff5a2c85a9c3dae0b77060f8787c163e0c9f69cc6d1670d320af9065282a942d4ac6995c2c85cdd3b31b859860085dc43ffe9b990fa08378417c217090f848599c1ace0b670673b51c54f321e5104b1834f554a20cd1048d85c6c3dd61feb05238301c18da266f053669e662d8e09d94a4c85a8c1a7ad70904d366e6707325b3949ccace65423209d90f8b6ce673752d3998f6cb47a327331fff049f8225c13b2ed98c1ccc7ffdcd32ad99049fa76663db2ed99ec30a51a35b33166d04b1be6642c3a0abd048987b6528d20d3d062f821d58131f999f4cca66642d3e9698ccccea6653d31e9998b77a5a635333166d04b183255a96267990b7587bac2f0e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8cd90bd7a7e043dde1fd30f6c9ac5c3bf20c25416cbf364ac961e5105ec8a51c109e94d9053e952846b363606c16cc3724ac95fcd9f8b88223588420c05040287b3d2522162ec66cc325419920a177018bdc2329b36bcd2b1982bf4ddd5c4d9d72c82235b1b20bc76b2c76366180217710fffb7d6416821f090b538599c1ace0b670473b51c5feb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa9d90f6882fc4138e0b970f1b82cdc196e8258d4ecc2dc43cc61fff626c828142c0a1e050482834142e4e08a7046b879dc3d5e09af0537879bc1ade0b6f0477833bc2ec6) (ReplayFast.packedGroup 0 0x3ffe95d905e485f1c2f2e0a770afb85fdc141e8258caecc2dc43ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scPropC 12 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 1 (by decide)), ⟨(sz.scIncC 14 2 (by decide)), (sz.scIncC 15 3 (by decide))⟩⟩, ⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107)) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 25, 33, 41, 65, 76, 86, 99, 113, 152, 168, 193, 205, 207, 215] := by
    by_contra hno
    have : (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 25 ||| 2 ^ 33 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h33 : (2 ^ 33 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h25, h33, h41, h65, h76, h86, h99, h113, h152, h168, h193, h205, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b12 b16 b20 b32 b38 b43 b49 b56 b76 b84 b96 b102 b103 b107
