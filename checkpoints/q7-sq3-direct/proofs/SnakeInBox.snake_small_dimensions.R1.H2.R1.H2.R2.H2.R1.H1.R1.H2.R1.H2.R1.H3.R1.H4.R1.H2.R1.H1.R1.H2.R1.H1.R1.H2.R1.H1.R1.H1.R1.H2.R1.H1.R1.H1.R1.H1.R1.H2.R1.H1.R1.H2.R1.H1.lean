import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 43432789811215)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 114908697059469)) (.fork (leaf 97316510998665) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 31338833158153) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128105521160359)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64324987412517)) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 101717107859607) (.fork (leaf 135802102669463) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 100617327796375) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 42336097181701) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 98531217785703672605851654)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57730333745221))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 119311039013061) (leaf 128107668971721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 61029271330887) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 122609439695047) (leaf 131405532717255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007239381) (leaf 121510599237781)))))) (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65427317907527) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 119311441748119) (.fork (leaf 118211661586583) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018385) (leaf 53332689952801))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230478) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695729)))) (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 112434676543674628493180980)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 66528440393833) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985951) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4260105)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4522397))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473273) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4538831)))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4456943) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4407803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 98967589650476) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xb680854d03aa01dc80f340fa707db01f78b9d6c7fc425023359abb05b4042a883cdc0fa80fbe2e75a14600a340a3602b682b5c0f7087ae6b9b817140b8c0b8e05c781f651f5e87d644630115808da86f5437b237b91bac06ec037703998b6f88710070b0461a479d6d010a9a075403b901e681e6e0fa703ea03ed80fbc5c6d453f015d815dc5ae22da0215340ea8077203cd03e9c1f6c07de2b9a22cb8b96c07ae454b815200a94078a47cb23e190bc83cee21220f618adc4846405c7024fdb680854d03aa01dc80f340fa707db01f7892241e8942b7211e5e39418b8b7f25b4043c521524152c0f9647c322f3cb680854d03aa01dc80f340fa707db01f7894640faf6e39a17180fb2888702f0963749d2042001ec30128119acd5d82da0215340aa2075403b901e681e6e0fa703ea03ed80fbc0fbe0330936fd0cd08556037021b851b8c8689034501a30670a8d560358036981ace06aa037aa1bd9697a0dd6037601ee11ccc0710a3115b4042a681e681f4e0fb603ef302cada021e681f4e07de2da515cd1165c04642da0215340ea8075603b901e681e6e0fa703ea03ed80fbc0fbe2e19171500f5c84442e24572fada0215340ea8077203cd03e9c1f6c07de2e1d01e29110e5c4745dfd6e2ada0215340ea8075603b903b9c0f340f3707d381f501f6c07de031733acada0215340ea8077203cd03e9c1f6c07dea8e15b4042a681d500ee4079a07d383ed80fbc05c502e302e380fb28faf6df181eb9b83e885e044396bac3c556ff10a8c5bf92da021e29099c0bcf02c212f94080286086aec16d010eac0ee7079b81f501f7c5c091116216480b23285e09408cd66da021548154e0756077383cdc0fa807225794837581c4cd2b60a3c5bee42a281788b680854d03aa01dc80f340fa707db01f780c5c58ddb57d5b4043ab03b9c1e6e07d403c521338b6ac8dd6037502f3eb99d5760b6808756077383cdc0fa807de07df013c40a4004442b97a2efcb780862a2de881e29099cb6b6b680854d03b901e681f4e0fb603ef0442d18ac0da7436aa1a280d180d7f06cb81b280b9b2476abb05b4042a681d500ee4079a079b83e9c0fa80fb603ef03ef8b6b0db9248c32317c1ccc873446eb01bb8151c424427480f734a6b83cee21000f6180dea0e1f06ff16e7ca7281ee209408cd66aec16d0112cc0aa703ab03b9c1e6e07d407df099a55dfe6fb209408cd66aec16d010aa20aa703ab03b9c1e6e07d407df16db80f709cba022b0ef805d200a0f4236a11802a28859134890401425023359b6808552055381d581dce0f3703ea01ba81c4c082744eb25f8ada0215340f340fa707db01f78151c3d86212213a407b9a535c1e7710800b680854d03aa01dc80f340fa707db01f7a9ca56d01179e1e2a09408cd64647817f4b680855102a9019c419cc071d03a30343c2bd56d010a9a075403b901e681e6e0fa703ea03ed80fbd6b8a080286086d8222098133c09a6074b81d340ed0076a079b01e740f4807a503d481ea8b2f2580444c70132415ac056c0cf9a1e150d3c8d3f435021a241a2e068c06a781ab41acc0d16035881b500d585b0d2d8c2221ebc0cf624a8de0f274290067c10c541e98079f36c38aaa0d24e177f2422152e0a96088583c9d1e5cc9085a5e8180851c21e56080284a06d3721044088c044a044b011300964074803a601d540eb0076003b201d94b2f25ae5442f16ba9110e044403a523a7909920545b02b0eb645c7956a05904319aad3b5ae22b9ca2cbad70413247b13566eb57a8494054701790adb2c2002c6e817140b8c0b8e03af21d71b5a4862eb57d0cd66aec03a790a40046d437aa1bd91bac06ec0395039fc0e50058405b3a2f780be206044677217d00c8c2e1a35c56046abb0074a426716a710c545a7942e281718171c046c43af21d710dea86f646f7237580dd806ee0395039980e500e4708c316a90179f6a860c10d5d802ce33658304357600b4085b442c8cab0aaec16a081d3c8520054b8c5f50dea86f646f7240b51bac06ec037701ca81ccc0728070b013f186ec86086aec017140b8c0b8e03af369d43ae418b80a8c5a7745cb811b11bdc86ee072389015308510f9177ed68a0eb88b8e60595a71030b216440c50170a0c108585061b85b4ac150303d0cd4da30460b818300ca40ca60653819b40cdc0ec603c083c180ffc5a3502321692d0992056c0cf9a1e450d3c8d3f43448345c1a2c5457442f168fc4b7a888703f822e3c0bc0aedab47607f96cbc01fd5171c28956a2ba2178b47e84942cae16466b14c1e454b7a8887062f07f082e30a2553b8407f06a5e018b83dac14600a340a3602b682b5eb9c56724b4528a3602b6965e5b0ce596f0fdd59e742e281718171c0b8f02e4167dcb42859eb2d0e1686d0efa5a181e3f0ee6b3eb5a17423803b3909936842b3e45a104264d9f0874783afc0ebad9761d6f5457442f1681d1dfc07e5078fb67ec151c58151ecf5a0143bb03c590fc28fc645475954acac967f5b02a0eceb3e159fa4ddb01112cf741ec90f628ed7b2ed076907a3d99f83ed01f61b2ec3eba0ef2d9781ded078e6cbb078d87ef01fb1b2ec1fb60bd0077e07f7365d87f355a94b0ce59d32ced23af80ef807e403f7243a51e3cd4bc0368356e07b3424fd0cd4d9d442a702a780fa4a89a0bc35b6608008c0f6aec0267c09a00e96076781da40f320f46acf504942cdc211c01d1e0769077301dd80efc59792cdea2e3cb0241de2ab5054576b712221c178c1de2a8ae885e2cd8214600a340a3602b682b5eb32c1001181ed5d82ccd2267c09a00e96076781e641e8c0f47060b1667ca9c6898f0264015b2c2041718171c05c803d0b65e079fd66311d5c07d203f201f94b31e85c605c7017201f8cd9780fc355a82b6522f1901041190b0a808870443119e4822841161eca14fac0f60d9590317165e90b8a05c605c701fb5b2a81fb2ab50c8120adb5e020b6c05ca05a7965510ad8596e47a301f900ff96566a9783d9ab2d4879903e901f72cacc303dabb05961430683ab80ee807e92ad9015187af56570b2b2d7316a5f015187935515d0a8c0a8e4b7b054605471515daa082460ab0f58592a2ba2178b1888b2e02220221c3d0e843e03752375d0dda8dd6037601bb80dea0e2706ff01c38345a591d2c9d83c780e920f16b235093f433521790b25e85e902f503af80ef80f4603f201ff0a8b63d9a0800d8d42c8c210281d8c591843a7214780c5c4c82027b2271cb0d655d804ff823185906d82b0a29079903c4a1792a46c1786c8c417903c8c1001181e866a6c81a18300ca40ca603c081ed50f228ccf431701b811b8c8dc7434481a300d1c0688035501a75406d63bcb1d8078412eba18b8990409ee427b2271cb1f08a3fb0d755d804ff83c39135c186403c421478118c05610a290400440b8f3b9ade563681e4c55355e77109109d203d861ee694d70840004984497b636cb02653941ead0d164cfa4f549e66110b82002303db1aa899f026854bbaa43581183e901fa41ebc8f16431701790b02607b9683586e610d120d4f0370027b95fee84d66ccb56232c5ea1f480fd20fbf45c782f1aa8c5624d09e225ba4443010f4839a06ea46eba1bb58d2c4116208a1616c8cf258672a86a37580dd806ee1ec30f3b8840042440dda21bd40e0a0dfe0497a68b409085898449fa12f408c404ac6c3209756c2f424fd09408967425a16198256562391d8c07f043daa3179a3e504588228585b233c962207b281ec20c5c2c822c0881e31099c25a943752375d0dda8dd6037601bb80dea0e27038701784abb04c8204f7213d9138e581304ff83dd9135c186403e626fd40ac297e23d0e86ea46eb01bd52dc42e3eb53412f43280b20e094084b405570259d1eec8462b029056e430222add3fc41e79171f5cc6131e04c802649614d1e3cd812ac47584e43e901f700f12d8128cf358404607a19a90ca40ca6076301e042156869e434481b80a8ae8cce431725bd849fb515d10bc583044438221882284116025621a790d120d4f16c0956a1171e060283d156a543c201d240ecc0f167b130ac732810af6075781dd40f380fa603f303f58b03c84c902b683c5db0255cdaaf0057366c0d1604878bc2a38a8ae885e022203d7d0c5d6046147e82e6147e96e2110f515e080085e427a4af3b899040d17024c224bd09ec89ee4373020d8109d3d760802860844cf02698134e04d4074b81d340ed0076a079b01e740f4a57a60793b5f5caf028b2e031701518afc657e503c2a1338179e4a3203d02ce190b8c07a259c7b4e798f322e3abd6424fd10bc34b1148b21e15171c05e41ec30f3b8125ecf5c1a7c04ac853f015d815dc0adf057315e090b9005c502e302e380f4487a06bdb2d2c40f0aba524317017907b0c4e902100109109e928d1706ab81b380dcc4f4704ff151901e5c8a8f24c60798abd481e550c5c57ac03c2a1524152c0798479732861a56417907b0c42009f5504a05a78212b5a7ac13c4af028b2e2bcb229f8152e054a02a4156e80f0a8f2e43cc355b508c83cee05c7486c8250273a00a4009f64384a38591bac06ee037e837b8345a578242e281718171c08de43d121e8108c4339112cf05e1aadb55041e7d04014304214600a340a36056b95d75133c09a604d3813501d2e074d03b401da81e6c079d03d283c9d0f2ab6822bb303cf9171e569d454bba5c85970111013ec8aee054b956e8adb885c605c73a52abac21d540fa407ad6a5e4679abaa21d301e4cd4beadb5574f475701d601ebcd5afadc30401425035760ae708411022301128112c074803b283a790ea0d73b2b9ca11108ff885c50236a1bd5237a739e15dc365d1eca0eb6aa2ba217ab32c1f81171f56167b281f5a080284ce23dd0e9603ccd4f68250213c4ae5684b1a8af04a0466b35760a8ae896602a6815440aa40aa703aa01dc80f340fa707db019c419cc56e342e281718171c0b8f02e401f651f5e87d6429015c290a3407b8536682318ab6eb65e37d955d82b838f002abd4323c0bfa55d80315046191ccc873646eb01bc40dea0e1f038e81c880e8c06f00687815e9099c078a42f202a387b0c3dcd27480f3b8a6b842442100010050b0805a042c914e50104e87b844dba66982f091ff221f42bd80eb0079d07d3956b6b6555b658ff955b61d2d53da0800d6cf440b011180eb4d6d2451b56d1ab68152f03a7413c5ac655b1509e20a362ac28d631abb0075803ba01dd80fcb54c6ad80875803ba01f94aa1a3d7aad76c7fc43a403b59a9783bbeab0a56a86b5ba1d2221f41001127ed5d82b54b55d508e00471023901df40f0407665e33a29f879dd3ee21dad54d61d6c0eefaa870b2ead3b04c902b681d241e2e078403c483c780f0b56a2acf205e02b4815a48acea078647af03c981dac074e03d6d54284cf01e76a82428d8ad10899e074b81da01e6c079d28a70785ab4321f4aa8c41001181ed5d82a99a267c09a00e9603a603b3c0ed2079903ce03d1ead9c3d180fc825c22add8f1e82f0159c90fa519e60800d66e42050205aa8255760a9ec5504457b01d600ee8077603f2953fead955861165c0b8f2b2c95949133c0e9703b403cd80f3a07a403d4c7fc82a681d500ee4079a07d383ed80fbd1ff2ac4488862b1e159350ffd58d2ac888af6075781dd40f380fa603f303c5d178f5506ac6885e8075f81df41e8e07da03f2958d478fc11180e90074c03aa81d600ec007648ff90bc7aa7f0c0f433531a58ac4656284329032980cdc0ec603c081e455a94333e82284116233f119e4a9ed54360ff9046a1ebc0f26076b01d381ecc0e9e03da83d9c0f5a05e0aa2f2c182afc03d7c1ebc0f26079381eb81dac074e07b301ec11eac8e9e076b83d9c0f5a25d8444387a1d0dd486ed46eb01bb80dea0dfe0d1681788aa7e85c605c701ec94b701ec6080284440ddf010f4088008860ddb073a00eb407ee03eb03ad80faa0fde077783dd90f3c0827437521bb51bac06ee037a837f8345a55dd234b554382e302e3837ea07ed505c87ec830423359184e0614031a018d40c6c0c6e033a819d80ec20762077f81e000f4c0fb707e783fd81ffe06120d2811ff0ab50550407efb515d887c85e40443879085e3d537854b817903c2c345d81047671398a07096abc9cc1860b54e3aad6956bcab5154c6171e54bc1f7f55ab02f20f16aa2ba2f18088a3efe0800898f026401324ab36875803ba03e9c080c0409078b3515d10bc4392ab24d59843b95597aacb151bccf9c1d200eccd4574443c08a8db2211c00e90077203be83bfc0f040ed643b322a5c7b2302220e9425d7a8af0af603ac81dd40fa843764264867cd1e2ed46f07afa221aa2bc1726a33c191413ae0dd607130515aa2bb55c40ef007e0aa7104452ab71541ea9b5541c3a5410050c1089a604d381d340ed40f3703d29552c6b18d504079f21480aa0e0785454b8133813ec8709470b2385d1bac06ee06ef81bf41bdc06fc2aa802f3c83442e5c172c07a043d135161d2e42178aa880f2768a70b2080f0a88871e7d550439d10778aa712c16aa6f0f5f6a8b1bbeaa9ab54d95cac8c962a9b86ed808880fdfaa690b2e76310f1faa1b0f67aa2f0fdeaa630b2e062f3b1882002303daa1a55174203010240c140f5e451b154601f7e85460317143a910bc552004438f1683352b9595a940668433f0337d0dc8b8fe1b9f55000cd55514459709725d8c4d631146c07b0682bb243910bc34874bb104f12a7f94be5aa0655040dda22a3863ccc90a77cd0b2e7b29248645970cf2a0eeccf2a03342b5ca5f2885e2a7d153e64874111234a418b4192c2e56376904004607a2678133e04d003a603b3c0ed2079a03ce03d1c0f4c0c162a71a28d81e4c85e12a2ba217aa6b41784a9760f266a2ba21784b78ac1a05471053c8794c3b60dcda6f99096c19a90a320ad712de2b52808882c1a1490ab9590f3c867e2a62018196fe086e4601721a245b04ef661b3c86d043448345c0d3c06c259a10b8f03cf21112a2bc13c4146c548f42e302e3c0f42879e6a2ba2178110e1e8743c22375d0dda8545037601bb85b02870506ff0353d0d5286aa4d1681a241a2e068c034f01b400d38092f4242024fd09408488024303cbd095884b412ea8259d0c08846202b127f882a3018baa38c3a9c0ee207d203ee01eb5146c546d3a45062c0ce8236991b4e86d5436b21a240d14068c034701a681afe0d97036501a349e900b1f02e686b8868063c8e093128a609e9349463cd0d3f582799f0835c21ae90d120d1706d3067427a4c2d1d168c85857a2d066a42aa813583b0e856e4281a337d478206820c0952d2430226738ce8418e0fddc128119acd2f942f4017b00bda05ee075f81df41dfc0f4703ed01f941f9c0ff703ff03ff812be04b0033814fada7fe0f676a008178492105414454b9506ca7c0854202a203e7d1f1ed4272486812001fcea91e42c2018a82216b13152c8215e00bea3ca911dc8fef82e281718171c0fef47f3a1480099c11fe29f50237d526e88a766470518028d01ef9099c11fe0bb6924347f3c3c7d151c53e0428d01ef9921a0fe7422b02e5c0b080b674727a1ca11bac06ec0375039981c8c1186399b0bbf248453fc851b018b80a8d4d52179e0f1f454714f810a30051a03df324341fce8b9702c211ff1666a85c602b8815d015dcdada7b283f7a08028709470b237580ddc06ea06f70237911be84604cd553b44315018b822168c56031683d9d1b4e86d4436aa3f790d140d170346035fc1b2e06e6036514f25177e348a42e31267033541821191e05e11a45217140b8c0b8e07f7a3f9d0a40058417bf34e441c8c86ec039401cc01cec0b6642e92186831ed4d501eced38802f0924206a9e42001ee68f6189d203cee212214d7052308fe742e281718171e05c807f7a3f790a40058429c881ef9a7280f1f454b813386762b323447fb131849fb36fd09434e2e08ac36bd45b3a2bb81c9e91bd91ed0aae27a394dac2b7424fd177e49081aa7908007b9a3d8627480f3b88488291847f3a17140b8c0b8f02e403fbd1fbc852029a2216109b7e84a129ad01ef9155c4f4702b734d70a6d0056064ad498c8335217d819fe06044334297550dc0868906ab01b241b2c05cd9ee70d6e67c98d6f822b0daf516ce8aee0727a46f61e3c13c40bc249081aa7908007b0c3cee21220d43c6b188fe747ef217140b8c534367d502f3c78fc1821a654cf49468b81b989ea81ae2024c2161011de0ba6472fa1cc10e628dd6037601bb80dd40e66072301ca40b409ccd45b32189a55841821191e0f1f42670daf40b0853120302217d8a0fa865802e92397d0e60873146eb01bb00ddc06ea0733039180e520e77199b9ccd849fa16106d7a07be66dfa12e012dc056e455b94c190cc2055ea0f90f9f42a48c4c511fe048007c7a13586bce865802e92397d0a3c0dd62097093f43353280ca45885e902f502f5c19bc0ebe03be01df81e8c07e403f303fd80ff807fd02520253c1eccc11a451b018b80a8c0b2e2967a1714171c0fe642f094b481e3cd2c742b4018111b3c868906d314a2e951c13249e9299c30c0952cd29658f1e826481791ac641250a58e856802f0b58c823201338a5528576054b03e390bc20bcf295e03f99171d13f60802860845a782e5c609c8584112301ef50aaa35150301a17181fdcbcae162a888b10c4c059225680827a94382f3c8a028b9702f094a601f3c8c0f42c2141ec1fdc85c60301a1b450c1c868c063fc337a945a303d0b0821fb03dea18390cc009ce1e80219a109ac0dc652dc84f4830221b411a2e06e227290da646d3a1b510daa86d6434481a281a2e068c034701a481a9e06ad06b301af00d8c0d9e037001ad41a7e0d57035901a34a4da8ad602f08604a92a214890a42a8ee5a5e84041147e525e293103f99a473497608008b8e02d6a20bc5834700020042e5c2edab222083781bd51bdc8dd6037701bf68a851405172e524307cf22f3ca490b4bd0808228fc94e80fee42e3227287c7349110b8c05e10c07514f1fdd04005a68b461c138e04e607c7210390a3c0414291c22efc9ca410050c10bbf548378209d20e888bf0c8e2375858b88626048b2ee18200224fd0cd4d14d42a702a78153e0550075381dc41dcc079903e903e981f6e07dc03ee825380cd807ad633ca28d80c5c054605970acac0f12d1a60267146a81f5c8b8e05e7947800fb09fbb4bdd865d00c700f6f451f947ad1b4c8da768e601a240d1419bc43520353c1b6c0dbe037003538187c0c9f4643147b40f94abe9429207f79080529bea30e05e12a2b0c0f430724811187c06dc4cde2345c0a9206a903e522739a68c16d8172c51c046d32369d0dac8689034501a381a9e0db6034a0357c0db4068d08308327d1ede8a3f28e421524152c07ca68c387c28200266f135668c3e25e9a321d08281fee69c50c0f428f07bad181e8adf02a482a580f9487c268ad0327d0c7c060e461f05dad0dea88c606eb01c980e5420b242d31a4185a7945e4172e51a50fb105c8563304ce28bfa15d815cc0549054b09a58207287ca43e121bd90dd8071028c3946310dc086e146e321a240d14068c035a01ab80d54518b51dd05e16edb186d5b0003dbd08acd43608008da646d3a1a240d140d4f06b301ad4f8341821179e3bf95dfc0161043b866f20c1085c6158c81338172e516c05e7866f10a3c1ab343130c86c35e26d1e0a920a9603e521f09a2b40c9f4902231fc1b4c8da7434481a281a9e06ad035a8a3b930dab60074c1040046db236dd0db8868903450345c0d680d6703549f0686fba00ba80b4a749a47af34849fa303d0cd4d106460b818300ca2065206530329c0ca80ec603c083c181fac0fff030481ed5146c062e02a3033390dc086e143712371d0d12068a068b81a380d10069e035a035f81b2c0d67034e867cc68f8a8954597017140b8c0b8e03fca1fd5a23684a105f701785a34410012156d11702f0a58a85ff1444c0f228584a2211ae227a40f21824c41338179e2247283d83dfd0fa08aae1003a7fe4090929aa08008c0f6833a2bd80c1a0eae03ba01dd81f9e04060204818281ebc8a36031701518a1d40fbf45c782f185cb486c0436121a241a2e069e0368067cd096c2cb80bc250d803f0a2e38a1b2410043352263c099019f34dfa240155de20689201721b81346cd3be21c42d3ca18c898f02640132433e69005478b21a24172e06e00334343241f8c85c63a250584283d819847cbc1610a1840fc642e4d0a3849fa19a90b8c2f2f28368327d0ca08cdf4643089950dc88dce434481a300d5a0d660366036780dc006ac0303230390cd289fe1decaee5c12dc096f1b32a140d0a4acf020cd4d06b284f03e5d0cc332020a60507b078b34224127e866a466fa1b910dca8689034501ae00d980d9e1a25a35bc0c0884a11dcb815b90a1815820cd48cdf4e10a1b910d12069a0370019a10cd285d81b32a11e67dc4bfd4334cbfd4334410050c1084ce02a482f3c77f2bbf802d0329d10c4c0592057392b4096ec209e0b8c06415e61065e02fb090a1486e19a208008c0f682ba267c09a00f26451b018b80a8c356b46a7a1aa90d12068c06e3017867b141001127ed0034447011201d1e0eaf03b083b1c0806080e04a301d3982288a36031701518165c503402f08f7346b1884c90265010e89fa00c9f681d08fe4335419a90cfc0668437021a241b4cd7f60b8a05c605c701d751d6ed01544c70132415ac060203a4b3a400802860842c202f3c957c224711dca88b11d3e862602c90140d95a004d60413a1d4558aa8a960573ac738200a18210bc2058428038f36c0e9284ce05e792af84772a22c43130164a7dcc19780bec06684ce434688200224fd9f6e84700238811c811ce0775077f81e080808080f076b30229146c062e02a302cb80bc242001ee68f3b89f70076667e42132808744fd027ec090ec9faa077945e782e5c0b08359767eb2171817fe0ef645db32af8162c88b21b2ccf931b2f24366b7d0b8e064fae8bc409ea633745b0c0f436e2345c0d5206e2027b219a1188c80c26b1885c502e302e381dec87794267010050b080bcf255f0c7cd0b40859202c892b4260c413244974f8f49db285e40547011909f52cf9f476ba28d80c5c42001ec30d53c9eb936fe7b2807b04317028d89e92bd861e770345c0dcc4f5468fb0b2e27a00d631840042441ee68f6189d2005c605c70f3b89e893e3a0d12068a03700369c0dcaf39e9b7e893f425093d709f0886e4434481b800cd0865e79b7066a67b0b3d9c4840066a46ab035b81afc06c906cb017349ee64f76122206048dcc2a310855b0c020800cf470557027f80adcb600043b2243c0848243b02ee219842b0436d90db88689068b81b8849b019a2080084984d17811e09ea8103a0800cf49468b81b989e9c4f5427a406b892f041a210d1a8689034701b800dacf39e0d34869d434481a381b4cf3a21a2cac8e086268be9b7e8aae24c6856e8885a31581b4ec9550dab0518051b02b3c6ab08f5f03da01ed89e6e864c8ff9093f42503243472d287b142e2817180b08045603d922318795c2696162a8a33c08da86f5437b237580dd806fd0382038981cfe0de60394068b49dbc07ac42b093c141eaebcee277da2b989df24f0904b3a12f4095884790497212107cbe8c7702f885b5849fa1281095a04b49dd504014304215609dba05a142c901644104e86164241b1f89e7713bc10d3c8d3f4350a1a241a2e068e037001b501b9ef372127e84a06773212b40968055a02f9012b18dea84867c95093f42502259d9bb284bd0242012b108f224ba91e926320c10ca2b030b2138134741784921a4c52676823b5d1d9c8a361a8782f3c3bc533d1165c4ecc42a32406a75093a6c9d40b58c5a3b815c40af004ce04cb868b50b8a05c603c323c5c0f1c878d437ea1bf91bfe8dd603760377c0dea0e27070f13a9c0f108661033421b810d120da604630d41408dacc914210994092d3a115808d0194044ff8277828a418b920353a6c6b1885c502e313a69ea9c28d92034d1dc840042441ec3090199b6e0bcf078b81e489d1c1e360d5acab50d5d4e0d671593a0508ac08a7022a810059d048857028f0d39d6a0627fe983010060940ce784231011800bca049266dfa1be5096876aa08d886f5437b237b91bde8dd6037601bb81bbe06ea037c01bf40e1a0e260395039981cfe0de603940391c1c7c4e5703c42303d0bca09274330810840cd086e06648a1a24139c4b220802893f4250218210a604e2c04b3a12f40988091f02562209d0b084e40030b3390c1e1cb1f8463b02e7c2dac1400155c09ff9c7f4d410c11051e066b338cd11de0b9f0241816d51e1ecc94026b033b90cfb29da0c10842058fe830dc0b429a1e45bf8a2e825a4dbf825023359156e0ade02b8015c8130e056e481ca1bd50dec8def46eb01bb01bbe06f8037e839fc0e040e3e04b3a11549c1c8ac61a88833b91e1c8be702aabbdb82eb0926a7032229c97c806ea267d819a10cbcd55a0800858426dfa12d09bc607884330819a10dc08dc6434481a300d920d9606d301aa80b9a4de9028f05da5118c06f546eb097b56a0a05f4027b332450848176a156e057002b722ab81e1ca8fe6a2504a066ed22adc0ae0056202b72259d155c28fe1e1d08c602502182108d886f5437b237b91bac06ec037701bf40e080e360733039fc4bda872807238259d7cbe85f105b3a16d516fc063a02d0ad53830b424fd09588bee03022d1a11a2e3b0243712e7d8200a15d815de0adf057302f3c1e2e079203c6af2b86a062696162a840e50dea86f646f7237580dd806ee06f381be00dfa07040707838980e2c0e36039501cc81cfe0de6038c81ca01d0e071c26a98209d08c0059226bd133ec085c8669432c1360908aa060842c2017c80b4285b55f20953f82502182112cebe5f52f7016100c2c8c4e0b430401442b935d908ad34ba127e84a042fe817940b0805a166b22247c12ce84b402f9012b19aae0bee05c3a18110bf8867d760504a0430421531148e092642620f918170e861666aba1864185e0b9f14bd060842d0a16d50c4854fe0802881e0453816189a50cd294537014d89a6c04204250218210bca04924231013109a7c061642c8816850c482e1e0c108619061b818704bdc05a142da22dfd125c12810bca0b9f0249216d508c404c42696827fd2fc4182119ac8c77063b2ef582f28927a68ab349409061532151e0a460250218210ba20b9f024082d9d12ce84621f2fa13194bdc0b7e030b334042d0c12810c108420667fa2a3c148c4d0402d0a16440c2c8c37030e09e196a9625ee02f90f97c4b3c182163fa172c46270189429f41531137e09ff046334fc8200a209d0842046002c913245138ebb860940c6871eca01e310fd887b043f001fc4099c0a360317015186b18c2441ec3017140b8c07ed6645133250aec0ae602a482a58126c1039547c81f310f8886f6437601c0899940967425e8429d0cc205560334215b90dc0855e3747045544ab0401449fa12810a3c2c55081caa3e4104e86f5437b237b91bde846006eb01bb00ddc0ddf038201c341c4c0e7f038101ca01bee0e3e2651824dd091a091603e62259d0968045502f90a2dc521e04ac5ed90f768250212680ba0048005cf811f80f888967425e8f97d214e855602b722adc74508cd6467b833bc2bd410010dc08dc6434481a300d1006aa2fa90401440f0229c98c205e602c4823fc0a3d31fe1a9ebdcb0d552ff40cd104a0430423359191e08df437aa1bd91bdc8dd6037601bb80dfa072e06f301c080e600e7606fb8173898b40420449ba1f31122e0967545b817c84f0e85d4461bb38482bb0152411be87cc437b21bb01bcc0661033421b811b8c8689034601a200d54c832988e358c428c028d86ab08ed703d8ae5a50c54062d130587b08200a18210b8a05c605c7930581ebe07b403db03b5c0f60878643d8a1ec9099c4c1d440f01618114e4c1e42bb02b7c6436a696081ca42350b220616437aa1bd90c320c2e06eb01bb0343c8de602e002df808408499023e25ed99c7325d8200a1610957c222c42c90209d0a3cb15608028608451b018b80a8c420021220f61868ee4a48255b9300d15fc0aff07e3a1f890fc085a0428f3caea5e401fc90fd887f603c6a133897d488ff05878ce150dea86f646f7237580dd806ee039701cc01bee0e47039c8c911093885a045df05ce8200a147863eacbe20413a1ba91bac06f5670b060842c90118011bc86f546f7237580ddc07260723816980b40b247458701890b96410050c10906f0413a118020e8991c46eb018900e4c05a6648f060865cfa15e0099c04cd04cb868b50f18879203c7299980dfa86fe534b0b1541bac06ec0e66a1bd41c9e0e5625d4888b10b0a0586030b2a4010c48046002e1216c0236c10050c10859102c905cb1104e99400617068190b8011b608008401433532d080fe2078c43f6b2dc49700857602a48b1540f9888274210819840cd086e046e321a240d18068806bf01b241b2c06e40355010390b9a1fe144e7499b8200a12810a3c1039562a8a3e41bdc88274377037dd135c1ba994dc8dd6198aa1c0650cc1281114e08ff02c492d8008d888df4231015d89454093e437d237580dfa072e04b3a1739af34182119ac86f5437b237b91bac06ec037701bf40e5c0de6038101cc00e7a0df70210224f909388a9625a381738174e8ba6430e019e465bc128109183dbc04b3a899c7bb52af195fc07fa02c201005965a881e047f92cd9966805a0655eb21b9832a15d9ab5418210c4c172c430c830b865768576644905d6112381ef1964e05a0655e9af18200b2c2d1bac06ea0386838980e5c0e660413a27fc0b9c042c042b010b49620049c46fb21bf10dd80ddf039801c900e74cd2a090007c642aa815b9156e97e208028608437a81be80e44261043130cb090aec08de59c88215808c2a4020802893f4250218210bac0584112392af80b40a3b942c88164895a00827437521bb51bbcac5546eb01bb81bbe0576037a81be81cbe1b6a46ff03978127c861006178173811de0480023f0174912ce8bde025e811880958846c4226812e5155c05561edd06084453823fc9588172c430c8c7f565768de642bb01bb00dec40e60c108c8f0308083190c64b1fe0e613cae42bb3bf883c901e390b084a14028f4aaf8351235190d12068a06d301b900dc2f39e185c5cb20802893f425021821795c2696162a840e560ca85a0437aa1bd90b22059206eb01bb00c2c8827437c01bf41c4c0e7f03a2037980e20061906170229c0840a7864d0f223bc12ee048305ef017c40b800b7f05bf0259d1e1e86045a61097b5097a05f60493a12b10a600556253b213581e1c8a174517a15d40a72c75e0cd4a5fe19bf203d4231011803280307c408f04e93fc306ea562aa37580aec606a08028608424e21be91bec8df7437e237580dd806ee06ef81ba81ccc0de606f701c9020729ccd42bb129450b220592030b2209d114ec7f60802860842d0218600b0c06164413a313808c0648e080284a04209011d008ea08ee078383b390ef0877a4267012710df48df6437e237580dd80ddf073301cc00e48073a66990b8e051b018b8522c9b2f0d5906b6daf0c89b4304412810ae00ae702bb0f66c402e86fa46fb237dd1bac06ec037701bf40e040dee19cd8259d08aa899a692cd4c62e588827430cb2bb8200a1281445a872247232391d795c8dd6037601bb80af00570057381ba80dfa070206f7347a8200a128109e249064209011c008e80475023b023b81d1e0769077301dd80efc0780078303c1c103e49ee1eca07788597125100eda851a02f092420939a8a7e0547015080a880ece43b823b79921a0bcf03bd273c50b0806fa46fb237580dd80e36073301cc0230c0ba75ac688e9d196c0570146a8a77a100109107b0c494e24da03b39921a0bcf03bd273c50b0806fa46fb21bf11bac06ec06ef839980e60072408c3098b1168e8bde02e28c0e823201480921a077a64b603b79931649ab1df8396b8335217189334910b462b0369d0da886d543450345c0d180d7f06cb81b980d9405cd21800cdfa4c601dc1931e8aae21302708485a884861a2e0197885bab4de0adc8ab792b30abe79b7066183f1062a08c32a4611ccc8e67439a217181bac06ec037703bdd0dea0718071381c380e8209ff24b9815b9156e33ae5a56a15d009f014b2127e85540557014b90958c2d4432f3cfa82920155479dc056e455b92571230c86300733237580e0c070904e3027d992b404ea0ee1495a24ac8770a4a3093f8e8a213a80e129c5a0a75068a0346035fc1b2e06ca02e690c01027c24fd152e054a02a403b391dbc87705e770d3e4586012b2147c4936453f02a5c0a940548076723b790ee084c902f20f3b8921a046490d905e12484124340ef48584248e218a822168c5606d3a1b510daa868a068b81a301afe0d97037301b280b9a491f076722f3d1d3cd2290b8c430079b7490e42e2817181dee845618ee246191ccc8dd6037aa5a7849fa15580958848679cb3969523d0b8e21b18e5a5202490118400f18a0ad83d8633e745b1428c014640a340a3702b682b3c0ad40ad72402a17140b8c0b8e05c78193090372382878e3be047733cee91db060844db8116013ee8a1744eba25282002198409103c7a4f44a19a108f406e0434481a200d68040e44238534a46d03dd91efc07c007bbb13b03de41821913a079e03f701d680faa0fdf03f883bbc1f7e07ec43f6a6fd40fe004561ea90b55c58aa28cf0236a1bd50dec8dee46eb01bb00ddc0de7037e81ca81bcc0702039c868b49150078c634b122b4915c8adf057312089639e84fa0322a1fea4551ce7820a026dc0b1306320802be57104f0401425022a5c5952bd9e145b8209d22243e4904b3af91973b520a40c108cd66417921a90ca20655032b032bc1d8e078203d401f740fd407fd02f081fd90ff484561e570b154118c046d437aa1bd91bdc8dd6037601bb80dfa0e36038c837dc90f20792454ba00ba438896dc0f92bcee243601f4509d4056114ed054a02a401f250fa2bcee02440f398f44d1fdc8ff03d7d5aa40c88815be054a02a40bf89177e4847446305da50dea86f646f7237580dd806ee0375039981bcc0e1624112b2a852b487f503c6a1f351fcc07e1079f83eb811de3cee3d13093f43fc81e390f9c87c643ae83bd81fdc0fc603f921f600f423cee0f44a19840b0804790334216850dc08b16034481a781b2cc76e905687f643fd2f2b9eb4d1fe06a911ff60c108cd6431a018d40c6c07f44d1607f88200a1821104eb1cf44eb019143b4427de08028608466b22bf80b0007ba47e3a1f890fc088c6022b1083908da86f5437b237580dd806fd0394068b40b688cf6749145e623fda2bd81d5e077503ce03e980fcd1ff20bcabf8a0bc31bda8de08b2e02f0c7d185773645854b813388e9ca6cd23f5a461954888b3f039b213e00de2102d6cdf240d0ece21c250e148dd6037601ba81bce0e2606f30c795167c059d23ee226dc884c1005104e89d6045f810b9288088d74e7184a9d122c0a2739c304004607b1e3515ee057c02be815f80c1a0eae03ba01f480fc80fcf03f5010180812060a03dcb0cd88f7847511e2d049423d0a2bb80a900f9763d381f854d200b970bb6a16104c7e86f542f2837581ccc066102440b14c401485f51f8d45ed03342deb5197c06e45a15c02b9b228d7b86cdc07e147e3273415e5e0d9f436821a281a2e0d2606c701a401a6e08761744212610c922c924095478647a3043a51b3c868906d30442dcb4c10018ef84769440b83bfc0f04076c5cb4af0608ea21d9a0800893f4205022380892040304a30e5a5192e110b46d321a240d7806c6036603678160c0c0e42d705f0a39e833598ebc8ce703d401f740f24b96958df818a886cabf8a8e94475443d301e4172d28a97031510d94179e3bf50fe946f643ca21e11152e04ce05e784eec23fc1d9c49099d13849fa19a9153e055003cc83edc1ede8789454b813386d7c2a440b3c04fc849fa19a90928471d454f81e641f6e07dd1cb4a18a822168da646d3a1b590d12068a034701a680d480d6606cf01ad40d1a472042a5015200f84b69843322bf19b238b6b436f81f628e0646f643d301ea00f28b6451af703cfd8bda366e03d0a73415e5e0d9e46cfa1b410d12068a068b81a780d6806e406b3836bc0d2006a95dbd0548237b21001080a04080797a99948df08689068f021d92d5c1a780d6879ee77d0e5a6094084560bb6a1bd5404a1bda127e84a0608a1045882344692457702b7c15cc0a9702a5015208d284679234b11aac0f18879e03f883dd90f88bcee1c2623158192c110b4ddeab9591b4c86d4436aa964117bc0689068b81a300be806a406b301b301b3c0d3f035907f9878c42f2d15f721fb10fda9bf51ec981158227aa8fe037aa1bd91bac06ec038111ac077e888ef04b7012f1e68414980be0892e425a012112f6c1001181e866a5eca218b4133e04d0026901e111e5ec02d066fa1b910dca8dcf434481a280d1c0d66035a81a8576842f180bc81e321f7e8bc68cfd05e1233f11a311f6e07dd2329467aa34211a1c8d0a87a81eca07f183d30f6507efd192633d51a017b2887a603d4467487ef81fc633a41f481f7eac1b2320ae5aa33ba1e647b281f568ce807841eca078c82002303d8cbe8405060b01e790c5a43b721db0181947d88689035e01b001b5c0db6173aa2c1c6d3e059842dc402e9eca03dd972d2862a0885a72d439740da643448367878c42f2d0e0fbcc4824a11925127e866a454f815400f3207d204a3ba8682002303d8c708af702be03efd58360598436021b091b0c8689068b81a300dc80dc61bf8866882002303d0c1084ce23019181d7b28862d04cf81348080a0408079fa1e5108ac2ca9631009f740f2c89b618dd25235185c09d77129093f432c1183c181c8606577c225b88c2c8a4f572a8d6683cb2d995136c05581b3d82fbc675c1e861b3e86d043450345c0d7a0690036102c1dd02c1e781eecb96943152ca9a2f6917f90c54062d16548f76833421001181e866a5cb4a267c09a4040522fa2e7a46cf430390c0c8bdf0dfb21a241a5e08f62a3306e0437121a241a2e06d0060726fd83034303d0cd48c170306019440ca40ca6032a019b40cdc0ec603c083f581ffe0f7f42f08333d0dc086e143712371d0d12068a068b81a380d10069e035a01a941ace06d0034e8afc4181c860643e421528136c45b803f82b1d80f2284ce0a46a271c09d47ce2127eb6451af7040b42ed207f54f1507f98607a19a983de8b2e22aea305c0c1806510329032980ca8066d033703b180f020fd607ff8182419ae456222c2a2a5c0bc23571144aa18a80a4004ce05e7914805fa093bb03fca7eed09fa9ddb431c01b411efe8d1704db01b880f908544199f0791426481790151c27094667a18a80dc086e246e3a1a241a2e068e034f01ad00da0069d0607214808ad2456f0eed87f9849fa2e587a9607f545ef8d190256424fd0a94054803e421f4158601e42095905c502e302e380ff2c32b0feb04006285914348a8e454922a7a20581d8e454542e281718171c075d61958eb782003045c89d6840c03c11144dec8c3a581d9f13ae1d5e077589d70400449fb145d111e0449025503b1c128c04a6228ea2a5c0bc2452844c7015a00a400bcf229001d750bea4529075ba7aed743c910b43240369d374016f2172f10360a4004ce05e7914800eba9ddb46cf259ed8384c7d5172c3b956a6d0749426481790151c2f3461002f0ba08b913ad0f043c67453f02a5c0ecc84c902f20f3b9b4ec1d841dff13ae127e866a42f4817a81e8c07e403f303fd80ffa44ff07f322e3a27f513bc0bc2060346cf2367d0da086d1434481a281a2e068c06d3036fc0dc406dd0885914f82e28171886563fba4d190ca6822e448a44c701320099204ca02b402b580ad819f3434f234f91a7e86a1434481a281a2e068e034901ab41b6c06e9036a0373c899685c502e302e380c0443711a3b91299ec3512788960c4c61a3b91298e2a41001181e8af6057b815f00afa057e030683f3c0fd404060204818281e2c87e1454b81480172e268c19e0a2efc6884744a89508af607e781fa81f8c8f1643f0a2e5a17c4d1dc7c76879c03d401e114ac20794479fa2a5c0a40d7ba892044920d5aa1e700f4c07a803c2295840f428794454b81481b3743f19172d0dc60cd49fbb4e892192019bebbd93d4b04004607b0cd4886ac44042068267c09a004d203ce01e980f50040502041110588f20b960f43066a42db07eed3a2c863806cf2367d0da086d143ca21a240d140d170346028f80d3c06b4037201ba01ace0690035481b7419be864105f78327d0c54445903c2217905da0bb26127e84a0454b8b2383b389de60384a37580e080e36039904401179c065e068321578157e0f2f4256213a809680967448b81184c68c2e5c79fd10f0887b0dda77dea47a172c3f1a88628b9703f0a17845e5e436514811bdda1f0b100888608af602f0c40382002303d0cd485e117979100d1f9e07ea0203010240c14435b064fa19410c821bdd03f0b10341e2c8a8e0e890337d0dc88689068f01a540d3406cc06cf030390c0ca91751e0816e408ca21da152e0bcf02c20efe0168e9186539b2ee541ccc84cc348b2f2d523d079c03d301ea087c80784454b8178487da9fbb431c103bd0f28862a051f0b23839741de60ece21c251bac06ea67251ddb46cf2367d3bae8689034501b901b5e35be0c7305e4179790ed4dbe41001181ec38944cf813440f3807a603d4030580f4285e121d1218a8874c43a703c230edc1e7e858421e5211904cca052079712efd184510ed46074ef800b42859102c905450379c84fd463b01c29792e86ec022c037980e5005b545cf84209a432ef841b3c8d9f436821a240d140d17034f01ad00dc80d6706d781a400d5206e25dbd0a9787470a7e054701e11179f0e768738c14f453f02a3881f81e1277f0bdfa1e7e858421cb81784871e838e14fc0a8e02a201e110f2cbd17424010d9939b5035581ac42fd5332814804d18f2e2127e8c0f61ba90dd90c14437142f202a3886b640d5619d830390c0ca12d44b701a240d3406e011e4892e9df7bb98a1b090dc40bc2436548090af607e781fa81f8c8f16454b82f3c77f02f7e539b2ee540998d4da18ac435b0885a6739e3141790151c4350462b10d6c8400bc3208008c0f457b02bdc0af8057d02bf03f3c0fd404060204c336849fa303d6a9eb576030510cec181c86065096a835c0d121bad434d036f80dc004c104bf019a50adc892e452706598368abba40d1840fd036e8c9f8315344282e281718171c05c8219122bd81f9e07ea03f0a3f194d1805201e570b55c58aa3d4b4e66a2a5c5ba0b2aa68ee42f5217e814800bac43142185a2a5c0f1c878d43c90b55c4d182caa67290401430422bf815fe0f1743f123f1d179e3cae0b410608466b2f5dd0caa0cae03c921fd90ff4b1bf02670b15595ac10010bec065e4b15079c03d401e111e7e87a1534602a5c0a40f52e092805e4054710b950f3807a8079fa1e854d1805201ea5af2b85aae2c550e66a1795655424fd7b9a420021220f618859884a1216942d4820021b851b8e868a034701a600d3a092e562e892fa102909d02b7417e48500c2a25a3421a24197cecbe127e866a425630ab18544855e065f015b90aac04b805570f4757a1a8604434481a001a4e06a606ab035781b4c3d10427f0442c5a6e890e1ebe01b8909d08d17036e107b8327419a985448cdf437221b990d120d17037001b500cc2b4de127e866a613ea31582216a04f46d32369d0da886d5434481a281a2e068c034d035fc1b2e0d3f036501734850004ac6143a1a0819fc056e42ab3d1d849fa19a90c0884b812eaa15b96af8b0a2127e84a102fcb44b849fb09080adcc2664250909d10bf2346860ff344b849fa19a919bebb02037221b990c088689068b825f80d343ca2449722939b32c24fd84c08556025621a790d12f5c6127e866a61278337d0dc88dcf434481a380d3406cc1e8ea1a84772e04ac4302212d80bb024ba0cd4c248434481b307a3abb97067f0604849fa1a78095884b883f306b860ff06ba8200224fd0cd485662102908810d040681067f82af80c08a921437021b850dc48dc7434481a281a2e068e06ab01ab81b5e06dc1a3421a7413fc064e52eaa25b8125c8846043b2d80031cc24fd0cd48cdf437221b991b9e8689068b81a380d3406a41e5121a840958b665423c8f4cc6d1497fa08028608457f016000fc487ba422b0ccd535ae2d9e127e84a1055f81304760418121b3c86d043448345c1b4c06e403713ce782fb06049490a1b811b8e8689034701ac00d68069d0290bd70a0e6c1b7831ca89951b5e865d034501b84334415b033e6869e469fa1a850d120d17034701b800da80dcf833f04004607af65115ee057c0203010245cb4b3c3036021b090d120d170368084b50a8901d6181e866a460b818300ca206520653019500cda066e076301e041fac0fff03048335c0fe08b8f031682f184feebb960ccd4114208b10468822e05e120a2819a9833a856c0cf9a1a791a7e86a143448345c0d1c0db6037001b501b9e066860cfa2e3c3586327e0f3c0fbf79cf418803cf03f7c0fe207e007df8d53c0fd8a91e42e301fb50a402d5713818b15483168a7e7deb3ea308411e4c602e21251f1fc2e3c82ea3d94572d21b010d8286c246c321a240d140d17034601b901b7e06d006e3084b50c0c85446b0b04004607a1034133e04d00268813480f3807a603d401014182c415a453f015280a90357603cb23cbd805a414f1071acef83b72855c0e03903f464fd055d80b88494822541544547105383c25053c1e7eb3be03d0a1481e35503be080415080a880f2f43cb3052181df03f21e7eb3be167d07a183150b06c4ba4110b46d32369d0da8868903450345c0d7006e9069f81b9833e63d9407ef81fc40fc0348a42e302e380c9407ed43f6214805aae2703162a8793114fc066a42a5015200f8887cc466fa32f80abc0d0642b7217e40aac429e1e8c07e41eca07ee87d33b9482002205e045410010815023208008c0f6047a1034133e04d1074b03b3c0f3807a603d401014182c079e45c79037181de40fc2078103f44806327e806419aa0ad2054202a2103741e5e879643ca21200147c09b602ac103b15dd2b9b20b6c2f2f1fab0c9f866b213a813ec87094385237580dd80e7f038c8297d47e2065a064fa33b90cfb00ba0c704c6e1e7ea0e342800cef80f4285208185089e8197066a58450bbf4193e8c0e43682bba41a2e402e4371268d849fa1284613e309612582c23d0d5aaee90344a12d8267017285aae2c551381844f50dea86f646f7237580dd806ee06f381bf40e1a072a0397037980e040e0e039401cc00e7a0df7039c827fc814c4093814508ff1efda24f90bcc173a080284a043042f970104e89674230024587c8c049e449ba1859173e05d0061727868200afd8408aa3dc6104f040060451021d102c3d940eb5040042060f650777d0205171e0fdf03f881f801f7ef8c680fa291847dfb014d72d42b380ad20544203a8ebc81fbe07f103f03e3187dfab9690d8086c14361236190d12068a068b81a300dc80dbf0368037186b0a181a5cb486c0436121a241a2e06e4036801b7019beb0840c0d405143e901f901f7e8f1645e302e3c5cb48a8e03602983836141001181e866a5f85a267c09a204d2074b03b3c0f32079c07a301e980f500405060b01e110f3c85e4054702e3c513cb5760290018f87f6840116014afd590b6c3f40201721a000cfc19ca0c0d1c040cd5055e065f17d1833526eb5d1c410051e7e8456022a8cef80f42ac550413a11808034113d437aa37580e1a09ff7b8d05710d16a1bf91bfe86ec06ef8389c1c3c09ff145d04015ff022d3c677c07a142e50b154800888274d16a11800dfa95c208db040142e50b55c58aa2703089eaa3e4104e86f5437b237b908c00dd6037601bb81bce0e26039501c081c1c0728039c8ffa47fd48adf027c8a2f84eb09f682502182109f4061918eca18590a003e461f2e0967825023cfd7eac88c61fdc8235d222406f5437b237b91bde9ca506eb01bb00ddc0ddf0386838981cfe389d58e7a3a1c1c2c0e3e028b22b7815be05720563827fd5cd489f644b3a1a24141c0be60370019f10cb019a6132e04cd0d16aa40113ac72960c108c8f1fb08fe510ae205740d16a1bf50dfc8dff46eb01bb01bbe06f5070f839bc1c4e0e1e1fcc03cfd7eac88c60517a28b909f00c4e04ffa9a38318c2d3c677c07a142e525a78200afd8911de0481041f0120c0f2cbf8445a78fe250aaa838e0cd4856e4527a1a04375c359a09408608464783cfd7eac88c61af621bd50dec8dee46eb01bb00ddc06fd038201c341c4c0e7f038801ce412ce84bd05638d214145c8a2f4497227fd189c04840318af97d185c0ab6142f3f2c7eb3044d04530229c0f288f3f4b9d24185155cc22a7e7e0f3f5faa01e850c826f760c1088c6046ba1bd50dec8dee46eb01bb00ddc070d0713039981bcc0e1618fe81859189c09f6428b226dc4ffcbba5a4342d3c0b1231d942800cef80f42913d437aa1bd91bac06ec06f30108109f004dd03cb215540adc8ab748a30adf02a50152009f404f903cb23cbd7e368b4f02c48229c08408de6437601bd8227a33be0f430f3f5f878fc491bac0e260517a23180f429d0637bb06f50e492231846bc1134114c079442aa973a9eca01fb80eb407d507ef81fc40fc00eef03c62c7990bc80a8e02e281718171c05c803f6a1fb10a402c5513818fbcd0a9405487d2f04015f47a20780828058904538fa8c7d86bee142b88265c345a86fd437f237580dd806f2037cbe95825021821191e113d437aa1bd91bdc8dd6037601bb80df006fd0395037980e040730039e81ce463fa04204318a13740c4c06241ef5a1281095a3dc45ef42177824941821191e3eac089ea1bd50dec8dee46eb01bb00ddc0716071b037980e7231fd0210218c509f004dd031281f11148c053c7d2d05710d16a1bf50dfc8dd6037601bc81cde0e377d3b040044778f92d79e888461e77049886478c7f408408631426e8d5380f88bd670f9904840248af92c084084f8026eaa3e8200a1821191e082742300f9c50ae205740d16a1bf50dfc8dfe46eb01bb00ddc071807378389c1c5c3e7a11368631830421864185e09f642760291c0f98852d1eb387c4889eaa3e40dea86f646f7237580dd806ee06f381c340e540702070701ca00e723e5704ff8f971ee34335919dcb4c23fd5060842f901154521e19427ba504a04647811587c9206315f20af9180908096742f9015680978bcee0477892e8304218642a7c27da094086084313018907bd2060846273d9f83c62f8c50ad819f3434f234fd0d428689068b81a380dc006d406e781785e73c100509408cd65ee2a2efc0bcc354f03f62a4790b8a05c603f6a6ed00a4004ce13818b154227a86f5437b237b91bac06ec037701bf40e08070d039501cb81cfe0de60381038380e60073d06fb81ce40b9c3dfb0413af7f108ac28b704b3a2458637c093745cf89e1918ee0cee5a6102fd9004c27fdef0c10050940860846478207811fe05890453824dd0840b1fd026e818c50c4c06241ef40259d130c04c4170f04a0466b212b40be405d453c3a19e065bc1005094086084413af74c126e8857048b027d912ce861902f9011543396271a08fcf71a0c108c8f0318a2718189c27da1a3c8691434481a301b4c06e406e33ce784eb34e09ed8bc01866b222bc0be419cb18fe812f10baa867a196f04a0448f012300f988967425a022bc0be410a74ce58d3e43e241005094085c502e302e380fda87ec4dda01480099c106f089ea1bd51bdc8dd6037701bf41bee803e0c4c10ba136e045802c49522837521bb51bac06ee037d037f83bcc805e171eee0e0fd885ca0fdb0b2e1e33a17140b8c0b8e02e40f1bc7aee856c0cf9a18080d3c8d3f4350a1a241a2e068e037001b501b9ef39e6a90f32a080086420e17abae5084c11767aae9186553681cd10ddc0dfe7ab31c216897040042440f1e93d12a0180533a211de43416100bca88b67aca8cbe6f35066a5d99019a10dc086e243448345c0dc80cdf42af015b90aacf3360a401a2d6a91052002220f46c7986f526179e1e3a0e128e1646eb01bb80dd406fd06f73bf28200af2fc30441fc97a7ebd4502a207c59ea1815083e6c1005529629374d16bd3d9e950ba143e6c1c251c2cbc9f46eb01bb80dd40dee046fa2379083ca3c6080086e44373297f90d120d17026c01a681a2c6f620cd4afe245e781e35091006611e4087a2579cc3d1d434481b906784f4421b7c06e049f70bbf131f81fc963cea38e179eefe60c10859102c90185979aa19be1ccd06b0035a014845334f40d0d1206e0169ba369d0daa868a034601ad40d64f4060d6006b402908532862b019a10dc08689035801484a8f419a919ac8658032d0333d79a633ba0800840e434421a241a3c069a3d19069a434ea1a240d1c0da603720371c2216f37208f21c211a330d1a168b8344b468b81a240dc406e41bf7866883352337d409e86e4462b032fde67c100579a418220cfabfd20b0c05852a212c8f12cf0689037029218d7034688d1781219e47410050c1084441e622f1d8797e3dde79821ef24824bc08345b1cba0e5a9c2796ab8b1544e063cb8427e216180b0a5b0a0802860856ab8b1544e0604fd5e57016850b22059237710e47533321bb8099a0dee672307224392a37580de206ea073301c3162bc1b500dc4110b52410e165e4ba1bb81bdc08df446f2114808c470b6080287094386237580de206ea03928209d0b2416860800893f436a21b591a2e068e069f81a35e4141001127e8688034f0d28c2074303d0d34869d434481a381b4c0dc75a9d25b142440442d491024be39741cb50df62d915e38c15742564237d08c470b20ef28ef653480148008882c5513818b55cf264ee9c77ae3c2d42f08f179e2cc442d18ac06d44808b55b8885a31581b4c868906cf2f0a8d59067c0181c860645ef8bcd078a0b54f45e787668200224fd6bc2bc35423881010101e3c1103b32f0245230a3fd42a1015100db886de476fa1db91a2e068e1644a1a401a5c0a3e043b81db1113e233a127e84ac584506b8109800650434482d5cdcfc1001127ebc0a423881de578223c171e0d817845e680766548c215100a843c0903b723b7d0a40b2260bc23bf603b322a39e0942efc179e076645470a46118ac928210bc1d754547017900930a9184b3d869a9df8bb988ef321bf51bfc8dd6037701c240dda07343c9933906b3d07224392a37580de206ea073301c30f2648ee50e44a24860e50520026733c182952c22c52b468b59dfc1111df541791df3c442d0da88d17037301785a454bf89177e349222170a8e0885a3158377aa59056122ef882f123f1839121c951bac06f1037531e2825e21208787c24fd35d019aa127e898e04c781320099204ca02b402b580ad804441ddb26ea90800893f4238823980ecc85201de18eea83bcc442d1b4c868906b302f3c5eec13bb077b27e7109fa8638026a8e1443b641001127ebba942390239c0ecc852002f0890ec179e2f760e858ef685e7b3c1849fa67c0256418a8230caa6d073321cd11bac06ee037d037f876783b98426481d986ab226900f1b05e1523d2026127f356e33e7047e4e6d093f4335215340a9c0a9e054f815400eaa077103cc83cd80fa40fb703ee01f74128e066c77050bc6769505d61da98148076c485c502e302e38171e2a5103ec23eb90faaad57022209c0c58aa2c5903e1217840a883b6b454b8b2a97e84a5496af604fc44c7013380f9489c703c4aa55cbe94ed1c76b4862a15128ed3c0f12ba86426735f195128ed3c0f12ba8642670a5042d04d7da099405c81da38ed25544a05e103c4a11140faa862d76313b2c1da307d5854baa269d9ca46191ccc87345512837580ddc0789437d037f83bcc0bcf0e79273682f0814806af607ca42a1019840adc86b8435d21a241a2e0da603712d3785970178076309e98462b836991b4e86d6434481a280d1c06950366036781b6c06da0346830393b56270a4ba70400449fae7d515ae056c0567015a475e484aa04ab0100c128c05441d7f28ed91b6e86dc5d1b01a281a2e0dbf037135828335217c119bea0210d993af34607a36d91b6e86dc434481a281a2e0da6035e81b09d034eba864fc1001127ebada42390239c095004a902513ae99cfeba0299d68eb8035640c0e4303217c10bec06cc4344ba0986dba1b750d14068c036681b450b6c24fd0cd4bacc42f502f5821d2ac2b46cf21b450d12068c06cb01b74523e327e127e8c0f43352ea15523c854d054f815400eaa0ee6079b03e980fb40fb703ee8251c52b007895d56ab229087006884346aea4d0d12068e06db01b580ca0860e42c71fc38607a1eb5750ca70a434421a350d12068e06db01b580ca0860e42c707f0c0f12ba935385210d00d10868d434481a380d7806c006db01b59d054ea180f5aac8a4437027980d108689034901ab41b5c0db60228845a832841339cd5ca479127e866a42a80251c74c40650464fae9cd74f08689036003678ff3c303d1b4c060e43100459859b4303d74d88689036002cd90c4029260c1d0c0f46d3018390c400b364360ae8f80d140c0e436685f086db2ac2836e4303d0c1ca8c917780da68200a1821134c09a7026a01d340ed407a503caa2219b41c10050c1089a604d3813500f4a079543d021e89118cd27619ac8fce03f403f5c0fc48fc75d0c2ceb90c8c22160deb0c0f46cf21b410d120d1706d3117d866fab444607419a91b6c86dd434481a300dc806d170bf0c0f5ce6066a8607a19a91b4c06e403743a108250216d516cc8456022a827fc12ce8ac71004a17045174303d3cd29cfe0344818391b6ca2aa08028608457f816000fc487ba47e3a1471af24183919be8c7e02fb018190ad0341a7144327e1b2c06d9037230839d02060e821c8b378583816382cc4679d0dc88689035e01b01c51419a91b4c86d443448345c0d980d9e037321a2849fae5a473ca84aa04ab0e7b00cd086e0546d06e283352e79d1b6c86890372241d8607ae7343354e6740cd0b9aa1cee0a4613a4486b8435cae6886bb41001127e8c0f433522638099004c90265015a015ac39c742390239c095039ca064fa19f8187e813e1b6c86890372243d849fa19a936ce854d054f815400eaa0ee6079b03e980fb40fb703ee81e25735607ad5cd8a36d90db88689068b81a2163ac303d193e8c3f03072aed04278d8160a40e5ba127e866a42f4817a80c068d9e46cfa1b450d12068a0346036981b7e8f2a127e866a437021b891b8c8689068b81a300d100da6037201ae80da006dc035503618193eb96b44c701320099204ca02b402b58730485e902f50603849fa19a960fc854d054f815400eaa0771077303cd81f4c07da07db81f740f12b96f03d6a970c152e7b964278a0ca09e225c3054b96778e91043a548c414600a32051a051b028dc0ada0acf02b502b5c6e5438c01ca10e4fd08e00e8f077301df80ef08ed75c032e3e40d120668434401a780dc48dc7468b81a380da0069d06072181958ec1cbb1be786fd81d9c88866395075503b00e02875b4e3dd725e8ebe03be01e900fcc07bd47b3243a50fdcb8bd46cf222180d120f1e4344391e9c85a3a9c0ee20f3607d301f550f5a8f6f5bcca970d10bc3912434481a201b4c391e1c8b860686cfa1b410d140d17035e834dc0d84df567226869c43460361978041760497c303d0d3406bc036002cd90c44182b6fab38f903d821d681e7c07e0077783dd970c6b8bd43722373d10bc1bb4434481a380d340d9e0350ac779c31a8085c03410050c108668437021b850dc48dc646e3a1a240d140d17034601a380d10069e036681b401b0c069d0874830390c0cb8ce1c66a2698134e04d4074b81da01e6c07a5079f21e5539761bf6163b01e890f408785446301339a4ec3e991f6424fd47d88ea703b88251c0faa87ad47b7ade654b8685f0442f09a918ed415341f6c380a0fad37991c578e1f90d348d37434ea1a241a2e068e037201b401b8e10e91c318668849fa19a912ac094603ad2e2780cd086e0437121a241a2e06e4036824458607a1839160e06200b31388f70c70401466b21ba81c4c0e7f0413a33b9117e0564145f06084647873050c2c97280c6306e4437321a241a2e06cc06cf036d81b7c06e0036a030390be08c0f48a7018390c9a86223f870400449fa303d709e84710239023980952077d02020203c1ddeb69d449702a5c099c385d5c31a1b910dcc8689068b834780d8006d4021c8dd3c59b419a970bc868906cf0da9430343699bf7c19a10dc086e1434481a280d680d67053303b7d09d4148d426a826d8149e1dba709887fd1c0507f18607ae0300fdc0fdf07ef0e0510cb8383c1c1f21a241b4c06e41c0b0d99c334c36f80dc054560940866a42920e0650dc886e643448345c1b3c0db606df01b800da80c0e4303233f8409e914e0330019350f98a2654dee815200ac204ea160aa6eb537ea2a3e0f1e212f41bac0967437a9ce383352dfbd6d4a96420dc48d176fe30668437021b850dc4868903450345c0dc8ded66f9e37ed1c0321a240dc837f26fe90c0f4335236781b6c0dbe0370018190cd08cfe066fa1b991a2e06d40307245380c44064d4fe1a26583342b0743714907433541b406d4c181a181ead590cd505e807fb043a51b3c8d9f436821a240d140d17034401af40d8406e203342df541e3c84ce033083e7909d4148d426e05715187cb0ae0800a6f918ed212614d482cd1166f0400454b815280a9037aa434481a200d3c06e41bde29be40930892f5bdf23e791f1c890e6ee92cb61664ae56878f06ec96f5a86e1437121a281a2e0daf036801b70181c86064dfb019a96d3e337e0cd48668465f0cdf8335236780dc010e90303219a119fc0cdf43732373d1a2e068e068b01a8458ec1bb24330204f849fa19a912ae0a9f02a803a9c0ee207da07db81f74128e07d55bb622a5c0a94054803c4a1f090f94b7731bbca1a240d4806e003342d9851b4e86d6434501a380d6a068d6dfd0400434401ad04df236f369ef047a081d069a434ea1a240d1c0da606e38d9843344303d2cee85740267068b50f1286fd46ff237580ddc0709038c038b86e5a853005238dd390d34869c434ea1a240d18068e0344036981b0c0dc718ed219a10c44183a0800b737434481a901acc06c00370019a10cd2865812db81f096cd08da7436b2b0b80d14068e0527a1ad40d1a047a1b79840e820021a200d6829311b7981261081c88ef023d08f203e141f2909d435ed57d3093f433522cb86dde8da646d3a1b510dac868903450345c0d1c069a0352036780dc006b5037301a3421d206064334233f819be854d054f815401d4e075503b883b981e6c0fa603ed03edc0fba07ad47b7a11106dfc36451b5f0a9106af6da1a08008a9702a5015200f1287c243e52dbcc081c847a1b451519820022438125e88470a6336341b4221b810dc286e246e3a1a240d140d17034701a200d6806e403528359c0da0069d03032db686da68f3647d9085e12ec2221c4084044403d681d396a54db440f5a8fb2127e866a5b520da1447d88a9f02a801d541dcc0fa603ed03edc0fba0f6f5b238daf854881cba0bb491c084e397268250233590bdc0fef47f3a2e580b08ccd619acb6b3433ab644825023359591c36454e16a70b00bdc0fef45cb8161016ce88c610cc046d8335233f866fc2a5c0a9405481b448da611f6419a90d0046fa0800893f4238811c8125c1d9a0800893f433522a7c1d4e077103e121f290f128a6644870103908f40a4f4ff304988335233f8584e86610f95054d47d9365f0cd109f64384a1c291bac06ec1a7021c400ab4a37a0dea86f646f7237580dd806ee038b01c641c2c052d44fb213a8523c1bc19c945da5481a902d43180317c09f0571657d2d9860c1c865d03352196519bea0211b7d0c0f4a8d07ca88dd8c0f88de86f58200a128108940896044b81d880ea08444046ba1bd50dec8dd60376038981ccc071008c30739d15be0ae6028a227bc507c3dbd08882c8e345b0608466b218d418dc0f7e4222068b50dfa86fe4e54a37580dd80e1f07138408909f01456127e866a42f4017a817ae076003bf01e901f6c07e607fb01ff40f7a8f664874a11101b3c8d9f436821a240d140d1706c7836fc0dc406684334a19706c2a2c8e0d16b6128607a15202a343e7a181e860e432ca45380cc00622029203e790b740561027503fb969ca78f21b4c86d6434481a380d1aaeda0800882e020a85038607a1b891b8c8d17034601b700d546a4e09e225c3054b814802cee8bcf0c8704eed4a6c9a40e67426d84fb4128111ae88c60230860a0e4948950334c11f80be4c4c6118c05ca1a4434f39adea12506b4435dc5018b20498f421001127e847003b401dc80eea077d077f81e08101e04a50777a13386b84076c5adca28fc172c28fe1816229f80a8c106f076b247f99c9441851b6c86890372017852c34c799acf42178088825df1dad0c0f477b273f83d26920446db218396b461d0b4344831fc0c0a8d2706ab035781b1e05aa027f016e90b788c47175c845c85f79d0b825021d20095c32046713078c43a501d981d9c0785078b8c8119d6411c00e90076803b901dd40efa07794777a1d99518a1db20cb49a3e6b0c862e0885a1d381ecc0ed669253581523d066a466fa33f80cb2199a21d28d9e46cfa1b4154ac1b464df41002127e866a454f815400ee2d5b60d708d77434481a380da484b60ad819f34667a4bb434f4251c54561eb60a8c9926179e3072049f26c91168c86fa46eb01ba81ccc0401430422c3c161c08274593861686072afc03034d554cf9c1468146c3d5a197e813e1a7e86a1468b81a380da80dcf69e50b8e4809060846270189429ec1618340c85c00b430401425029a30230c87f2473321cd10e6c8dd6037701bc40dea0dfe03780237911be84600231168085e78c1c8127caf7e48de86fa849fa19a90ab804e41a768d4650d12068806af01ac00d6806e41a69a148469a286a9468b81ae80adc8aae02562337d097c06420a250d4f035c036d869dc13d21b3c8d9f5a6586d08a1e04a082ad015842bd42e3c0bc0c2f6181e86085a82813d109aa0a174307231d94784303d139c183a0e1a870e46eb01bb80dea06ed0f43903992fc228b90c8a13c20aba76e612fcd1e6081c847a093104540a9588df82e5176c85c70c1f8dfa4d3b1a5747448cf9cd3902b741391a6f412811c3ea8cf46eb01188f21c147869c095c22ed305020cfd864e827b2ce4c50fc12810dfa58da0d3c8d3e469fa1a240d140d1706a781ad41a2c06b10290b4d1835801ad16424100109ec9fe10298a84f0108cc85e0d12068a068b81a201aac06b003570359c0d52d2f609408cd6437e839fc44d0259e080084d6027a27ef013dc840e420b01054678085034291213904ff42178110e2c821e7d0456141f08c64bf108c612fc238991bac06f519d7211b910bc044d69450478095904d602aa827b91a9e99d50d5104a0422b096e10dea952b46eb012b4953c157009c8678a0bc4d23e0a40c7ca0da88d170373348a8ce8215145aa686d64c301ae28335291112c84cc902e14325972b49764df8c24fd0d348d3743448345c0d3c06d012df04ac8d7125d183f822e3d44acce6da24cd12d564cd1a20c108cd64613818500c680635031b031b80ec2076203c001e981f6e06120d282ef7836701b412e7c18b868b8442e181e866a432903298194e2ef245f70121921c410011b4c8da7436aa1a240d14068c068f01a681b2e06ca0497a24b90b9a041605db2109043b41b301b3c973e12ce845502f9011b109788460024088279a012132468508a7e1a11824fd0c5c0f5e42a403e5d0cc2048802ee236591b2e8689034501a681b3c0d3e04972303912dc12b20d120d1e043b2808831702a381ebcb40c5a10a97653b7ad00e682085f502fb03f1937309bad034481f851a3c0464043b0148058aa269612d589c0c4c0a3e5e0c0c8d9e43448365926cc30391b3c868906cb01b900cd4a4440335290742ed42fb99e4c3c593b1c33fe42901d8d99f2a2638131e04c80265015b433e69005469f21a240d140692036301b20179e27ae19e083f190fc29fbb431c0192008a005ba42ff05ad831703d79099c05d605e78cf3067b08bde19e5a953d0dc8868906cf33d18607236790d120d8f037209eb867903f1a0c0c9ddb02fb02fb8375a95160a341d9d0f730b2e58370486176d066a4eeba337d0c900bef0b7504ca3823055e19bf0b97356704d6149f267e0803066a45e30bcbc193e8641066fa1b910d1206bc036003678160e27af0c0d0401530822e5d98ec1728bb448fc51db41281165c33a619d1a257c66f83c7e0940895e19be078a99c801e480f2031e803c6a2e5c6728303a0f0d04014250212b408c405fa12f6a992023649a317f14bbd8200428fd8f2c1154e114c7a19c1c115408fc05f21023a24f915ce716666f8b38618f407a085a7b383828f1769833c063d82f08c69d47e21ab212c32327d47ee8fb2080284a059b1a10440894089603b101d941d6c84ce19b322e5c08d886f546f7237580ddc0e66072389841230c303a1d3d31e80eb905c2430c12a88200a1281668c8412023a011d411dc0780078381de1099c049c437d237d90df88dd603760377c1ccc0730039201ce866968b97669531e80ef50584130822e9d230c894609408cd6598da17b00bda0fde42670c7a01fceb33002c20c4c509000f8f42f0b0a185b3230b831ec28fc2eda8456037b272f05b3c29f8152e0a9602a483d9d1f1e8f9f5130231bc6428058410cf07be8ae1072a8200a47f8230c88de439b2118105d4426c210c6c160bac330603f001f58099c322c6627048d048ba90082f08901061bc306803f62a4610fda87b042a106fd40b940520101e87cc8200a182165e08afe057f81f50645004ce02d021c891c8e872446eb01bb81bbe06fd06f701bf06458049e449f2147883341338645c325345a78bc20645832b8195c8cb9964521f66080284a043042161060e4261042d029cd80c4c172c4d5901864185c32bb196121be91bec8df746eb01bb00ddc06ea037e81c100e4c072806f70209d12ce908b45a7021580858057005b32725026341005093c9acf42160375d0b2c86ec0e4108a7047f9043991487fa866b2ca810ce8caaa080285841839016810b241acf4413a37d911fe06ec03980ba782f08c1a047e21ab203db2327d0c0c8520031f017d13a2cca710bc23068192487ae992f0c1d133e0060842c20c1c8477285a042c8816482e58b2414617815e40ae00ae719452229d92ec1005127e84a0466b2209d520086ea46eba1bb51bbc84bd0231037580dd806ee06ef812b10dea06fa072f83a181cfc074503a083978155c046c424f224f94bdc05ce022681310122e08ef067721749198e0bde0687212e50c7c0d46498c0c9f934831e783042c1c811fe23b942d0224f94e6c0591082121864b964c7a05e1007f619270c931915c2a5c60741ec60bc2306803d8a148023fc5da6080286ea03951a43847f82c3c44a22e9e0802860849c3841bc104e88ff0587824f90b4086fa46fb216441bac06ec030b21cb80e600c2f02e70ba785cb82e59915c29f98164c7a00fe4b0703bb70b9705cb01f893b3c3f1e114e267c11bf07224723a37580ddc06ea037e837b98f2c2e5c0b0c08a7183508df820021039279810ea181eb1f744e70813d0c1cb20302af08ee036a41001082808ff045381624081c8420426a9fbc98fd30868607a19a90c1ca04f544b8da6837607388304218640c30108210bc291648c108a6520328dc026b04f48200a2e59813c2e597bf466fd0e128e16470ba37580ddc0ddf037e837b80df841a20bc290120a40bdda0bc4bcd2094088df533c1bd9873301c3008028608427e2992c27ec739d2d3cb95025649be459b48388151c84ba09408cd6456f01568156c0967467722fd8687410050dd40e260413a2758517c100509408474023a81de90eda8ef74267028fc4b70a043126f0bcf0fe3040142e801624615224de0c10855804db012005d228a17470fa1c410e228dd6037601bb80dd40df6038501c6813eca92e0627100d8200a128162f8316842250225c0898075c43a82c2806332885e148b0221874f4c611147c29185850815080ea48ea642ac01200136c0a0f438821c450dd806ee06fb01c280e34049d44fb214e029643a79617a0eb642c201338147e0b97627504ce203b04014250211d008ea047603b6ac28062d6049d46fb21bb00e32316e18340ed7985083b790ab08f2210bc291604430ed798ab0c5250f7c8fe758500c57d10bc291604430f678267028fc08ac30a1186f03e3d1fde848002e5204598a60c28062a430680f5d04ce185083e190900093e4ebbaf06842f0a458110c1eba08028608589622bf80b0007e243dd2c4bd147c0886026701158627485ca18540fc7846fa1bd90dd8072802da22d9d18de0bde0dff0650849f2a2a05d343d7d617a29140fc1040143042c405134c09a7026a01ea80f40879558820c280094084ce051f81158621689f64384a1c291c2c8e1746eb01bb00ddc0ddf037e81c401bdc06fc0e552283d093c898643f90f27585e88e511e7c8a861023a120079742178522c08861e4f30a1187e22178522c306748c130c9454b81480099c13bb187783ddd1edc8480049f2c3781beeac310f7930e803e2a26d813eca91842a1013a83e6c115861ba8480148c215080f82b0de03e3217286178a4365e5e722e080284a0449f21be91bec8df746eb01bb00ddc06ea037e837980e040dee145b8235d12ce88be0413a26dd4714c1a061400f5643d8ac2ed6184b0703b5704ce051f8115860e8220b441b2e7359150462407b0401425023d590f6287b242e501338147e1039547f041bc0dec8dee437601bb80e040df7145ba728848b082783352c1c05e5e060643282327d0d0089960a88a46214fca4620d2a8696469721a240d18068e037201b440dbca27e1a4e8694434481a281b3c0db60372a89f820021195119c842208bd0a7f0a450db6436ea1a240d188ef210bc29164baf0680193f0c0f464fa6e78522a242a190f0c0f4cf2066a8200a128111be906f037aa209d1bac047c3c87303a14628f56839226c85833436790da28689034601b900dba6e7a1bdc90750b410546523105e047d5252c127d04014250218215fb02f13180f0c13915fc0aff03f121689172e07224723a37580ddc06fd06f7068b411be88de422a9104902699d0931f83adc0fea07e1079f81ec51f5c077907f3028d86066303c42e2817186056af0e4266899997bf4c0e40c5c05466059098e0264867cd0f1aa7ae0e2a07f2853f02bb86056302d4cf9a7344cf8473440bc2a462080285c502e30bc395efca39303912391d4ccc8dd603772d3b868b01b51787c100509408cd64238011d008ea08ee074781da41dcc077603bf03c181dae877a451b016104c208722472321c911bac06ec06ef839fc0e6006fc131622e9d0be206580677219f45fe68a7e0577012701d9caff5031701790334c19a9375c1b8208009cf14264815140c5c05e40334a1b811b8c8dc7434481a300d1c0688035501a7435c4a03609e2052017ec0bf410802860844d30269c0f40af0d13ef0401425021128112c075c45cb8984120ec11b6080284a057898be3d08240470023a023b81d1e0769077301dd80efc0f0603bd216104c20872247232391d0e48872546eb01bb00ddc0ddf0378839980e60073d06f701bf00e18262c45d3a2f780be22f95077ba17185f3e8aee054b85db41d9c876d4264817900a34bd0e0c1084fd4e78a1870099205e4065babd0d136c051a0edb2f93457717698304213f509f8861c24290401578f83adc0fea07e1079f81f881f5c077907f30bdd00fe48b9617bf21c891c8ead3f4ccd0401430422d1d168c8b0f0587016440b245442152e04ce4f5d05c617a5214680ada0ad707bbabd080cd4af5d164707671345a110014718776d1b3c86d043448345c1b4c06e403710907569bc2a5c0a9028e303e6abd480c0c8bef0e5da1a245cea8c7f409f0c0f46cf21b410d120d1706d301b882a34b4de38a819f3179f229f8152e28e31796a9188ddea0c78885a36990d120d9e3bb72f3c42f0af2d82f08bccd0e128dd6037e868b42776078d454729188e8a01f350a84a462193e86dd4ce29c8d8885a31584b208bef409f0401439121c911bac0ddf037501bf0093c893e442b982685cb898fd4c2087224723a37580ddc06fd06f7068b411bc84614b410608430a83c1c4c7e1fda33a0bbfa4c7e1fca3ae698420bc80c560303217d9027c33590ceaa3be09408cd642a882a980f70a3c81f0d26f9238f04602a291ae2522d2ef802f8218190d9a868a1b3f20c135c128ef19ad042208bb0616467721911125c2a38667cbbbc33541a24aa2c1a790d4286890347036d81b9ebb8a0cd48d9e4368a1a240d1806e4036e8baa866fc10050dd40de73f7b04004607a1034133e04d0026901d300f50040502040ba045d70aed002902ec9853f015200a940f2f43cb279ed0aac7a220cd48cdf4547019a908c8062d03cf221d85b988444033f01a040c82053203d0aba14797c2af8288419a90a3a0cdf57580bab00f28851a0830ae7c853f015200cd08cbe1e5f2e9005472ea8828c8190864fc19a90cd08cbe032e019f81e5eae564326a158409d4085e06378b055396a1d9c42ac026d80e128a1746eb011500dd4297f4bd325b2470fa1c411bac06ec0375039980e1425ba4c9f2e56464fa28dc43b42e58118c294b1206adfc8335218a819be8a8e032f06689490a19a90cfc0c9f4326a146831cc57144fb436b81b6c46fa0cd48688468b21a241a2e0d9e03732445860728d9c303412810cd48cd6434f01ad00dc80cdf433e833b9156c057a45638158412ce8f2f425a1e7b82002303d15ee057c0b310a8e5ca5068947d9048605f705dd96400b4d05a942d7b172603efd6adcb925133c079d5adb2dfb43150327d0a300519051b028dc5c54874c03b481e680f380f4703d301ea05b02a6901536846191e7e8e66439a237580ddc0668437a837f8345a176903d0a1978deecb8585ada8af603ac01dd81f4e07e507e781fa81ebca6901536846190fc28e66439a273401bac06ee16b80fc682002303d1b3c86d043448345c1a4e0d8f069b824bd5b0e2d6d457b015f00afa075803bb03e9c0fca0fcf03f503d7954da0b7708c32b5d07e3468b446f41001181eadcd457b02bdc0af8057d03ac01dd81f4e07e507e781fa85b9e0f5e4290011105b0a0fc656afa36791b3e86d0434481a281a2e069e06c7034dc0930892f56ed096ac7cbc24fd0a9004860256225b808f204b507c3a16b44e101f860bca9846146c062e193f2d5f4200236791b3e86d0434481a281a2e069e06c38363c0d7a0d8e06df834dc0930892f56b6a1d300ed2079a03ce03d1c0f4c07a802028b6050a40044416cf81e850b4ab6b2481a5da6127ea5ab024303cbd09588548023c825b8096a0b0603cb216b459f43cfe127ea5ab0243017d41e5e84ac42a40a52c08f21a2d03cb2a4dd1c2c86ee06f70b6280b480f3f42de22e5c08b4237a37ba8659032f1e3682002109567b417d436f8a2530b75069a373704004607a267c09a00f26451b09e786a7a1aa50d548689068b81a300d3cb2ca1ccc873446eb01bb80dea0dfe0d16976991e3a1218121e2d5f4200224fd1b3c86d043448345c0d10069e069b8691c20748fb10d12069a0dcda8a983cf0b5451e3c18390cba337e0e6ca696437881bc12dd4b4d95a909642181ead4d12c8046ed69bc17d80bb01c5b5a6f06e04f9a2cb0851b0b4d935800da6436a21a241a2e069a069fa9178266837580ddc23930375037b8104e845211bf110b0cd10a360ce8291682002b4610d3c8d3f43448345c0d3406bc03600367850100d16024c224bd59d80c0e43032b4744b920b37459b220dc109e103a0800840516878166537de2c1e0800acb616760b3c5080a2d0156882c2f90108d9e968722ebd1e3c19a90b32ad09148bab0986cf434d91a6e868a068b81af40da00c0e45ef8b078303281311b3c8689037201ba00c5ab3e60a409c22166c8c9f4567acf4849fa12f822e419a90bb20d0619bf2ce812e481819166eacdd166d04004607a2bdc0af816664b920b37459b2327d0c9a851a166e83039522e8b5610d88d368200236791b3e86d0434481a281a2e0688035e834dc0930a6a4041b8b07833522cd95996868002dc2cbd9026217643344303d4b920b365661a18800b70b2e2181e866a459b21880597086800643a1b650d12069a06cf29178607a964030741b091b0c8d17034601b400d38b1de0dc48dc7468b81a380da0069d58ef058458a704015206872d43b3887094385238591bac06ec037701ba81bcc070203968b24c104e88bf04eb0235d39c6148d428312a784dba0b7849fa2f7c096a2d7a097a12b21bfc9cb5437701cd08c3484f16414910c526ea94b0384a44312d341484298c147946fc2e3c18bca45a1b6c86dc436ea1a241a2e068c034f034dc0da229170c0d26f9522f0c5e109e2834830421610179e0480049f21be91bec86fc46eb01bb01bbe06ea073301c640e48073a0e66a168144a206260b962186452fc105847bc1338152c200311bd269002a5013f14fb613f60dd4a6940ddb040142502182115dc0adf02a4044f50dea86f646f7237580dd806ee037501be00dfa070406f301ca01c8e05a142c901644104e8927030b2229c137c042045cf8120416ce89674463226f8ebb113d823c9e898ce1093f8200213653fcc8372181e87e40dfb90e9867f85da866f866a834481b912224303d0cd4860e436a2345c0dcc262819bf0d17036823ec83168fbf8793211112e941fc108881ed6178e9726080284a0466b2323c0bfa1cba14a587451345a07094385238591bac06ec037701ba80e2c0e360f1e21c400e3c0e8e0523014e952fe08d7421481184104e896744db81568142e857a4683833bc687c7f90200424fd17beafae127e8a4f44b70813d0bf212b2127e866a44ab81538153c0a9f02a803a9c0eaa077103cc81f480fb8094703e12151056b62bd24316818b80faa87ad42222a2b95b18ada509e22b2b03c4aadc0099c2bc803eaa221d5d64303d178c2bb4109e0a0d11a2e06dc064faaed90d120da60307230fc0c400668459b237190d18361a1a9e06c050650c0f434421a350d12068e06db01b800dac5a8a575405e1575309c730330c0f42b08ae790dd4aac946eb019700dea0668437025dcc37141001080284a04607aadd91bac06fd038b038d83c788a46032e014e90cd08917024681b810dc48dc644b3a209d0d120d170346011480828068806d301b700d54040e430721941193e9fbc4637818f82ed684d51475a4518200a1be856e42b71104f048d347f0bcf2f4305c605c781f610faa8887026702f3d3d741eb55456ab6445c7811103eaca8952e1c28d80f5a856102750a8ad10bc25c342f22a7a8304218a856662b1a44e38313856a68a36569f2b14151281e25569c04ea0f5b0401425021821191e04f10b96218640c3004ce0c0c831991cde8738439ca37580dd806ee037501bf41bcc0dee04ef0209d2d6220c842308439421042e3c54a207d543d6a28d8565607894443ab228264817903a4486b8435d21a241a2e06880d7128108267044750dea8dee46eb01bb80dd406fd562b056155fd04ca0e912a459416a1ae21beea53210bc2b0d553681eb5522c84c904438789951281e254b86ac1a0d120d1706d301b088e3c1821191e25a94375237581cde0c66460f0c6783042323c550e07ad451b0abb510bc2916426481e25110e25a95548a1ba9183c0dd607378c6683042aad1165c2add0e912a4590d708689034406b880f1284ce156a22f3c0c4a19333347060844c70132409940789556a21894558e8bbf33791e3c46eb01be85592294c437f237f90dd806ee071b838b8f1d4375d3c80377a181e865c033421b810dc48689068b836980db8060e464fa18f82ed68c7f037aa1f611bac08c607130a2f8200a12810c108c8f03eaaa8940f12aa8b44c70aa45183c0619030c031991cde8738439d237580dd80ddf037501bf40e2c0e3606f301bf0148c1738429d2245c091a049a04b3a209d08a410820c108c8f0633a5cb11cde86253d891d22548b21ae13fd284f209e22a7f15260a8f854d6898e0ef30a5603c4c217854da07d545e30970d099225ba46eba37790dd80ddf071b838bc148c0a76429d21970090896be230c950e3c732a4c151f0a97d230c8e66439b237580de206fa03780a53052a81e260faa967745e3013283a4486b8435ca1ae91aec868903450345c0d180da6479905c505c702e3c1f5ca68c0fab051a051b83dbd0ac204ea151f068b42cee863008c32317c1ccc95c506eb11bf83042323c0dfa86fe46ff237580dd806ee0384839bc1c6e0e2e039a027d9148c1186030c829d90c4a18c6529629c603eaa2e3c09d4a8920f1284c952b104fc4384a1c291c2e8dd603760377c0dd40e36073f81c080e3206fc0d16859dd09940a3714f5a12810c5a295803c4a9c2d53ec2a0642ac8259d122e053a452b893795020120049bc10050940849a048b8123412ce8827426e8297d173c04bc4226822b8115e5de209408cd6456f02b180ac40cee44b3a11f4126e8a6f032d052e83e12a74c0f12a70b45df815100c5a1d22435c21ae51aec8d77434481a280d18068e034401b340d2c06dd036909c280ca0a3de181d0bc7043782a1c3a4486b8435d235d90d120d17034601a201a6e06964df9295303c4a1324345a29520e8a21c250e148e1646eb01bb00ddc06ea0382038980e2c0e360733039fc1bcc0710038c839b81cec0dee038f0a5610a340ad707b7a158409d41cce02f20a5e50ab009b602bd2a6440c108cd64647818595302840143042229808a8297f0413a97a5117e0c4f28810401425023359161c0cb6030f2297d19de04830241033b9104e89674342022fc123e131a142e8cef0c79040142502229808a80827448f8967820021005148c1e3c429d219700908296a033421b811b8e8689034701a200d3aa586080084014885a36990dac8689034701a680d1a092f4497223bc082c040e42108209d136e08a6338f295445470442d33ac748a151c5abe3bcca5020b8c0b8e03ec23eb94e06294109f90bcf4e170401430421bf51bfc8dd6037701c240dda0734130084fd84e39be5949e21ba91bac07093a290bcf1385a1bf11bbe0e173a290608427ea13f1354084de0276950f937c89c283b461e26080289b604fb213b0104e88fe1065a14e049bc369922f48689058f01b0059b42a3833442a38334c8f74607c8fc4193e9ab20303219a90bec8fe635788f524b6a24fe0bc2a30a348019aa08028608457f02bfc521c1eea0904672e52081f8a0b9428fe089ea41bc1bdca003037701f051bee9c2e147e08874ce50641193f04e108410401481884a0837eaa3e51bac08a6037a88df8200a1bf51bfc8dd6037701bd40dda08de42300827861f0616833b263284f7213d9135e6192094086f5437b237580dd806fd0388051044b3c17903c6c16242104125047288e46118c11ba147e0454141f0d4f4354a1a241a2e0da6037201b70cf3c182119ac8e66073f818590cc433ba1c3e871046eb01bb00dfa06f64c690c0f431ca183927da36ba0b08891e127ea5e20cd504004607aa2e9133e04d003cc83d18514c13d6516c28b442a328b3822ca2678874a1518d604151944ec303d3a4486b8435d235d90d120d17034603698d4ac31fc64fc7084303437d90dd81cc21a9e86a943448345c0dc806d0036e0979064fc8fc464fc19a935800c0e4303284dd4bee86890340111e8607a19a9182e060c032881948194c06540336819b80ec80781078301ea40fbc0fd603ff03ffc0c120cd713fba13c450ea287a02a3033390bc2a0be127e84a102f0815185096333a10bc05e11438a1519408c151850dc27fc0f2328221414024fd199c86e04370a1b890d12068a068b81a200d3c0d670368084f009588c0e43f822f7809700bdf026701fd53ff2058405cb824f91bec86fc43760377c0e600724039d089442eac1001127e86e04370a1b891b8c868903450345c0d180688036c81ad80d7406d0036e01aa80c0c8c9f44f7213d9098205f83fdb06a90361027b909eca1450801093f437021b890d120d17034f0a014256433390dc086890344084f0179e1fc208008a9602a487f6d199c87c843e8215980dc093d94344813c8105c0688035a01039108c299e4f06333a08008d37035481261125e89ee427b220d8fdfc24fd0d340d9e3545093f435d01b400db80c0e464fa1941097020af0add1ae2434421a240dc0199a0be8131a0f6aa70903c8a2a5c4b7a05e113c409eb54fb885780ef321bf51bfc9cb506eb01bb81efe8709037681cd009fa84fc426a89f6c0f90855502a213d993ec86668200a5b1030441001127e84a0437021b850dc48dc6434481a281a2e068c034401a780d7a06d0036e03618181c8606464fa17d00c7c0bee0256212d017be07f553a389ed1179e07f042cc276ac162c0b1e03fca14813a9414804ca8274503f821fe50b701662172c6ace099c27840333224fd0dc086e14371237190d12068a068b81a300d3c06b4036c81ab80d7a0daf036801b701b0c10ab460721819193e8650425a02f7c12de04b802fa01fd50c728520139001fc1179e99524f089e023280113d42e52199833321b891a2e06d035c30400449fa12810ccc86e04370a1b891b8c868903450345c0d180688034f01ad00db206ae035e836bc0da006dc06c3042ad181c8606464fa194109680bdf04b7812e00be8063e031ca1fd54e48a73603f821480099c274702cc22c580b70042403fca1039227a85ca020a01bd51bac06fd03950885112ce84c5170f040044178b078250244f50b9406f546f7241bc1bac06ee037e81ca81bee0967424f26b3c130c2e1e080284a048c322f3c1ccc8734439b237580ddc06f1037d037f80de01de604b3a1279127c8916304d0520026709c804d201fc2080084a0459b22cdd3ff60b0743fca321d0828041c089ea2ebc0a0686f54286814381bac0535037e888512cdc1f4240681006476e1002151c9bf60c10a6961381866fd477613f20e128e1646eb01bb80dfa0dee383926d54df108ce52eea5d682120b1f8b3804008200224fd0bc80cce4fe321b810dc48dc743448345c0d1c0688034f035581abc06d9035d01b700d3a10ab464fa1941098205f804bf01300190e856e4497a24b9082c040e44238287d0a0213fa0a4026a603f821788088826c54577068b50dfa8dfe46eb01bb80e1206ed039a04618f26424fd0cd29fc6437021b850dc485f5034481a281a2e07f9436c8359c0d7406d0036e02e58181c8c9f44b7012e017be0c874294815b90fea855c03e429a300fa08a8f48250bc7135006698200224bd166e884f3dad0400437021b891b8e8689068b81a380d1006d0034e9fce873321cd11bac06ee037a837f8e0e42e5d346417c42eac30b850bc19f8334410050a40044408c3239990e68873646eb01bb80de206f506ff01bc0345a08df4845a66a837aa68391bac0726169d0401451f8237d11bc88a6045f082785cb816810e448e4746eb01bb80dfa0dee384708a7104f04560bb6a15d0507c991c25041001181e899f02690101408100f2642a501e5908f205560527a359d0d140d1f069b0367d307c98410b080b970d78a229c846c10050c1099bf427e21370136e5b0a0c5c13d2114e7efa0e448e4746eb01bb80dfa0dee04b3a68b513a49841172e07224723a37580ddc06fd06f7068b411be88a735e31a2d417306894407067203042309c0c28076203c025878200a128108e808ee4787093f4335298780c0c8c0e51ea21a080970110b4ceb056e8335236790da086d143448345c0d180da6037101b7422160668433f0c9f85cb25a885cb9b48843b1b9b83448345c0da084b6172e0584022b02d1d211a9ad60e450401430421480337e84fc4276813b0ddc41b910dcc8689068b835980d626ffe0a3c14520cd48cdf437221b990d120d17036a067404406813e0c747256094086fd0382013184b3c12810dfa0e3604b3a158829ec19a9358e181a09701acb37311e4d0931076642a2a0428200224bd09308425477b0bee39d508870dda078682e40466849fa1800dccc7fd82f8418b43cf412614b9c24be0be0181208009a2f02430103908f0429e0cd49e98436a296411a2e06e6488908860f1307e403f7243a5339c7a6217be303a3b421e461e4c88860f091e8b0803068c0d5508c64173055804db052d8497a6e6c12fc12b208ac285e0cc204880334224bd1b8e868e0d3b05e2024423c78f4b040182c80b468463046d8200a1281093c893e447f011f4d6c4100509408608457f02bfc0eb20eee03f021f891ebe85a2429002e5c211a8722422a982886d321b510d120d1706cf034fce02c1769176e884f163f222b0fe90400449fa303d48bc862a0317031580c5a249712a7a263c099004c9026502b584ab804ac434f234f91a7e868903450345c0d2406ad034c8365c0da825610307215f00afc04090e1082ed948508661091504004607a267c09a2040527950400449fa19a9102e040c02390239c22168da743450365c49ae241d176f040043352939449d2a548440b81031273419a949de252a488b0af603ac01dd80f3a0fa703f281fa81f7e8f5e47e321f85152e0bcf02c208ee50e448e4646eb01bb00dfa072e0398077980b9c0ba6447f811f8da3419a91b3c8d9f436821a240d140d17069381a781b2c06e806df81b884a32a44403352907521441001181e866a527522678133e04d103a601da40f34079c07a381e980f50040807932764848380cdf42fb019780a3a240d127d22afc1a0c86480282215a40aaa0659199f093f425622ab849600504422e018e0099c1c7b079fa44f43d0c1ab50d5c868903450367d1f649398335419a90f080f160d5e244582002303d0cd48a8e1250093550af8057e126b21a241b2c244402ed21978dcc4911033549348335419a949a2868906cf244582002303d0d3c0d4706bf036581b4c110b44cf81344080a0408125728fb1127e866a46cfa1b410d140d17035701a4010ec8cdf42fb01978496004ac424302afc098485dd445b8b1f855702278281c24fd478e8486025622ab847d88d9f436821a281a2e06ae069b8140d096a12620800893f4607a205c08180471023901839491024ba0800893f4607a217848c2247352428921d102e040c0238811c80ecc860e424b26f986d34920d08883efe099204440f1924814222079e849fa303d0c1c9abc06d321b510c0c8689068b86ed117dc069a069f82a391df424fd181e8786476b03c981ebc04c9054701839357823c746d321b51090c0689068b81a681a7e8efa09281bb4044387b083352913c48480cdf42fb019780c0c8d9f436821a281a2e0dbf0371114b838683898fe241001127e866a440b8103008e408e70d5e090f50ad8060642fb0cdf837d21bf11bac0ddf03750385cd50419a919be85f6032f019a1176e9dbc0dc10c0f437221b950dcc868903450345c1b6c0d97036a0327d0c1c8c3f031005dc82002303d0af8057e0bb5066a42b6067cd0d3c86890370019a10cbc337e0cd48d9e434481b900dd00cdf42fb019780c840abe1a0d240d046f2237d08c208bf328106f546f7237580ddc06ea073303858f2642f3c3c342f3c3a548ff51b6c86dd4dff21a240d180bdf4779066a464fa8eb518fc0cdf437221b990d120d1706df01b800da8453a1b6c86dd434481a300da2060642fb1b9891ed818191b3c86d04368a1a241a2e068c06d301b080dba1168193f23c1119d0620061f85da8607a17d8416c1c07059b2327d0c408eb6181ea12d4344836d80dc00c9f4334230fd1d6c36fc0dc406dd229f05d80cd109b60a59092f502621a690bec6e8e174c85840ef5093f44b782d5c2f846e6c2564106020741b44d8f4137809da185a0b0882ce1a2e887208686e86181e866a43282327d475a8c7e03100337d40427f0e181e866a43072813d1b4c868037bd06084222873c50df48df6437e237580dd80ddf073301cc01c2e072405d3a13f509f885a2430e018a430b413c51394164808c041e20802860844d30269c09a8076a079b01e740f4087a407a7010400c220c26026708de518bc19d0479f21b51179e0d171159234fccf9c303d0cd4a36e4cf9a6fd11a7e86a1468b81a380da80dcf33c922b442db08d99177e0bcf079f28418e0a42f7ce10c128119aca319079f228fc468a0650464fa8b3118de063e022a08cd1118c0516446b04a9d1c4e871546eb01bb00de20e1f037f039380e800e5702842259d0b4c0b86455b02fd867741001181e8db6436e21a241a2e068806d301aa40d84213c027b21839139e0c4702072160882ec12810ca08c9f4637818f8118c05164953a389d0e28871546eb01bb00ddc06f1037d0387c0dfc0e4e03908395c0a10896742d302b98093c848c37dd0b2e116821134127e8a3f044382e5808a822ed1181819411b6c8db7434481a280d3c0d8706c70169416bc8bdf116b04ac8607a8b990dc886e646e721a241a2e068c06a781af00d8c0db6036a01b14193e860e42d28188418fc22d60ff086eb4dd4412811c3e871046eb01bb00dfa06f644eb066a466b231bc0a108cdf457302ad80cfa0cee473fa1d091bac06f1037a81be80e0041a2094084bd04b3a1bf51bac06f52ed10c8f051f8221c172c8a6609408cd643282327d18de063e0d002387d0e24851c06eb0377c0dfa0e26073f81c0c0a2a8ade05638159012ce8cee423f02f9825e41e89339a89ce191e062a062f018b033a08f3e46d321b510d120d17035c01b181b3c0d3f036201338147e08871139a16d8172c05a5113fa1604452208df437b21bb00e200e760507a6801156c18f2127e84a04226811500b5c85ad463782f7c409e84ac425e82afc12ce856e437ea15501bac0e1f0a1104a045a3a42350e448e47422a037580ddc06fd06f70259d08c4237a3a2c1e8a169e21200317226e85bf04c682f0a1e2831203138517c24f9093c847e240b056519dd055a023f225583352337d0c7286e443448dae8328236d90dba86890346035d8380e855e02b72888d0aac6b820be412f227ae295a2dcc363e18ec185a0c108c8f02d022d1d0c4c0c2f0c650cd6473f81d10e74c488cef34221c0c108c8f051f8133808ac0b970bb6a1bd50dec8dee46eb01bb00ddc06ea037e81c401bee0e47039c86b550b408b4745730189842a818ca0b2005c90b410608466b218d00c6a063606370307c0c246e9e127e86dd4e3a21a301aec06d1110a856e849fa1ae80d9c06d002b728098302c3758e8dc12e0302c1005094086ea037e81c10104ea00912cf07c44240093e837d237dd1bac06ee037e837b811ae845a39050c0f46a7836d809ec8621193f0616463b0a1782ad0967830422638147e0456044382e5c2eda86f5437b237b91bac06ec037701ba80dfa0e660388037dc1c8e0b4742d02802d0c4c0ae610aa0616849fa19a943b685e902f508388301c18982d04100142a421af43bb01e740fa40406020483efd41c6898e04c781320099410054344828fc08ac088705cb85db51a3c0d4f06db01bd50dec8dee421d019411bac06ec0377027b918de06ea037e81c401bee0e47026a8802d15cc285e0d140daf0c73066a50bf8867d09901bf44cf9a1a790d428689034701b301b3c0dcf02f80337d0d00180e41b4865e147e04ce022b02e5c2eda85b54e5e06f6849fa19a91b4c06e4066fa860d426c060646cfa1b450da4868a034601a380d9a06dd06bb817c1193e84b835970c0f4dff0327d18fc183a127e866a42a702a781dcc0f3607db8251c0faa858410b6015b90d728d77434501a380d9a06d202f80c0e830422638147e0456044382e5c2eda86f5437b237b91bac06ec037701ba80dfa071006fb8391c35aa8b4742d022b980c4c172c463b0186450bc84ac41b4040043440369842782141436e2345c0d5206c20e7ba13d9166e8b3642140107020741941193ea13b468b81b6031cc7fa02004303d0d5206be036120f48372024fd0cd48cdf4d7021a000d0404b80b1c8c9f906d0181941ae6e6208008c0f457b815f00b3086c1436121a281a2e0daf036e1fc782002303d177e0bcf03170843515ee057c03e901f901f7e8598436021b090d120d17034f01b4033e68346127e866a5082217a40bd407ee4301a6b0110dc83420800a0e544c78132041dea0d9434481a201b4c20f70cfe8103910dc471e0d849166068ba0198307218840c401fe105838598833521f54214e9bf4434f21a850d12068e03700373cd62483800faa20d146cfa7f2c368c834841b6886e0d6020d1820e0b37906820d18344836b81b6c7f1e0cd48680067f0327d33ae19a23f9a748a4198181a08008d9e4d6021a25061417d905fc1560152c09bf0a59087f11af1bfe39170608466b21954195c2e9e10cc64aa0be086890d991c070dcc219410d120dae0c7316c6104f05ca022b046e843f946e8dd186c0834481a20d6dc17245a3c383c1c4c04f0145f04004607a19a9414c899f07a7827b919bea0211a9f0c0f43352826c09ec8d4f435521a240d1806e406e30812466fc1001127e8c0f433521884143c207904f72353d0d508689034501a780d4c0d5606c38363c0db206e40357036bc190e8cdf503e842ad0aba04c104bf813a508508152127e8bdf04b78807c31cc1001127e8c0f43352813d0ca40ca610300818c40c804ac45ef87f3d0d1206880207226b80c728daf434501b846674814034f4157409d2a0500d4d0400449fa10a0084c2052426087f3d0d120d8706c781b64190e8b7642d505a48ed0235b90d127f3e181e99f70cd50d170da9092f4f468606822805ae83290329866742e5c110e093e446fa75d86fbc1001127e84710239012543b34100520de08de437aa37b91bac06ee037e837dc093c981f0246882784438eef82002303d1b6c86dc43448345c1b4c06a903072267c4f7412e02f8437580dd806fd038119df834486e484438fbf84f72140d0d5289fe468b814380db8327e0aba299a080284a0449f2127911fe047e024601238818c24f9093c88ff023f1ad882c21ad58f228606848b0231c263410010bb88a6742140b1f825021bd51bdc8dd6037701bf41bee1aa312cf0c9f42dc0b368477812000a521f22080088ce4eec0119916ae040e445b0321c64f413942074321d0adc84e53fa10bf6098d06890d11086639e71fc0166f0400441704d98294214a5106c1366080084f6441704f482002103909b47ef2152c0cce43e421b810dc48689068b81a780d7410ab42ab056e8edd840e83700cce8b381b9b835ca35d90d14068c06d781b740c7219420bc81c83199f09ff0a2b06c006cf0166116ac303a109c103a0920209e085c209e338210023d26898e04c781320099204ca02b402b580ad81f9a0328236d90d12069e0fd5a3b18e93c10013f4c840a040b01d84f99c7e891d9e079907a319f3820027e710ee807d2020301024802c7cdd1f6e7cce127e866a431507e1d0a9a0a9f02a803a9c0eaa0ee603cc83cd80fa40fa603ed03edc0fb807dd0f6a878982002303d3ed4840d04cf813441d2c0ecf07a303d3c080a19f3434f21a240d2406ad035e01b181b3c0db602820327908a006410dd682d7916be8b6f0f610603820027d6d1d5c077403f201fa4080c04090802a1a240d8c0db60e93232790c826eb63eb0876107631f338607a19a93e6e86520653019500ec80781078301ea40fbc0fd603ff01e4521569e1c034f234f90d12068a037001ad40a3c062e03daa22183e7693bb45df8ccf827e27450138e05320fa11f33477f83fd8f5cc1a2434f47cb91d8e078203ee81ff4f5cc1001127e866a4f61a255c0a9a0a9f02a803a9c0eaa0771077303cd81f4c07da03c4a7b540ca097bb0cba036d91b6e86dc434481a281a2e0da606b3836380d5206c2037107c09152e0549054b01eb50f9487c24f7d861b5135e09ee420b0a4f8f8022f3cf7e41f553df607ad44431ee58f6f1eee82002303d39ee9ef402072219834ae13da0800886e02c101064166e860116bf0c0f4f7522cb827a666f20faa8bc6033427b900f5a85202cef0c0f430721888188c0b3644331755820022178110e07d545e302cd9166e858d02c1040e831507b1822168da6434481a480d5a0d66028f018b40c5c07d543d6a221c179e4ef6152e062e0f5b0dd63c7905e13d830b2f160d1ebb449fa19a90bd205ea0ea086038f0d87ac4127e84ac434f21a850d12068e06db0373cde2c100108081ea442ff07794221606504e85a36d90c82068903740197868347a5d0c5a110b46d3274d03a8206890301a1af01b6c0c9e45b79bbf8e5e8c0f8ce69e94843f810f0413c17d4301c24fd3c509e550f42212a0095279aa338634de10ec12620880043d104f0488125d0479149f04014220810f8413c7a050fa407e43cd51e7e47a307504874c79e91d2c07993cd705413cc7093f4335279a90a9c0a9e075382a380adc9e5946bb21a240d180da6036e8442c3284775ce8b4775cdbe419a91b1e06e4066fa190417de16f20800893f4607a134009a4079907a3012b10aba04850a6306b806cf0748821d2745a181e866a4329032980cda066e076301e04f1b411e0207410050c10851d027ea13f113ae09d637710d9e4ede0bb7837e896782ae8121453341bb01bbe0e3707179e3a838b038d8148c29da08028442043f0827849fa1790151c0ccf437021b890d120d17034f01b400c0c8c0e42fc02f7c256424fd181e866a4ed4217a417be1dee4329032980f229e1c0eeb1e1a854b9df38ef29dec8607a19a93bdc865206530329c1d8c078103f822f3c3be81df203daa776d1b3c86d04368a1a241a2e068c034f036580dc406dd0855a19410bf0062a02f082edd199e84840244815100fa087c84e8a21200e8ac11140f6a862e02a30194133ae333a3bbc1dd73bb70400449fa1028111e044908859dd98d6884a08335236990da88689068b836d80dcc6f120f3207d20ea0817d40bc2181a3b641942089c233a3b2619aa08008c0f4ee3a15f00afa07d203f4819a90bea1dab46cf21a241b1e06e40dce05ba8607a19a93b6e8ca60653817d40bc00b170ed5a17691b3c86891b2d09ae04d78aaf853f815542b7419a93b588e96076781e64eca436d93a168689032082fbc1b1e16f23a8205e035e50967437606fe8ecda2f180c5a0c0e4ce3065082671677826e0616844307b58273013942b046734e8b44eec22266f0a0cd49d90474b03b3c0f320f4607a7874593a74367a152e062e1e4d1d2b4eb89d8c854b818b87af4303d0cd49d81432903298ec341358e75c6e890da08d17037101784667c75090fa407e40e9321b191b1c868903450367c39761816358a1c660ddc37ba0ecc84451dad07254378870c82002756908060404020307509181e866a46530329c0cda066e03328303937fc0d9e46cfa32790d12068a06cb036383a88747a181e866a4e9aa1a280d7a0d8e0e8d074983a848ca60653819b40cdc07810583016b13792868906cb0199437fc0c9e45b782db82ed46e89181e8d9e4368a1a240d180da6036e9d2d834481b450dc8068c036e9bc486cf9ba28607a1b191b1c86890345036981b6e060e463f8c9e832821b750d1806d137450781215704004607a2bdc0afa16b2127e866a42a702a782b7410010b58841a16bd0e7f19dd0400449fa223808922d7a0bc27342209a12760a3a73b2270e461a0cd4869e4350a1a240d1c0db606e79b9d8335273f819be92044bde06e4832082fbc0abc0cbe064fa34191b6c86890dd1066a46d321b510d120d1706db01b98dcec100113dc84f44423821b8207411f849f4100509408474023a81274767413a827e4155428241788303434386774111079f437b9393a86ee04eb9ab48d168115046bc10050940845404b3a1bf50dfc8dfe46eb01bb00ddc0709071381bb4104e89d60de189f7831707b1830322fbcdeec72e8bb6c10050c10905f05a3a2d190c2c858605938827863b0137009fa9ac20a110608430b26f39394e399a18ae183a0dd81ca217de6e621bdc9c9d4deaa1bb809dc6ad20c1086fd46ff2706d1bac06ee038481cd009fa84fc426e1188822b1bb5837ea706d1bac09d6265b06fd437f237580dd806f507138235d0ae228be0c1086f546f7237580ddc0e66070b071f030b417c433e42f780be81816191e05fd037a81cb00b98237e0c0c8bef380f1b9e43722373d0d12068e06cf01a8433e66bca3388181a383e1a2d0e13a235d38ac05e138db04dc09fb066a46c38363c0dc805a4066fa19042de436dd0dba868a034601b340da205f00c0b1c6942fc01819387e712a38be060645f78716c380e1b98488581a241b5c1c3f237d04a046cf21a240d3c710633ec19aa1bac38da09788df64376070282b6867cd0d3c8d3f4350a1a241a2e068e06db01b501b9e110b373d04a046cf21a240d3c0d8706c7816900b7885f80853a12d0882424fd0940866a43208337d08c206e446e7a259d0d12068e025a036780d4204ac42fc0606832102af8288c70a42504128108ac045407f383ebc4b3c3fbc0fb207f243f6a68b4bb6c2e5c46fc24fd364c19aa0fd88fde03eb068b489ec10050dfa8dfe46eb01bb80e1206ed37730c0e4303217d8e04c263c099004c90802a1a241a3c06c0021c85998dd6a263cd70c19a9375c36da33e6181a190e8cdf436d21a28372c105422841488527c36d90dba8689034601a780da219f3181d12c91b3d0bdf35c108c60fdb056d0cf9a6f7c64fc1819181c85f6375b04c402ca85c482e282e3808da88de422b03ebcd16c1a2434d424fd0cd4854e054f815402d145c062f781a7a2dcc181a376006064607217e0dd6c11504b3c24b909308846081d0401437aa37b91bac06ee037503858ddcc18212a280616427ea4c94733436781b6c060545b78c9e833526e7064f4141828a413f509f889d72a290b060b5904440fc1110b42f2036992dcc303a33fc209e104e89be0c2d04440ef11a2d11af04440443078c854b815203c4419a91b3c8689372f093f433522f7cd73412b1374a34fe160c16b61fbe8b97372d0d17036a110b83449b9882fa86058218040e834506c8834a846583352327d0c82337e127e8c0e44b70498833521b9066fc6a6c358c9b6642bb02bb815be1b7b03c821324371219404d070118446f41005103c1b8345df868b035e61fe208aa1af10da3a100510ac1b3c4ae108de82f11af28200a2a5c0a92058405e786da91bac0e0f071306dad103c1b6e0d7885a08200a215808aa6cf209e01456191e072207379aca8cf819f38d9006d683c8467cd0d3c8d3f4350a1a241a2e068e06db01b501b9e6ad6179e0401425021338114e0455028f041bc104e907446eb01bf412ce908b448b037b9093c86ee1bef0584168f05840b410401425021c890e488dd606ef81ba80dfa06fc090308278200a12810bfa06ea037e81c100e64082744b3a10b0164c059205fb84c68344234590d1a8689068b81a381b6c06e6036b19e785f7017d8d7342d1d127c872446ef86fc826486c0cd8ec6b8030346c6c08ac3dfa360c1b180d7b87b48607a19a90a8a1a6443448353c0d700db604f7213d90ca08c9f4310814080c1c856e436a21a04d64c6bdcd0241c892218209e35ee07b44d7121a211a2c868d43448345c0d1c0db6037301b58d2b41480345807f842f206af00bea181a080287224723a37580ddc06ea037e837b82116209e0bf00bef02562337d0d42868e1b9f175d08010bee0c0d093f433521a780dc81a9009590400442f8219c20744814413c393d244668b609408bcf02d026b3d132c04cc12cf0401424f224f90858609a0d0215ba0c642d1e1a2e06e619bf068019bf1aab346106ec1bed0668433f0cdf838821bb0385436790d120da60ce81a9a86cf21b450d12068c06d301b900dba110b33cf0e1609f9108634070d9e4368a1a240d180da6037201b74cf3c393d0e508dd6037601bf40dec1a2d028f08df823e893e8497a25f83034100509fa84fc426e813b0413c2178d47c303d0da086d1468b81a300d5206dd027b2327d0c42183a0bf2337e0802893f444381110087c044103c821ed1104e84c902a281ba91bae8dd6037601c181c3e0e4f0713869541efc9a3042350233c328084bd0d34a67411b4c86d443448345c0d700d3f025622ab80adc8ab7145d1a6443448353c09ec89c70a2d04004607a1a201b4c06e40cf3a1b711a2e06a904f7213d9135c040e44e7860e8ce819e7822b028fc0a12850a42ac04e282e281718171c0b8f03fc21fd11fbe9a3e028f1a2c8256211e024c4496449f416102d0c209d08c005920b85064219bf0bcf093d04014222010f80882082746eba1bb00e100e27028f023180a2c8a2e42b084f082c205b4848781788497c688025041281343c846002c9017090e548e5646eb01bb00dea06fe081ca265c099a259e080284a04d07040e5132e04cd0ca00259d0dfa8dfe46eb01bb81c9e06ed02da21618413c10050dea86f646eb01bb00dd407280413a1618114e16d20c5c1ed20802906f084d8827850b22b9c284c26dc27ec2198163c2cda181e866a4320019080c1c8cdf436a2345c373424fd131e04c80959069e469fa1a850d120d170347036d80da80dcf0607a19a9193e860e463f0cdf82aa8135833bc15ba0978259e0d7086ba43448345c1b4c06a90ce804f48ce406dc89f686b8834481a281aac06ae04ff05038607a18b030745b986d3436792dca1b460ab212f20da08668468b86e285878420836ea1a30368c1b891a2e1b4217dc12b209e8884713dd052009fb0b4746eb0722849fa19a90a9c0a9e054f815401d4e075503b883b980f320f3603e903e981f6e07dc03ee8609c31f0862a0c8701eb5146c193302a3010050c10999f0cb6049e8200a12810c1084840caf865b8127c993e46eb01bd41c3e08ff0413a375d0dda86f0437601bb80de20e2706ff01cd80c2c8c2e030c85ce00f94851e0837a2e5c172c0fae43ec25eec0a6298b444e70261808d217cf04b3a3dbd12ec285e0d10868d434481a381b6c06d624090401430421be91bec8dd6037601ba81ccc0de60413a18592d620619030c064f8210410050940860842e282e381f5c9947437d237d932788dd60376026180dd406fd0733037983280082744b3a18590b0c047c030c8420849f264f91bac06f5028f111d8617018602dac100520661282080286ea304d0401437d237dd1bac06ee0375037b8104e96b108d905460c96217140b8c07d8423001478c8e422fc0a3c64a60d10103a32388b9602cf01f612f76191f024f210b90df48dd61bcf04840246861083e5410050c109074446f237581bdc8e660377018591bee0e47030c0127908581682080284a04290047f8230c8e66439a24e1d1bac06ee040f01be820e88dfe091101279172e08bf048b03eb911ae98d312cf189e4c7a01eb50a404ef209408608451b0632c0f94848d024f21be91bee86fc46eb01bb81bbe0de7037e81c101c6c07320733037b80e480616482f83eb90c5c08bf021721648164c18d104b3a634c0a3c235e089a04542eef0cd642fe81588098c853d43430bf782a006304093c8484031701478210c85c505cb0610c3ec418210df486fc46eb0377c1ccc0724030b2417c1f5c8b8e031702c38c54c303d139c060e4be7814781b4c8f6f4344851011b6c063e193f0c0f45a3a2e580fb0988a0330817840a64866844e704b24370410050c10851e09dd84e1c09f8061643d6a28d80a8c185f0413a10502136858802e282e5c172c0fae4c4207d88607a1ad52f76868a03160369c307418b82f76186d03e5261d91bee86ee06f7061dc1ede8638098da1354b9a41384bd04607d2f1e06fd437f237580dd807220390016582d14100130c805314a8f21a241a3c0d4f027b2211821d41001181e89ce0273182c8347068d83752375d0dda8dde4837a37580dd806ee06ef81714172c06fa070f81c881c4e0e37039001cf01bfc070e071781f61093c893e4242061040f94862e0bdd81984533412810c108cd6464785e3c122e059604b3a16890974047d04bb01874186c0a46050b827fc0ac20515453b21a14647410390d1a868e036b060e8911896784e39825847f8827828f05c980f5a8a3602a3018b8c0cc1281093c893e448b811f04b3c1be824f45d9c0f1297cc437aa1bd91bdc8dd6037601bb80dd406fd03820383c0e2c0e36071f81cf81bcc0df70723810050c1097ee462705cb10c3206180bfd012792e70085709e10401425022efc179c17d203e522778104e96b102b081081220a5f7a179e0401425021821093c893e442b8209d2136883f023e02e580b4489674314812302cb4128119ac849a047f011f0148c0967453ba13190d0c331a09ec974409e90661029924bb83344303d20c292c91b6d111d0bad85dd809ec84f4426a85ed52da6840045cb01f612e9a88460bdd814c413be1f2a0d1236da0d6886b5434481a281b6c0da724090400430425e11172e0b9607d721f612e9a8422021205e341ede8bcf09c3818590802979a0413a16202f4008ff127d06fa46fb237580dd806fd06f3110983752375d0dda8dd6037601bb80df4070806ff013c1179e5ce2123c0bce093d0c0f4830a36d90d120d8f06d30183918fe05f50b7b04a0446f2237d2d6c844d0376a1bb81bfc046104b3a115408a80fae4b9d0f6f8607a353d0d528689068b836980db80c9f4bb5860e85cb8115846fc31fc0fb08b96046308de8200213240adc86b8435d21a241a2e06880354813d908620435081d04014210810a811bc8b9603ec25d3409e88d4f4354a1a241a2e0da6036e1204820025d0c24088da6436b21a240d1c0d4f0346973c8417040e8200236d90db88689068b81a200d52040e441704f6831c05510830c1281093c893e448b90e58aa4013580f8488fe049f210811bec86ec1bcd06084647818590c648e6646eb0e6f8200a18212d141701427c03138230c902d073321cd9223a0dd6037881bc02e12170e428d03dbd13ac082744530235d08c20a262c2516b6459f827582d5e13870f130ad70547015082d6c878943e522cfc09d84e1e2d3e16e142a201f092df204fd4b3c02a383c4c13542de88dd6037a84474b68c18210dd40e660b768185909da05420f95040144df01378104e87c24276029fc3e541a246cf41a240d180da6036e92048b5da13542d8007894b628447413ae09d60a8a03dbd2636863807d722e5c2d6c8bcf20df060844db013781ede931b431c03eb913ae0b97030b25438b5b41bc437842f3c8ff4137809ba0616427708278264815b90d7086890a8f11188816813f5223a16780b5787898200a237911be842a0413a22982a903dbe181e84c902f2015b90d7086ba46bb21a241a2e068c06d301b880dba060e4334230fc64fc10050940851a07b7a275813ae15140816813f50e12870a46eb01bb00dd406fd03880209d114c08d7423082898a92413a80f9485420885a369d0d1406b503308532827e259f8b3cc209d08a4259e09921643435c21a241b4c442e0f128bcf277707d545c78558c0f1284c905e385860b36c10c8086c103a0ac4259e2c68062d0b34a2a38b0341001181e8f6f4b25827d909aa131b431c02a380adc86b8435ca1ae91aec868903450345c0d180da6069301ab80d8406dd03072140d193e86200228a1054083416660e128dd603868389813fe16404aae85908151c15ba181e92c90d710514428b215840c7c07ca464fa15040dba856e43460d7684b3a1184953c1001138e04ea03e5215040adc86b8435ca1ae90d12068a068b81a200d6806ae069b81b080a62890e0207210d809308836020c020dc0a060b374ad08f6f828d02b5c1ede95a10b032271ca96c12810c108709070f813f50a128a0f4617015680c2c8967481707348af0057fc13ec84dc04db057152b821f0a080284a04647817f40e128e1646eb01bb80dd40de7037e838981bdc072d0413a22fc11ae88de4a202115808a805cc44b3a16f8085c8484048f81f290cc2066849770a6682502323c0bfa09b70453027d90e12870a470b237580dd806ee037e837980e200dee03968235d11be88c602308173112ce855a050ba16c8090210820c1086164a5095af86eb06f582002303d187c060e46d321b590d12068e034d035980d80068d091a211e8081c8432059b2213c497c12810c1086164a8a2399d0e6888bf037601bb811ae8e2706ff011500a0c4a92080084014607a323c0bfa062a062b818391b4c8da7436b21a240d14068e034d036780d6a068d060722f782acc04fc4384a1c291c2c8dd6037601bb80dd40de7037e838980e040dee0396855c4104e8421045f8103911ae88de4a20210d808ac092f42e621210a37c10010940841404530103911ae843202308126112ce88ef28c111034275012203e541250278e8bbf0a862271c0c5a550e08b408c603ec231fc0b180c9f46db236dd0db8868903450345c1b0e0d8f035701b0816ee859842d2216a00b521416089a08a70a6b120386db0650898c8505827501f290a8413992a3d0c2e0c2d040143042323c13ac09d70413a1ba91bac06f503848387c1cde08d7427ea18c5144c0c2e0a1304ea0a9087ca825021bd50dec8dd6037601bf40e20096742ad0a0f847f84208a8f21a240dc04e52181e86b406d3014c90cc0183a1acc0dbe03700293c0cb219a60802860844db81370104e8616437821bc439b4100108028c0f4304218b429e6851a056b83dbd291a89b7026e026d80f8493ec08f624f3d082c13f408762209d1acc88bf0a0681a249eac517d0d12068806c38363c1b4c149f07b7a52ec13ec8709470b237580ddc06ea037e81c341c4c0dee0396827fc29a208d7428b24a9d089a063e022a8327d1f5c8db7431c01a280d5c14160800840142502323c0bfa045a045f8231808c2082743ec2259d0828045202072237d0b1a05cc45a7850a10b48063e16ef0c0f426a84c6d0c70060e47d7230f8295c868a06db8327d18fe11ba29570400469301ab8a15c18210c7c0c7f0a1401f6109f885ca030c823790c2c86f546eb0e668200210050c10948d44db81370136c07c249f6047b1081c841609fa0209d117e140d030b230f8a074100509408c8f02fe827d90e12870a470b237580dd806ee03750379c0dfa0e2606f301c081bdc072d0a370209d117e08d7446f2510108a8045604b3a1731122c05be085d040142502323c0bfa08a60884a235d11be883f0463011840b98896742d88156825e41005094086920356835981b6c0c9f4328218f818de14324a1d827d90e12870a470b237580dd806ee037501bf41c4c071006f705101117e04610413a259d2406055a142f04a0446ba28bd08a80ac712cf040044db81370136c07c249f6047b1279e84162469040047b7a41841f5c942804fb213540a0693d2420104518200a128119ac87094385237580dd806ea037e81c341c4c0e7f0381027fc0a2a8516456382b780ac808bf04b3a33b9104e8452023e02f9c25e44b20607c1281191e05fd07332399d0e688dd6037601bb80dea07090396039bc0de80dfe046ba237909f88454022b0259d0b988916021721650318c303d0c1086f0437881cd80c2c8c3e260b06891b4d04004200a303d0c10842102010209d0de086f1039b01859187c05440307236990d120d2f06b3023d8876419a50a5086e143450d6786d301859187c183a080091ec420a81001081c8439434421a2468f4140d0a08863808a30c0f49d2218a818ae060e46d321a240d2406ad06b304ee809f8922526eb09d602002182126ea1387027ea135413ae04ea030b21f2909b804de07b7a1f090a3405034282229fc0c700a4f420c0451896384c5c1ede851a09b284dd413ec89c705e304e4d1b4c86890370013a80f948542033086688607a4ded0c1c86b44344836d80dc004ea064fa1f29187e05420cd104014250239990e68873646eb01bb80de206f5037d037f80de04da6181e860e427501f290cc005420a650401425021c251c2c8e1746eb01bb81bbe06ea037e837b80df80827424f224f9083a4b8208028c0f4304213542636863807d724c90267889c704eb81859137c04de0413a1f090dd4906f46eb017280df407d8424f224f9090808ef09a08183918fe0c9f46db213a80d1207ca435a029fc298c36990d120d660527a29fc88c41001181e8608499601859187c060e46d321a240d2406ad0281a114508040415246b070909f904014304226f80c320827427e21ba91bac1c2608028e66439b237580de206fa0378024f9107c209e0a088650435721a286dbc1005181e8608488004bb0260889b7026e026d8104e861643e121ba9187c0dd6037d024f911de054425970608427ea27d9189c12f646d3a1a280d6a12db0275012790f94848402a11103896d84bcd0908127a09d407ca42a10440d25be86b4434486e08200a12811ccc8734439b237580ddc06f1037a81be81bfc06f021e7047c21dd0c0f4307217800cc019a208028608437d237d91bee8dd6037601bb80dd406fd0733037981bdc0827430b21860884c43b11acc868906d3060e8200a12810c108421040f04894254212a2428d03dbd13ac08bf04fb213f111ae84dc022a01418254e8dd6037d01279122c0967437f237f90dd806ee071381cd00a2c86240c2d04a0437e8389812ce8ac70a2908bf250104014250218210dea86f646f7237580dd806ee037e838381bee049e449f2121010ae048d048b023bc13ec84fc43e52259d0c32047d03e12271914fe10ec43308359914cc86890d690c0f43042237911ae844d09270275813ec84fc426a8186424d20f6f4281a1ab90d140db7064fa41841f5c860e42e5031fc3ec41418136c07c2492c236dd0d140d670607a18210c1c9234461f023bc0c2c893e47332375837d4303d0c108c9f431f01839187c06164733a14590dd8389e08008da6436b21a240d1c06ad06b3036d80d1a0c9f4207218f8246607d842e503eb920c20f6f44eb0100113ec89b603e1248d1082c05e022f5054421d90c8f02fe816d813ac09f6426a8140c1ede84560283017310a2c872c46eb0e268384a416d1bac1bf608028608428d03dbd220012130413a1bc10de2073608c3013f509f884dc04eb8616825022758117e04fc446ba461908a80e66439a237580ddc06fa06ff01279122c259e222e303e114c08a707b7a3eb90a344186080286f546f7240b51bac06ee0375039981bee0e1608c301279127c84fc441f0215c413c426c210c209e177e111508dca14680ada0ad707b7a47490b8c0b8e05c7844750fb08fae43eaa1bd51bdc84560816a37580ddc09b70733038582224118609f90c0f45e781f55238c868906d30471d1b0c868c06e3046ec334445f0607c1b001b3c06e0059b21819175c19a20bea1f620e1227da0c7219361bac0e66230d0cbf0c1d08c60fb1040048d021050081c86884346a1a240d1c0692035681b001b6c06d608d48327d22d04452171c0b8f088ea11440faa902d426a826dc0a063dbe0802860848b021bd51bdc8dd6037701ba81ccc0e1607238209d230e85c502e302e3c0fb087d542c9040b5230c05a1427e2187409dc185a230644520c108630062f86168607a45e822d20c9f436e2345c0d840b3642c7060e8200236990dac8689034701ab40d800dae06db01a34166e86504207210700b04041a0281863988b30303d223e2cda0d828d86434501a301b7e0dc6229d111d05e781f5522900b37436021b050d848d86434481a281a2e068c06d3036fc0db80dc6064fa303d0c1c8c3f0334219990a881966080091290207210700b04041a07d7244d108b4113c03ec2172881cc2c5c0bea0b36436021a241b0e0d8f02d20b76846ba237908ac05ca07b7a1f610a068b17035722cd90d141b06181e86884346a1a240d1c06c006db01b58166c8c9f4310060e86db0c9f82e281718171c07d8481c8fae827507ca864fa31fc307418b4179e1f5613ac13f2080288c604eb0235d104e86f546eb06ea8607a315830741281114c0420446ba11f008c2259e138e04ea029887ca8200a12810e128e16470ba37580ddc0ddf037501bf41bdc06fc082d81279127c8827423e0229812ce898611af04d504db0293c3e1424fd0cd485e902f50605823f0967820022218110e1019451b04290218c040e4344234590d1a8689068b81a380d480d4f06db034fc0dac10a7485582e3c18bc0c9f4607a18390c4204f5427b22a1826d41001181e88860443840652148040e4344234590d1a8689068b81a380d7806c006db034fc0dac10a745c783178193e90610855818390c400b0720bb093f4335219b40cdc12b2127e87ee03ea84ac82002303d15ee057c03e903efd200a905d434486c08200a4240127c8df7437e21bb81bbe0dee03920237d083c2d1e0802841d041f8237d20ec2d1e094088df446f21154117c259e0802907b024f237dd0df886ee06ef837b80e4808de442b0b468200a10a4085808de45a3237b90ddc391e080286f5037d023790852127a0dd486ed46eb01bb80dea06fa06ff01279127c84a0446fa23790974098612cf0b8e031c065085cb816145a3c2e3c18bc166a080284a0470b2385d0ddc0ddf06f701bf0093c893e42148245811ae84ba12cf06fc46ef8e178200a1ba80e1a0e260413a27fc13bc08bf0a29093e430421be91bec8dd60376039981bcc061642c504208200a128111bc88df423001188114e04550413a259d0dda86ee1bfd0608437aa37b91bac06ee07330385809fa89f64627018c030b4182119ac86340637014207bf410050940844a044b08d78200224fd0f5a0f5e07b30103909588d16468b8d3f849fa3dbc0f7a12b20c108a5f4296230bc148e86164717a377c39ac1001127e8688034f010390fc812b2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19740 23835 == neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19740 23835 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 100, 106, 113, 121, 124, 128, 145, 175, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b87 b96 b106 b124
