import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113811198697607)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619751945)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 2080612379) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120453641))) (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 51132727140421) (.fork (leaf 51132727140365) (leaf 59929625468997)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676))) (.fork (leaf 121509793849541) (.fork (leaf 121509793800333) (leaf 130306960629901))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 122609439694991) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327135043605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 123710025212121) (.fork (leaf 141302345490653) (leaf 123710025179345)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 123709890961617) (leaf 141302345474265))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 2039929) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4260199))) (.fork (leaf 4211055) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505997) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4489661) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x100117ae8fff321622068096204b2025a03b280ecc0efe03c003d381e9e07aa07af81ec51ecc0f6707b581ed8b0780f577141213b813bc0a7b029f029dc0f48db5b6df01853009600b6b02df03cbdb8c287ae6fc9aa818483a3ffcc84488aa048783b181dfe0790479303caf179c3ffcc7f28a3b03b601e180f5007cc07cd03e9c0fa88fab03eb01f600fb264122c1e0f9e856b96f801e6c84b006931902c5d0390061b7c8d2f06bf812c0145c09e63201a146af2443e19117cde02bad8506345c503cd9145c63fa428d5d89a7fb0f86b1a1a2dacc7e68f5607b70277f14ac10051ffe63c7420a021bc10ee043c048f03b781ddc877903bd01df01df45c2471f1160f03b8c2e280ec88d2605170ba051b7c86e04370a34bc1a6c0d37035001ae01afe0d8b06f3835581adc06f106bf048840960059a04ef97ac40ed4851aa625040147ff98e6d10560459022d01d880f120791479381e500f2c0f2e31ce22e280efc8d2605170277cc372ae8146df21b810dc28d2f069b034dc0d4006b806bf8362c1bce0d5606b701bc41afc12212f5881e1113cc051a303117970783560f078bd8e610ff209dfc50f0fff31c9a1f891f940fcfc5e70fff31b318e39191662f31ff50fff31bb83fdc1ff607e107ff98c3c1face38404f3637d87ff81448146e051c03d02349813bf7f260ccc0d2604ef83ffcc0745e0b0f4162f731ba23bdf179d8dc91f6d8bcec6d6583c04ef98a091fb68f4742e261b785c5160f01fae0fdb04efe1f382f623ffc17fc0c4f03bc03f1c1ffc07fc425818d6917146345b88f07a244ef986e5b07807ec42cd034985d028a2e06df21b8113cc0d2f069b0362c1bce0d56037884884bcb85b810f810b8a031007ec82f638ba8c6648bff03000313c0ef4079407e383ff8c61c07a26c1e01fb1146e09e604efde2887ff98ca11dd60f1f03d803efc0fc00fef47fb1679f16c43ffcc62e8ece03c081ea41eac07b247b718a55c61c04ee04ef01e611e9484b0051b9518ec5dc1005c626882b03c4e28987ff98c340fc207e2b7010ad7b18d08eec5b50401425818c0d08280ede03be18c11b0785be00ee362e50ec9040142f622798c5f28a97054f02a7c0f9c0fcf2c1e5a2fb16d98bd90fcd8bcec5e8d83c1f3f0518c5e509dfc50562f06c1e0fdbb14122778c4ca583c316bb41a6c61c3b2c0edc0eea03bc18b6ec54c3ffcc5b48ede03c483d581f7e07e147e381f9813bf88ca15af6d6e0a3009dfc5a9583c0fd50fdb0258141a6c50c3ffcc52a62cb3166a313c0ef20f27c52761b9461d62ca83fce2878200b8b1d10578a520bd88cdf47ff98a9117fe0cfb03bd01ff1b0782e8143f6236f90dc08d2f069b01ae00de262b002cd18a4013cc62ad4a8c905982a4815280b358a960802d8dc470321be01c5e0e6604d3347b480856ebedb0c19981ffe629d077703498b0780a2ebf6f04014693160f0145c06212fb6a1dc508296d6e0f69651e0f298a260fc807fe31148ff78200a1520b36c86f806f7838bc1ccd43beb0785b5b1e2f0fff077583c7c1fde8ff6313d23ba81e3c0f5f07df81f800ff4583cc37104007137a20681dfc07aa07b5960f01eaedbe00797b75ff0dbc2f5d19bce23c45f581918191c064803ed03f38c4c8583c1fb50ad7069316d6d16d60b8a07a3228b80cd28dda434c81b00b51c04b004f301460c4a2dd7907cb222f925458919187452e1437c0b5705aaa0e1b04d3b719412de5d801f2d2d5c2970a1be01c364c1c6e328738d1f2c8491045f364f8200388c90812081603b7160f00ee086660693180eb09942f5dc44a85f403c901f90c45207a16c1e16f807ebd60f01faee1b742e25a46b10a23c2c1f3607ce30dcb886111dc583c07cfb75a81a4c062105175f3c879bb60f01f3e8b8ab6f36207456b9629808008bd76c1e22a5c0a980a9b02a70101408100620c39f04004483b87cd081808ab022b01e20100e080e078b386e5c3f45be01df704cc30fb234bc1b7cba061a760d4b2eb65f5eb0f722a5c0fb8dd6a06936048b0e9a30e8bad20fb72d3db878d11dc04cc069301998145d7d221e76895f1740a3498146e0dbe4370234bc1a6c06b8037882798a6f6900842f308a783ad586e51f6e8d2630cd5db987dba19981a4c61b670cd028a80a24053c03ce21f1112be61bf42a4840211d6e86f8a7a161bb42cc82798a8815d361f7485927bdd61b5c3670d26c2fd0d26c0750d26c203091e03b35c8b869303ffcc34e88aa03c403c780f208f262c1e03c59b7c03a48c291040147ff986651056091b03b101e000f2287942c1e03c5db7c0077e4517610182f62337d1ffe618645ff02ffc19f40f6703fe212c0b07807ec70a421448145c0a2a03d121f2913cd77e21ffe617b477503d7c0fc00fef47fb160f00fd4e03c6def603a87ff98560c290851230b821ea80f62d83c07abb6f80145c3cbec2c284b030b321db8c2d007706df0028b8763c2b5c958f1b6ac2c8583cbacb0ad70333180eaedcc3ffc1ff607e22c6322b5c0ccc603a03d02279af05c3ffc163e529c30a618540b18c85982ddd0fdf82cd01664b0785bf80fd10fff03d8b60f00b343d5e1ffe613c3098a3bf80f5407b147b3960f01eaedbe00333180e8797c10011ffe040903b701dd90ef006662c1e180e8b152dbe01d8f612f43c4610182002241d1ffe610545b593e38a05261007080a1158115e0790479302038090c5f6e05c503c6d5cfcb8ad2274b83a00a7406ec46ed234bc0d3206c906db036ec1bbe06f43083a15e00b080bd747ff8e815164c2f3b158f078c68502e76b080a3c98b0785b5bc2010666c1fd06662c5303ffcc1bc8a9703c483e6c1f7e07e147e381f98096060ee456b95e5116d605bc2bca879c87dbb6f80bedc079c43ef216e7070c1b511b548d2f069b0377c1bb6127d19bd04cc04f301462f57c17b119be8fff2c1e18120c11a8bfe03160316818b60cfa067d81e500ff887ec706581e89146e09e6bc7504b002cd02798c1780feb42df0b57015940bb602c6354d90e70c31506f581c06b36416a00b7260aa2b59a2ce8715a44e95ffda1bb11bb48ddb469781a641a6c0dbe06ef81bd01b558272715a44e94376237691bb68d2f034c834d81b7c0ddf037a036a8c134db8455ae981443e043ffc0fe2e09503e035e0485955ab10a6404c6037c0275d1bde0e3e4af0c13987ff982201e2e0fd643f5604287ff982140f2381260802e049422c0116408b4091a048d83cb8103e091602580166813cc5b5b45b5816f80f1cb8ad2274a14600dd88dda46eda34bc0d320d3606df0377c0de80daa302d03c69c0bce06229eb8f0682630f0211c96d3170e4d0fff05931073821643c1a0af05be8601a01e11c09a8deb07258f0201e0cae76464d818c4ba0975de0dfc0701072396be422a580eb020c3ffc0f1407e247e501f71c0757612c0755e4a1ffe5db903d0228dc13cd78a21fec5de30fd5040047ff823b8145c5fc9477503d7c0fc00fef43fc03fd80fd4da8c45b5816f81fceda752ffb08ecc89d2d455281495948715a54852c63a1bb11bb48ddb469781a641a6c04b004f301ad81af40dbe06ef81ac40d7206f406d5163f456ca05182970a1be01c0c0454421f1800dbf2688be27e6a212e81f42f5d19bcdff72ffe37f29181c157e09b5583b03df242c9ba062b752d375d3609a90c3a061f0ba05b3560dbe437021b85b3788d2f069b034dc0a3006b0035c035fc1b160de706ab035b80de20d7e09108ad94bca804b002cd02798a5c286f8070301151087c5fca2fe9b797026a57f44bcb81efa098c09a6438b237ac1bd4413928280fdea9d7040085eba33791ffe5fb745f5018a018ac0eef07d701f900ffc0ff747ebb69190b7c051802580279af24c100117ae8fff2fbe212c809680eca07a781ea80f6287b607abb7e85bf4a92214354a34bc1aff7602b6b68b6b02df17e4c3d743d2d0a345f9a297122dac0b7c5f950f5d094f2bdf827980b345c610f495f932ec58f4b8483a3379bb0088be0328035fd0d8086c2469781a641a7406a906ef81a981bb406da047b219a511ae05aa0244a339d1736168a1ffe5f6f07fd81dd81f5407e207eb21330b6b68b6b04f301460bca77abe09997db60b7d6d6e0800df48476b81db81dee0806020301dc10960059a04f316a9116d605be2fae8ee784373a2b828c17d4c5d0239c04377234dc1a7e086e0ded17184767c36f90dc28d2f069b835fc1afc545f2e2c81da5bca88a0656cb05ec466fb7cf10c02067c07eda12c00b3409e6294aa2dac0a3179d609605edf0200a17b1be308a9e054f815400822082605fb02fecb46ebaae05b5975adbd0a8dbe437021b851a5e0d36069b814600d4006b806bf8362c1bce0d5606b701bc41afc2294091097ac47c5569ed16d65d6b6f42a30e81b7c86e04370a34bc1a6c0d3706a581ae01afe0d8b03760379c1aac06f106bf048840a3009e62f7317abc1f16d6ea295d81ef1988284c6029901be0134c8eb7038b240201bd60a9643910392c0a4809ea20d02b9f578108cb60234819a513dc23da0a345eaf2c4583adc20105727458fd6e3866fa14840a440a4603e703e7db6f28b6b04f301668bad6de85461d036f90dc086e14697834d81a6e06a0035c035fc1b160de706ab035b80de20d7e091097ac41f0e851a2970b2f080df00e06022a2b0490e2c8e2e46f5837b81c961f4b426412b2428757951bd48ad96bd0c5e982eb5b7a1518740dbe4370234bc1a6c06b80378de9c866f366b4b3148536052f0135019ce864e5c7952e1437c038181c376ec608008bd742a601538080a040803e2222f80ca00b4646d7a1b611a5e0699035481a780d4c122176ff5a95bd092e81bad70fff2f40b791c3f0d75ad18742e8146df21b811a5e0d36035c01bc4a5c286f807035bb182f62337d0c940c97077b83cac0fb207e607a3a3498145c5d6b461d0ba051b7c86e04697834d81b160de706ab01bc424425e5a03e1376190a6d7962834284c6b52d0cde5d5b2339d1937404a117c92a61ffe5e5042580ffb87ff9793509603fbe1ffe5e4a42580faaab594c3aaf2336a54baf371fe713687c9461d022f80ca00b2b16aa8269d12de0a4a175ab62ac4fb43ffc11dc5e2c2f19a313c0ff05be01fef0fff2f1423b6c1e1e07cc03f0a3f1eedcc3ffc0ff40ffe2df00ffa82f62337d1ffe5dff2f05a18b018b40cfa067d81f580ff8895f05c5175f91a4c0b2b02bc154f0bbf007ca451516d88bc180feb45db02b28ad20997a0b190b6e80690fff2ef196d6d16d60b8a02e001f501f5407f446931774dbaf777b619be8fff067b03bdc1e5607d92edc8ffb866fa3ffcbbda8cfa067d81ff117140b2b2a9e15961a2c61c2a1ffe5a952ef196d6d17140faa2970b635c0df00e06bbc10eea078f03e9eeb8d6d6dbbb2857227e221d311bee0df6ad0519892b412f1601bd48deb038b532987ff81f211454095e2ee69736c7bf55ac8a5c286f807031770118742e8146df21b811a5e0d36035c01bc6dd8c3ffc89d2d4551f4f21bb11bb6d78680695db345c517610bb0e5b5b47dfdd8187a383cfc1e6e0f3a03ce01d900efc5b5b469302daca8b4dd8c44f5812c019bc859a04f31717d5d028dbe4370234bc1a6c0de7037881460a5c286f80673a38180e500eb7067f818c87ea40454480401e795c6551860f34851a2eb7175e413cd7166123d6efa14fe8a4f663f0edf03c503f3eebec3fdaeb8c1941d54c2b5edddd4b52b59d68dd17143cea0a905a95a57b05492e41100885eba2fbd214c0cb7032124630667c3ffc1e3e5bd51fdf05482d4a908785b5db5b85175d5eaeb35bde82580166813cd66060b8968de1ffe0fd643ee01fb00fd40f1707eddc40833303498b0785cfb6eac03f6ee23c17b119bedd35430081928192e067c02580166813cc5b5b42df03fb9715a44e94376237691bb68d2f034c834d81b7c0ddf037a036a80a305d3603e1306850e4c8e4e46f701be00ded6d7a1fff748a080285ec6e9222a78153e055003e701044104c0bf605fd95154096009e6028c08a505ce63e2ab4f685beba3f10b269eb972005934337913cc04b002cd172291f4cb8ad2274a1bb11bb48ddb469781a641a6c0dbe06ef81bd01b5405182970a1be01c0c50a203dd242c9ba0810a6a7ab5cff19bd0bd7466f232dc17de8ce7462f019090c754f7219bc8fff07fd83ea80fc458c64d1c82798b6fcdca8124f03ffc167405182e6fa377d1a5e06ec22748335d7d8e87f4432802c7c0f90da952970a1be2e6543ffcb96207f46e6d34d7ece8c10050bd88fff07bf242c99f840b1f03e436a54b99486f806f7838bc1d2e28fd67e259608200a2f5d1c0c08a76b41237a91bec8deb06fb81c580e62074c27e202699134e885a04b7934ed0c220ace05f7a2b9d193c063002a8998d82d41723d171c8dda43a121a640df006b9028c5c9d87ff82a3898748e1b6d4a81be00f908e9716f113f1098823dfa1ffe0e06070d942881efc90b2458f95a091bd48df646f5837dc0e984fc445390cde466ba33595658339e0ef570921a4c0a2e2a428488413cc50692e3f2146ae2cc3addb5261d7218cd4d92b8af4b86b8f8400f1f1d09076274a1bb11a5e0d5a028c14b850df00e06070d83958114e84546caea2238093404990248970a5152c848945d7014ba96f54b850df00e06072b5c53a97593f129b042798a0d25c514289028a80f34d2e16d4a81be01c0c0e56074783a7c1d7d5b4289d286ec46ed234bc0d320ddf037a0ae085ab820c05ced4c3403f603e7c0fd404b02831a2cbae1dd69edb8768b1f02cc96fa03f442dacb86e8fab261a0f9e84ef93e380fb80f9f03d603f5c0ee05c264477012c0145c09e621be2ae088044386c1d1e10870bd322cb0693579a8200a3ffc104e04140437821dc0878087a076301db01ddc877903be03be8b7f48b6b2e001704515af30d20ee28b8a03b223498145c04b00228a27980e028deb071f0277c0a305312260d01da95bc41da2163e5bfd05958771856b816647abe3b9ab0785b5b0ee35bef476f81e281f940fcf03ee368dd17145b821e755be8478f03c981e2cdb5b45c516e0877dc34987f5a5bdf448d81e501e2edb8203bf22e2adadc199adeec1712d4656f680fd45b82af355b822de016f4d0ff20ff6079fa2e2ad4656f2d16d60b8a2dc203cdc7d7e851204f35b8d82f62337db6f25b5b45ff017f00cf007a244af82cac0a316dd6123c077a077d01d9117156d4a0b896d6e1ffe07fc07fd83bb80f2207b207d501f881fdf6eba0b2c5682481ba29c8693160f0b18cbfad2b7e03ffc0f40db8047ff82dac7d7e8512029c028a80f9089e62970b6a540df052bd070303ffcb72c50a21efd0cde6836a37391b9e8d2f034c8377c0de850a019cf5b822dc315e6917143ebf47a39517abccc17107abe8b2e171407a24517525f8299598eac6322b5c1ffe07fc07fd83fbcb6a43f5a1ffe0faa47d783edad5141e89aa7809e6033316d889838c046037c01c281cee074003ab01209acb00b372dae01f297ce20a2aa13f0c3a0200ab554ad2f43be1c0c0e1b4c69047419970cdf47ff96d490cf80efa079703fed0b3404b0a52b0fff02cb16d2d1476076c03c316cfc3ea43ffcb68a877c03cb01f68b67e3fea1ffe5b3d43bc83c9c1f5c0ff75f0c94bb6d52c349813cc09df0200b6ca510ee043c040f01460b660db15437c03818229411490e028e0646f581be00e945ab2b5e10fff2d4f96c900f220faab1b104016d54a116008b2045a048d01e000f12081f048b16c481e34851802580f9bc1c5e0e66074bd65e82bc012c0b60a8a8f080421d691d6e8deb037c01bf80e0204546a350446ad7c2144814540a2e03c221df9a64c9d1f4384a37b81bfc07241a248446ad6196b20b5665add45bb96bbd0df00e9727e25ac1866fa37fc1c0c0e37038f01d1021debd8d422a360ec71220cff034401119135609be55d7812f03c24337d0efcd3264e4aa8ea10e12870a45db02e5c1bdc06f803c7300240e480e871ec6b13a571220d0e0280101403c2428dc0a34077e43c222dde01a430e80a316b02b57817b20bd8dab32d5ba1be00e5c0e66147ea2bad0c202aee1bfe0e06022a21358223563780bd88e2f073303a5c9f880aea4575a26990ab33f16b54459e0295f22a3ecad437bed4c44199a8d765421e160f4f07cdda8c87ff81d881dae07766c3d167807c3342161ccc0e97b50356b1134d0e1b438721be00df40e97147eb3f11cd7c3ffc0b343feab4f687ea4595966e50e8c8e8f46f581be01bd4074a073313f10b2a48aeb42a3140c9156ce8ea19beda5642908291c122e5a741f3f0621a9d75a6c03dd213c0b48c0f3744af828dc165766bab45c0f3744af828dcb4ca07d14597d64582bc010050b3409e61ecb21be01bfe0e06038f01151114ed8cf0483220f8b3fc111a165c5a456d23012c013cc5888461d01460b1c0900843ad23add1bd606f8038b037be9a1568bacedd6905151c095f2cef8f3bad1d03ced146e58e044f3154f040b6ff62b4708a8fb2913e18b2b5040142f623ffc153c0a9f03e701f800fc484b09ff559dd2cf396894b386859a2cd6215e00a300d26b4490faeb3875a1c2d10a2caecefc2cac7c3052ee461d1655280a4100519be8521029102918148e09170677012c00b3409e61ecb21be0145c0dff070301c781d3e04546cff01119084059f02d00a3e1d18740b775bc50aeb6c6e240dc398c17b15dce8dea46fb237ac1bee0716039881d30af2e4fc40603a26990c382baa0802bc3225e101119b1b8883f041f13f11ada227fa19be85c802e4812c00b34599c6ce30bcf8547015207b2f66da0fb407fab38759d243e701f80a01858824843a1c311bd60731a0a959b5b39d0def074b93f126204337db38685c802e4966e8b388509e6cce21d1966913f121656fad2a1148a8e02a40421d1c3686f802cd3d96a099222e9191413c03df4337d0b9005c9aa6d054a7f870cdf42910291c0f7484f002580166a41fd59b6c1dd4a66cc5558983e8c337d0b9005c903f001fe41fec07ea5740a36f90dc08d2f069b01bb00de2599a02cd0279acca4337916d605be07f3a32e8246219a6aa6c87464747a37ac0df00deab2a505ec466fa18b018b7205219bcae8146df21b811a5e0d3606c581bc42062339e0bd885182970a1be01c0c0e1b072b03a3c1d3e0eb7075f0229d08a890082b6816575110c049a0220017a55aaa4c1c458b837a91bec8deb06fb81c500e62074c27e20269db1c22b9e134c84be04bf2eb7824822998ad602a5a7bea5014437c039981d2e4fc4a0173df5037c58848200b652c2f6410050bd89066437c037bc1c5e0e66074bcfda84f34ff58200a17b11ffe041604b5025ac1d9c078103d481ec00f648f6a07b78104017ee590e461d160f00f58d91442e081668096009e60268a1c591c5c8e2f438ca37ac1bdc06f806fb81c300eb40e5b070303a3c0e6810080453a1151b22e0ae7455da2bf8110e10eb0bd30b17044d841242f4d4114b1c4854605470cf1521c01346b20c583c03d636425096154be0f308a3702cd58e285b5963901a4c583c03d622e280960545504f358f582002236ca07c845e045f0206d13ce04269fa30518117921c591c5c8e2f46f5837b80df0070c039203818114ed8e5444d812410a548d0e5ce61e9a9654d83ca8b704b021d5061009850f1704f358c4837c1011c877c1151114eac12602950c08cc4d6998384238591bd606fa06f501d280e304fc4a0e50708470b237ac0df40dea03a50399c9f8943022443628e1ffe583c1fad0666b14358bf27cc21eb10b3504fab17a0f4a757158ac6c5d161e43cc42cb8a07686f8071783a5c1d5e040142f634c8d12d4096b0268230e816ed418e09c560ea0d748d360d830400440b160f03b8410010818583c1e2d05b9204808faac4f23d58b07961aeb13887aab0d558852c439623d0f980fc607e583edd1a4c06202c48216f013bf5152a0941e72b1128c3a0597140ed0df00defa687508da0c75097a0c70a972c1e07dc856bd880873303a5e805c1005b0fa17b2080285ec695fa2a78153e3aae42010578ac8f0bd76c31a17d017d407b403f201ff8b0da3baa6c1e030e8b0cc3f5eb0c858381faf5045a0a70400440d160f0a57e3d5e988286f8a5810b2b7b1704006c2da2068096207aa03db0f6f4b0783d5eb0825852454b83d589df23dbd07dd23edd0b24f73ab0a08b2e8073584b2c260f6f4b0793edeb0794b220af058444200a17b1153c0a9f2c1e4ffaa828a30e8165d4d1a0bd88601030103bdc0fcd4b4215af5ef6089d5efab070d660a5550fff295521be01c0c0e1b0713038dc0e400e56075b81d847c1257d207fb83fe80eec07902c0081e811ffe267042a01602516d64f8e517b236f90dc086e24697834d81a740d4b06e7035580de2069c091088a8823f0580c429501f210a28f036ad5609aa04efd7d99bb49601918755a9619bed04403372336d1a1e8b0e4ce0840142920150098d609aa04ef95fc06e0009064241224bc0920889a023801141107cddbe19bc8fff05b593e3945ec8dbe4370234bc1a6c06a0035c037381bce0d6e037881350454457d9429501f2119ce865127f7ae3c87ff89b7975368b1f06378321d18ccffc24ce085401ec522e2c16d64f8e461d01318134c871646f5837a80e443b9e2b889065913d40897044d22de85379b9a859708a7820022f5d1ffe0666069301880a50684b102590259812ce04b4076501d981dfc078007a703d3c0f540f5f03d8a3d981ece0f6b03db0203c17cc04b02bcd83cbd145c05bc04f3141a5ec0c943aa29d5e4ebc9428a8aece1e6a12f6388d137d5092a12309e6a8a905ba98690f3b43f603c5c0f5807dc07ed83e7c0ee20f9e04af8277c13cd5e020af00d2f069b0377c1b5453d7164d57762834828dcaef0577a45b5bbaaa831b51569cb428a8aece3e2e163e577145b594248146eeeaaa0c68b8605bf828dc74dc1008255d81fa18e5c8590a75b0cdf6ba8a17200b920f5f07df81fe00ff4575603f521880a5be0f3f44af930d116d632d7a7a152e1437c03a3c0b3404b00bd356db069315c5009600bd7466f35ced17ce05f405f5018a00c520c5603c902f6c0be00fd76970018800f42ced945b5bb23820022f5dae4e84b204b30259c09680efe07b58203c17cc0f57431015ca911dc0a2e02de44088797aec8d16d6f5ba17ae8cde6b8b21880ae388beb032303238191e0f2a1bbdcf77ab89b5c5c0f38bbaa45b5d45482de3db687ed03edeb89d4ca83b855bb4165d5c321c360e370390039583ce10172adf607bc426b15c0118742e8146df21b811a5e0d36035c01bc6b71c9190adfa88eea7e50f3b45173ec782f6213180a642e9d429509b790df00e2f072713105a722899f4617027de0d0c188098688b6ba5530729472b237ac0df00dea03a5038be839417b15aaa229c44d3a26991bd6097e0264c146856b94b850df00e06070d839581d1e0e9f075f0421eb684cd20723d5ac0152cd461453301241174e059a2971217a50b8208a7422a35928162e0886022015a0908980dea46fb277851bd60df7032b039680e62074c055d93f10573d57f83f8d517070dc739038b4662408a8d682424c9ce382cc2df7852b8aa2509208c7b02f0032fc34853e3916d6051c07ff95a6912bc569c6953adeb1f04c3ffc0b6c1fd216ec1e82acfa0518ad2307314733237ac0df0070c07035682ab31d6878200a229d08a8d682422601c31105c8deb041f405b84f30f6590df00e06070d81005114e8454444d81130fd1c37a91bec8deb06fb81c580e62074c028c017b19f880aea4575a2b2c180e861004f309a79ecb8e068200a229d08a8889b022607e99105c8deb02101bea8547015207b2c86f8070dcc3a82f633f1015d68aea44d322abe7e2c1209120c88c70231143745dc94296244285b90354a34bc0dd80cd7466b232dd591c150814cc1266708156442b01a3e6eb21c3d3eb01d5898ac06891f048b83cdd12be06660693154d118740a371f5582419090489e60200a17b1a56254b44575a2ba91bd60aae042f01c585e4e89a644d3a187269dc337d11dc5603448f81484148c09170677158150d220a8f02a4815280d2c5534461d0fb650df00e0619e20229d708084422a61a37ac0e28071603988269d15d68aae0557952e4261412c013cd52caac0285487d7955ff1f1dbeae82a4bebc82f62337d1ffe0c4f062b818b018b40c5b067d033ec0ef00f2607b381f581f8e0ffe02fc817f019d6067803fe2277c0960554203d135604ab2c55ca2aa21577d0c4d560e08028d26051702798ab8ac77f082ca2f590bd486f805d3012981bde072e073301241aa8c070c4417237ac0e03442e0d220a8702a481a58145c040163bf82ce8a9d60b77281495214476612212a453568d0df00def0727039dc0e800756059b956b4105c85580221016092b52e10208008424040da106411ec84692ad2a2b3de0ec332c099014461c0c0e1b19e20e101114e88870221012410938094b0847b54d9149c86ce1874558442a48ba051b7c86e05f6ca34bc1a6c06f8035c01bc41c0c38404453a221c0884229e84fd09e67dfb3e2a2aa1d2ab828901518151e054102a215510aac28c3a0200a41658efe06f805eb237bc1c560e2f039703998174c55460575a2ba9105cd10b457f0217c0e048dee071d813800a3404c209a30401482cb1dfc0df00bd642f5237bc0e5c0e6605d315518105cd10b4380a37ac0e180e3e213f0124113b405dc03e023fad16de0d2627e1014683e54bbd40884e102173f4a8aa5ac399a146e553c04f30fba40904d0d5120d0dea597181209120cd0a742a4d0dd85e7a15285e7554b91476078603d403e6aa36c2dde831d549d0f1407ce2964340450a9420fe7f8754fe4289028b81454551f4200a20a812354c82080285ec6a88225ac12dc07a9259521e9912be3e6a5a5801be01c9c50481fff8490a990210051e6e8f875f558257c7d5a890644730231c105c8dea46fb237ac1bee073103a613f11f2cd53e90f2c0f6e03ed546d866fb52910a420522052303b5c1e160f0e03d483eb8122e0cee02580277c13cd53a216ee502911d9d47a9f55952c9151e3d96437c038181d1e38404453a1108a9868deb038201c581c8e07312a69a2e7c155c0bcf458b8ae6aa6683cdd120c8482423432f0930d423b816ee502911d9952142442548a6a5783e1d976752e608028dea03a5152d1105ccfc4039a221681bee0719134d0704072383a98119e06580a010dea03a53dfe828c0f06921e4f65a08008650045f0335d11ec8a4a06ed2212c0d32081b436052b2aa4f21e040960506345bb900e43cc412c013cc3e6e437c039981d2e4fc402f622bad15d48aaf0603a18700a3009a64717a1be01c0c10ef457f045482002241d827008fa49ba847c8354a35591a5e0d3606e701bb00dc00cd6466ba32785659383e0800b9bc27df104e01036d0234254812a02442c0f20354a4fb41a5e4776a5dc85487d6322e69f8905ec473303a5c51facfc404bd86fd857541a501a56f8fe19beb44ea5c30a8f080423add0df14b8617141eb2a8ae8b8a05bf87e9879da16f879f42c7dffa42b5ea29428dd434c3ffca89a8f6707e3930d03fe42f5d1ffe5433454b82fb81db60f5607df81f85a8828b1f2a20543da9fad3f782c903ee9953b2aee0f388a2e1edb22c7c0b240fba649f91dfca0d2437c50d50cde47ff9507819ce8ddf4697837389f1c84b103d503d7c0f62d425106b8f5a82cc924fc2010541f0797a28b9ec0c1465632c18c8149e54196a0ba3d7e7c743ffc0f633e3a08008bd767c7212c409640967025a03b280f540be6148f213610b2206b8435ca1ae91a5e0699069b01b981bbe0dcf03608a2354bfc04e207a5a28bc703c0f2f4517141a5589410015d5a2f5e19bc8d97504f0d9a878b01dc01f6e53a35dd522dac170c0b7f03f4b4f507d3cc4e94376237691bb68d2f034c834d81bbe06f406d514f5c19bc8fff0673a18c87ea42c9a19bc863a1cfa8ce7829c14ee9163e05844a9f05ec46f781c281c5e0e4e074b874e5a784d072447301320185c119c4c5608ff82f6237bc1c5e0e970e9cb41c9180e84c820690cde6846237391b9e8d2f034c836781b4c0ddf037a050aca7594eb6083425de165c953e19bc863a0673afd48193605761b03a2ebc08922c3e0f78d39c1dd522dac16fe381469c6be9e858f8eea916d60b8605bf94e5495771cce14540f8b4ffab34b682e417b11c5e4c41481a3a9e82f6228a8a6fe8f8b437c013183a728dfb071793105133e88e603060dd895f4c28a81f168532026352dd861d01880187c535a45c50f86c1fb40fd707cf0277c5d028dbe4370234bc1a6c0dce06f381bc4a6c48b1f032014d9095761fa219bcbf5219cf535d03de331050df00e06a1450b2e255d94cc43f454d19163e535543e601f629a0cdda808008bd769a0a15301536054e076d83c3c1f8c0405020403edd7c1e09dfa645503b683281be01c5e0e97a0e5532d299714b881fae07bc44ef8ba051b7c8d2f06e70379ca66207e842cc91e795e02e52618cc0c875fa9191fa9710f9ea620a1be0165d40ee0c414a72134c89a74264cd3b8200a1160120c1dfa13ccdbde7bdcbde91f75531d03b201dfa9714257c0802d305443b810f0a6241daa1bd60dee038b03a589f88269a0bd889e60228a1c051c0c8deb037c01d281c5e28fd67e2025f88328269a0802cf93422c01168103e091603c222419475087084384a38591bd60dee037d01d281bfc0724073393f1068920aeb68d19d1fa8415063837c0ff0e80a41d291d2e874c46f581be01bee0701070d837d931a412c27ce437be838c188294b42dda61a4235c4a34337d1c6e0720072b03adc1354508b152d06f8070dd2d283f622cbc3f8c3a3c7f86422ea534529542cd03f99163e0fdb4310016e9eafc10050bd88a9e054f81f801f940fbb682907dc8595d03b85958f86281e4255812b4124219bc8a4a053fa297819ceab6503190193828ca13e608c14056080287345f34a37dc08420719134f0b277f6504f081d3062002dd5063a952adde083dcdeb06ef03a96759105ec466fa315c18b407ec4597c140877783bd9dc94166694ac337914de405a19cf05bc9de105ec466fa322c0c92064a064b0325c1dee0f2b03db01f640fcc07fe02fd033a8a5040fdb4310016ea7c7543901e8ed1a468f6149a10e628e6646f581be00e0c070c073f038181d1e527028bca12410a928f1e0802848a2903a10b09592845142a4812685eb548c4a4a8848a292f0279820b286f8070781d02903c2dde819c1005081c09e6082cabbac0df00def039701cf8a1d1449aa49a894704a5017a90e9086fa07039f218200a12410e188e1a470da37ac1bdc06f8037f01c041d0c07460707037bc0bd48bd6691aa103810bc042c2564a2b9908a284f2a3470401423b220b90b61439e0d220a87054582a3c0a920a2e2906a37ac0e020e5a073d01d18114e845465648251ca4360490470d237b81c1c0e7fa40f0401424d01100110e092e05e7a20b9a1d006f6455d837b815cc8e0e02d8047686f501c181c960e7e2902148187ce211da0802842e143d094704a50229d0e048e0646f701be00e480e2f047501005105cd1ed5bf303fb90b7241a1050f21f09133c09de16f1027fc7cbd455c200c1005187451d0454582a3c0a9251df42450251ca2f208a768b09463a075d47710e62d0c31ccd040168b094638105c8dea686e88e341bd60714038b0391ca320269e0802d1ba4245146ec15d4885e28e2237ac0e02074605eb2126a8de41c183f4c047642d8017a90e9086fa07038279822a542b4733546e113cd45e608028aeb457522178a3568deb03a3017a9129405b00248211d93162386a08028dea0386020b90920aef50210115284f351a2857f0446a8cca1bd91bde8dee037c01c9820b28a8705478a1f8200b4555150e0a8f28b1145e4a31e082e577e1f2f828004c28a92d1898200a30e815d6842004232eb1977e01005114e84544210020f815ccd17f42d32ac9073d452ad5ab80b1706f582f3d1d0c175a080287314399239991bd60dee037c01c301cf60e87070303a3c092088a7422a309f9129604200221020f8179e85a60bad06f89839515a4a4d0401461d02ba910b6085f0453a5eb84d341c051bd60e4b143f0aeb442309a782002241d20b2a0ee037c038bc1c940e4e0397039980e7c05180693028b8a1e20b77288ca12445dd650e82893220bc088004544703a1be80e9005ea45eb22eb8126c0a964280014b81f2ecfc003280206d19ae86ec6032234bc1096084a0354835682442bcfe0802882e688f8229d08a8885b0443b60e8703a1be80e900bd645d302aecccbc1005a1f4510204173442d0e028e0746f581be80e1807480248217a9094c287e080288a7422a309f910b60deb057321d187e942aee5dea0401422a21108107c083f0280900d07cbc100580a808a7422a343d10ab543a60802882e442d05108200a30e815d68aea44d32269d10be0846105d083e0b4d05d15e571bef0573215602eb428dca178854928633433c120cd0d546f5237bd1bd606f803808386c114ed05d08a9261a4380a38191bd606f80386355d838421c291bd606f807030229d08a8cac904a39fa6824121c210e148deb037c037aa60e4100515d68aea42103ec8a85d027997b0d429ca15c090668558241913cc261a57758381d092086fa04a52b44838521be013cc41660e188deb03808279930d437a921a4fa6608028dea03863a08822706624453c18c683542ce9ffdc337d1ffe05c802e483fbd0fd4859a179f50936849016e816ee3cee13cd4236a0cce02ea11a854605970cba1c05ccb61c05c8c69d6854025352cec70a08c0b2b27c9a1518678a86f806f7d0688595941fd146f3e4ea0ee86f8070d83a3c1d6e100802f52f845cdb437bc1ccc0e9727e20fd41cdb4eab04d3c38bc1d2e28fd67e23aac86452317c0c62df960b9846860a92eb761ccc2e949fdb0a8f751f0def5e71504fa80422a3c0a921008434a034ae82dc24b9777416403f4410050bd8d055454f02a7c9f1d3fea7c7ee9ba165740465e3740ee165ef9227806eeaa18cc13661bd4a3b24cd8237ac1294dea2146e09e6775504710533050e8597beae859587ac875721d611bd606fa03a501c6261b428b8a05223da7b2e0e560747843bd0bd48cdf5ec6244811a3ea0fe1a4d375a08028def0717839981d2e3b12041733f10828e134a1a9686a855a5034bc1a740dde74d1090745eba23e908f888ba0235012250d528d2f037605e2819ac8bef4309121e825c89f6870d83a3dd66418c9afec10050bd88a9e054f82b983ee413c07bbc2bad9f9e2baa18f6275e9f1c500043d622798678a86f8071781461179410050bd8cf9727fba2a78153e3aae03ee22799080414627e0c22f9b1bccf155d2806f806f7839989fbb3fb60c6205266c110401466faf7855f5a8bbb05dd033f9174e04904386237ac0dfc0701022a2229d5dcefd560802c79e67d1c10a8575a2ba99faa884603083df68200b3f2c09a2885f105d2461465d39b78200b3f0c2f64100108348d020bd8cfc40575a2ba909a28ab6030e0c079b1285ec8565b9d284ef2de2a7cf4fb4834d2434e602436f90dc08d2f069b0352c1ace0d56828b07bc43f4213c677cd3e701f3c0fd7069302798165c2e94066f2337d65b02fad43f4a2ee889d28cfe4376233fc971c2e9815fc044208bb8fb2457353e609f36859a9f270a2e04f30eea879dc2cba0a643f381fb4859a028c4f9184f30f65c8334f6290df009e67b2d0bd7466f23ffc15ae4ef0464581918191c0c8f0338819c81dec077c079501e581edc07da07e701fe81ffc0ffa4258027989e468512053b829e89e9acf62279ab3db8145c3d1a16fe07f64667a1bb11bb486ee469781a641a6e0d2e036c0366e78341005151610086798a17980eb48eb7475d237ac0df00df70517028a80e02070806f7838781e8c8f965e2c0f16441753cd9145c0f4645bf82e2c170c07f64667a28a80dd886ee47cb234bc1a6e0d2e06cd93c1c0fe48599269687fd50f8285915db14f31051703d1971204e697357100843ad23add1d748deb037c037dc145c0a2a0384037bc1c3c0f465eff8f9684ef8eb749dea0d26066ba1bb11bb486ee469781a641a6e0d2e036c0366c9e1e4efd6788a501678853bdc146e3d1a87020f4645bf81fd99e0c4f0703f92166655dc1649deb41001165c465203f9216480aa40b46456f2106518353bed280b3bea9dee3baa1e8d05991f033f90996c10e3c3fb414709cd20f4645971108dd5cc2f5d19bc8fff2731a313c0c500629062b033981dde077903c903c9c0f680fae03f201fe00ffc0bdb02f803fdd096009df273f88cc01efecebd676293b4887fe1e869d8c900843ad23add1d74a65f46f581be01bee05e6038403879f00428de756c144814f41c8b46e7234bc1a5c11f8275707a1a752a144814f405380e45a373d0d3206b1035c93ab80f428a2b028a0136181b025de9d584e7c9cdd1008475ba1be0145407c9532fa1798817d3a4887fe07a1451b939b92010875a475ba3ae91bd606f806fb81c201bde0e1e132fab1e80bcc3dff0f930400434b139f40f42ce830643237390dd08d2f069b034b80d520d4e06cd04885d6b42c7c0b24440723aa87f082710349a73dc28e813cd39a639168dce46e7a34bc0d3206b904f31399826c407a1451b939a875ba30f0458f8164895761fc20d2c08ee05c593131e27429b80a7040d8465f0fff261a01ff01ff60776077701e400f2207b203ea03ea80fc40fef04ef8279808028fff0333034980a304e30454302578987487a04386238691c36870e4517037ac1bdc06f8037d08ecc0e020e3f06f781c7023f041f40ded03f7d1efc8b2a022701149088404440417226a94894337d1ffe4da84292015009c1c07a0451708ecc23f041f40ded03f7d1efc8b2a249f9033d0e028deb038d138540f908a560294833f913540c7b7f6940642602a335d2442c1f603270b7d090f43ffc11dc4dd803e4337681fbe8b2a21439033d0e0287024703237ac1bdc06f806f501c300e2407220725839d81d540e4f039b039ec1d3c070a0717827a80802b55d66ef8124114ae0936052d024bc11fe88e6023a020b90b3805c6455b930f9169cb88d22f5089b0238825390bc00bbf48f905921fd6b81f84f5814aa6eacfeb5f5fd36e50b08040047ff813309b6c0fdf42c90ef087f5a0c661f5fa322998da8a6e06e72373d106c0aa6069781a640d6c0d7606df0f2a00d6206b904bbaea287ff907d01fbe8b2a21439033d39c6070147032fba41bd606f806fd0392c6bf89d3942644da4a679a2a1c99ea88ee9b3b044c0473023fd0a228430446502d782e343ffc09984d1e42c2134711ffe05921de10feb4703e07c8667021be01c0c0e37038f01c809b004d8444d5a26a9098c044e025e130e1cb1c3ffc9a9a0f7e42274c1a8200a17b10e2c8e2e438c237ac1bdc06fa06f5037e80e9406fc0392038589ad2897e025f0e6d0180e882e42b502398089810c20800cd5326afa109011cc044c1e14210c1106c055e15bd04004200a20b9105e08c71e14223fd109c0471056f27e980aa2211e080284c804172231c13fc850a11ff0bd7669ba2618099004c9269d8269d57d286041afc8319846340c8a6636a2fbd214c0dce456d38968200a17b112fc04be7ca50bd742f622699133e860c15f4a184418cc231a1dddcc6d96fba43800bd8adf7426301be0134c899f46fd83a5c3a72860c04730225c7812301e1ffe41f407efa2ca8819e87014381238191bd60dee037c037a80e440e4b03a501bf00e6c0e870717817b199c009ea25db217b1711a4d0343063aac8200a17b119be89a744cfa305c0990082e55dc0211d160e8461023201a145d5c3ffc99e41e8299e28a2e84970fff03d02337d1ffe4cc407efa16487f5a381f03e43336114ce4ce0437c03adc19fc8cff53b10dfb074b817b1203a9d3944bf02398089910920bd88c7e054b21ca51cac8e5746f581be00df40dea072581d281d36101d4e9cae6bd12fc39b40473045ec62742ca8927e40cf4380a1c091c0c8e0746f5837b80df006fa06f5037e80e18071a039c03a2c0e9407100715038ec0e6c0ea703af01c281c5e0e57054b331bd9938cc7f54498bba916f604904443930ec17544c965eb7afaf84d5932349930888720754c8e481d217b198760baa0603a24dd23388462023084c28f5f0cdf8200a17b119be844417622f08c93f604e055f4a20b918d40c2f02260dcf867f410050bd8844e14498bba914d404904443930ec175405e10603a24dd11f6046108e3882e82412e24209fcf28178be322a08028a5702949316d0df00def038281c281c5e0e971bae2ee916ab40b870207011a2538c10051c360e261544a12410bc0089b04a72ea197510047004dd820b91bd4bba81bed04015bb48e9d06e00389002412124108e00947041721109e05c37bc1c5e0e97986d0a5b5719024d8583c2eaa0c34256c12ae124213ac84dc133f09a65e1a89a7825802cb897fa4bff236d107001f760fe603c603d6c0fa207f107ef01f401dcc051804f3130650d2c2d5520e6130710df00e97816d0e06070dab798299229d869313059145500d20f8c89df1d6e8d0150b224c0c451701e795d5e2b77980f23b3260301e798e5c2eaf2601a05c88fc40cc88fc407da4fc0cde84638118880de0ee68db1076220e00f1a8200a17b10af04aba4289029dc14f44ac725ec220a810560458022c811680f280f2e04f3028b81454077e43c2329c50e108709470b237ac1bdc06fa072581d280e48071825ed88e8c603c17b112fc1d28134f0cdf65d6a247c0a420522052303b680f5207ce07d783ed897640a2e051503cdd1f0e89e625e10161056ee48574882902f82f6237a90dec8df646f5837b81bee0716072381c980e984bb30603a13247866269a912817b20d2c09e61e0d21ca591de395e0bd88cdf65c1a2ffc0c000c5703160316819f4077a079301f580bf205fc25c421a5813cc477f0200b033d818847554380a1c090b840deb06f7037a81cbc0738072d81cd8834c840e1f4d02ae83156160a145c0a2a03d12279890492ce60bd88cdf659b218040c04064903250325c19ee0efa079581f640bf40bfa0675033bc967e869625a083d1d0a280f9744f30100518fc4b4345bf01708819e87014381238191bd60dee037c037a80e180e4b072f01ce00ea00724072d83a788342063e1a86818d89696840e025f02b5813fe854011632226c86341005105c8aba02640287914cc0490444395bb978c2bbbc82cc2e2c8f4abc62145c0a2a07a3a2798927e4931191da164456ef1d56960c8549034b12cbd1dbe07e005154ad58200b2ca4953a8877021e414a8517079882002337919be85c802e483bac1e3c07b007d3828b80a2c0a2a079faf1bc3a4e8b7f07f3a7fd581268abe02c89023c77aa0ade42aa02aa86bf23c284667a212c0b3c0c9b05ada339d25a236de96048eeb03d801f8226cc100595a688ee25702105010ee043c043d82078082409e6045321c050e048e0746f5837b80df40e5e039c01d681cb6073603a40a1a919be8b7f05c311ad90ba405e2067f327f415acf0da080285ec4333028a895aa4ad644b582fdc0bfc09e68b454ad4741522bb1f15058456ef0a2e03cc03ce80ec80b3a04f30b570819ec7556143c6198200a10b0453c21bc0ec40ecb076b81db81dd40778077b828b81d8eca9d04f31194a3aac241d9536886f024401d881d960ed703b703ba80ef00ef704ef92a7c95460ec7655312a748eaa8a8a02a347a2869302798953b1bba11dc4aa0654ec423a54ec75da54e91eaa3aec1524906a40220802ca4f24fca20a8105608aa022c011641234091b03c301e501e5c4a80434882a3c2010875a46f581c2013be23b32541247e011fe1dfa81604a710efd4a570693129d494f44a782058877ea53b81df994a129c623f089df47674a7344efc7aa84f30277e538428dc47fc8ecc88d0077e45bf81e3989d286ec46ed21bb91a5e0699069b8371c1b360a37047fa1c291c2c86f8037d038180e3008a742271265c7834277c94a68b8b2234077e84f301470781cf9ba7cde1c2a08028827020a021dc0878087b0247024781d8c076c03bd03be8103c041220a502798114c87014381238191c0e8deb06f701be00df40e5e039c01d280eb40e5b039b038bc1d5e074804ef928480ed0ca1b25130349837b5285e19be851c1bae2ef1016fc46b642e90178819fc8b1a64fe8ad6833303498476611f803b22a1a9146e0b7f24a20774866fa349847664a0948fc01d9150d4ae0405c34129866fa349850d4ae04067f217480bd2c6b645db02e180ee8c08e0ec90bba063b858e831a025ec4dfc277e4fa434b91a5e06ec0b040cd7866fb25fd0b9005c905cb019f81e3c07b007d381f800ff20ff6033b113650d220a87054582a3c0a92069611d9923c4179ec9af48fc03cfd16fe0fe75c56913a50dd88d2f24dd21c050e048e0646f5837b80df00dea071f039780e70074a071d838bc9376844e1e1b2163918de0c7a032122b590c5c098e1eb44196a4d807bea42ba229d1bd48df64227037ac1bee07be438b01d30910311ce81600f3f45bf83f9d89d286ec46ed21bb91a5e0699069b8371c1b36498d4226011380f7cc996437c0381890ae8dea46f581c588e7511ce0800840146f7838bc105cc4734417815503a2c206e114ebc364381238190abc0dee037c02b7d0e6c0e9e0717815440b00b88d91a34973451d81ea01f3407d603ec827988efe483508040a1a988d111c219bec7cd434882a1c15160a8f02a481a580d280d2b247e324e1148c0a47078581ea40f9c0faf07db0245c476611f8079bb20fc0f74c86f46f521bd90df28df646f5837b80df40df7038081c100e1007160723839fc0e78074c022a2110892828b7f07d33220489d2917f88e70906459d489a83ad23ae937cc8deb06fb81c041c3d040a906a48eb247f08ecc23f049016417017b119bead552067a1c050e048e0646f5837b80df00dea039c01d400e6c0e9e038503a6c92368c570316031680bf92092080285ec463f040210bf40bfa06270ea79134ec90f048331cf02414100518fc0bcb02f212418105c844c04c70217df164100518fc044204bd0211a2aec337d1e8e07a219fd0f2607959008866fb23391dfe0f0b03c403c981e560cfe43ad237ac0e03033e0e8c874846f581be81bd40e0790af040142f62337d153c0a9f02a801f381f940fcf05fb033f90eb48eb6475d237ac1bdc0df7073581d380e720e1e2468a2e98178c0490444d8b1a863f016058232160219bec83a45230291c0f5207ce07d783ed8122e23b323bcb20fc0f74c86f46f521bd90df28df646f5837b80df40df7038081c100e1007160723839fc0e78074c022a210f80884487b048332269173e08ca1e37a3e1d176c0fa65cb121bb11bb48d2f034c8377c88e686b9173b212e880fc17b1166e0468644092248180e897e148689a785eba17b10c220bef46df21b811a5e0d36035c01bb00de244e9066b28a711f4c8cb60617a2da82f6218100aa80c9e031812164603c2dfc1f4cc4e94376237690ddc8d2f034c834dc88e68dc706cdc73a82f63215d0e028e06642b237ac0df00b7f03a5038bc1f4cc4e94376234bc1bbe447343020b9d9332005540603a31788970896f331b44cd08030e06437c01c281c5e0e9b02412241920bc8401463f0231c08420f8744d3b12e00ca00c4e466ba181008e806ec47d3234be239c1138114e870146f5838f914ec337d905e8fca07e7833f90eb48eba46f5837dc0e020e1e315f482d47b53e3f82f62337d90268c5703160316818b605fc240b3033d0e028e0646f581be01bd4070c072f01ce00e14355d42f202dfc8255069a0f449bda1fda07c082f6231f847663a6e0804217e817f42d552067a1c050e048e0646f5837b80df00dea0386039780e700750072d81cd81d3c070a074d8ea79189c098604d3a25bc8fe640b01e8f0401463f0f0808fcc898e04172aee00842097a0423024190c6c0bcb160f0400463f018f86aba8bcb02f202dfc1fdcc4e94376237690ddc8d2f034c834dc1b7c0dca06e38366c8cfa855e02b102c791036c0cd8cf7479663d511f051e1607a903e7027981a4c23b308fc03cdd146f1dd2080285ec63d4817b18f7686008ebb040142f631d7512d4096b07b782fdc0bfc3e6a437c038bc1d360c7e04f308bc909a2851c189d44688c190a9f02a803f281f9f1e721d5e86f80747be1d9fff845c9110e3a83092104544df4c10aa09e8fffc7c460490444d82eec58d410050bd88666069311de08ef4478523c122a7c0aa0078807e503f3c104c0f3a5072a13c6095d11a00f4409e68d7f475d477f902c03cc41d190e908deb037d0381e14143c2c81603cde11dc476d43d481f3a3b84f0690e528e565e350e578200a2798146f142e080285ec466fb1d7117fe0600062b818b018b405f902fe11d75170c0b7f04f3028de2ecc279a3aac27988ddc474f47e7904f422ee2883201b3de16067abeb5174c070145dd9122a39d810050bd88c7e082ca1be01bde070a071783a6c65ac85fa05fd03138146e3ead44d32269d120c842e755b0f6f80730400464f015500c600609456fa25d918351c8c8e5c8eea03f531c807ef51ca01e768f9f03f608b2c16ff1c7e8c1846da208d904680fe31bc60ec40f17478d3183208d51bc41fb607ac03ee01fa50fd08d261c56913a50dd88dda469781a641b7c0dc704f30b55474dc0a3723822181018be0aab0c3fa25bc89702be9134f4700422701ef1214ca82a114ec14d0380a1c0915de0deb06f701c300e70075e23080163918de06424318969ba306027981a4c46bf236091b6883e844b647dd83f9817160b7f03f7313a50dd88d2f06ef828dc5ab82d551d3711291897f11ce772485920ee50401466fa31f85da69ce3033a020b9089808a74380a37ac1bf4070c073501ce00ea00490457782eec08e0058e48e390ced20d43b2c83e83d6e080285ec635a225ac17ee05fe03cc22e2c146f168a0bd8c1420b030bd742f62337d18fc05842339218041dee0f2b02fd02fe819d40f4745c582e1816fe0a3707f72c731819ead55223a21c050e048e064376237690ddc8deb06f701be01a5e0699069b837a81cbc0738039b03a781d363a9e46df037281bbe0dc706cd83138130c09a744b7919f50ac2056c05f7abd24c3fc2b7d0aa915be17ae882f055502ae815be8b0742b0818b830fe2fbe080285ec630f22e2c16fe4652454f02a7c0aa00bf605fd83ef9146e44e96291a1bb11bb4889b069781a641bbe06b9232c8115184ac86d618fc0887024821c311bd60e9a0627229c82f63033d5ab83a6e0380a1c091c0e8deb06f701be81bd4070c038d039780e70074a075f81bf00e200e3b072781cd80ebc0e5721e2918c00bd2c4e505dd8301d09208887230a223f9605417b119be85e202e902e9887c20cfe4248226ac14d614ab48e88906908fc08fb0603a11088c242a5a1e74421721439033d5ab8070146f581c3081b84410171f0ba620a7893788cf07ae452dc337d17740bbb20a20cfe82002241d8bfa84880403010181d8e8b7f0773a349889d286ee469b834fc099810da8be28b8b05bf01e881e740f47079f81e600efc0f37225b2279a208511c01a4c040142f62337d8b9045b045ff8180018ae062c062d033e819f6079402fc817f00f448b8605bf8279880de0a3703f8b033d0e0287024703237ac1bdc06f806f5039780e700e5b1d4f30699081c044c042f82aea291c1001120e8bd7445581158115e0486077da2dfc1e36c0952274a1bb11bb48d2f034c836d81b760dbe036c0e80c740a8bef456d1c568200a17b18b42896b03c081ea40f600bf702ff01e6113cc406f051b83d6d3160ea7a0bd88cdf463f115710c020cf7033e03cb80bf40bfa067503d1d16fe0fee6274a1bb11bb489e62037828dc1a5e06991933ab5541fcc8dbe06e50371c15b6056e2067a1c050e048e0646f5837b80df00dea072f01ce00e6c0e9e074d8ea79189c098604d3a25bc8ade863030ff040145eba31f817de8cb70615a31bc214c07c242270263857700ad6041722c7912f4084602f1018d8583c100108028bd742f63144d153c0a9f02a801e280f9c07e0020882fd817f60f3a45bf88ecc1f7ca376204a8e2b489d286ec46ed2376d13cc406f051b834bc0d320d361933a3eed1b6c0dbb06df037281bbe0dc706c702b6c0adc4523422703ddd8a480bef4853032dc1856842602620f0a1083420d816688f8aa28f2e768453af0d9833e870145ddafa58200231780c84987f4637810686358881b4527832e81096d89a0802c508478703cdd13cc406f051b81f457834872962688e578200b137508b00459048d81df916fe078e44f3028dc11fe87084385238591bd606f8037d01d681c0c0e8f038c0229d089c0f066274a1bb11bb48d2f034c8377c897711ce19bc8cd75ce02326cc8ec337d0bd28bba05dd833f90920888720a7c186a26d107001fbd132e89968401466fa17200b9205e944f301d190e908deb037d037a81c0e08a7545d045484f3016105ab82d551d37112dd896a8c9e066ba1bb11a5e0ddf064f0335d1bb48699037a0b9d918bc7ade146e4672847841c00f3d0b8605bf9128c88e486ec6255234bc48c8859203f7228de239c1bb11a5e0d2e11bb112910b24f34e146f006e819e87014381237ac1bdc0dea038601c481cbc0738075f81c400e6c43c5223d112451a5e06ec88e50bd746db036ec1b7c0bef4b4da337d1ffe0cff067f22ee80bd28ba621f0812411ef6849c053582539196e056102ed011a42d7511c90dd88d2f06df0429873ea5a6e72c47ea25a882f5e19ae86503feb0f365e6aa2dfc1a5e0d2603e9236f85850e702120e8cde44771108d1476051e051f028fc0a400ed6078501e181e9c07a803e603e681f4e0fab03eb01f600fb2090e07cf310a01a4c443e48fc234b90d3889e62037834bc1a7407d046e701bb00dc44438066ba1ee5193c189b30eb41f403e8310e909e310e20f729c878853044e0453b0a1c5d2e265f16fba1c050df00deb039801c300e700ebf21f0909f207ac6448c3ac2df813cc406f220807d08f940c07820022f5d880e84b102590259c0f000f4f03d503d7c1ecc0f6707b581ed81eae89e6220422df8881e851c837f0f5a42c903198533c8692053b053f0b4dc3499ec0c2f5d87e48be702fa03bbc0f2405f007eba349873a01c8b46e721ba11a5e0d36069701ba81a9c0ddb08fc06ff466b410018728881603b103b2c1dae076e077501de01dec0ef71dc921dc10b24077244f30349a1efc337d0bc5038e5ab83a6e21439033d0e0287024703237ac1bdc06f8038601c681c7c0e5e039c01d281d7e0710072d81cd80ebc0eaf0a2e30f190b850eea84fb03d60802889b0226103340920882e45d31053c126e8422093785e9866fa1138875e85e202e902e9819fc849045358474423545496080285ec466fa17a517740bbb067f2124114b40887049bb0618180e8c7a21cf02c1d08442aea0bd88cdf4343031a81354418844ed21860186e05410cd90bd761be22fac1e5443811fb50400606a90e18103688da02b102d6d1b6cc1841b6f045e055502d19754698d81b5f04004483a34986f08940581590666212a83edc1e2c0f9f03f501fb01fb607ac078b81f701a4c09e6211701fa1080285ec56ae0b55474dc431142f110c548654082e441790cfd1bd60701072381151114e843e041f820f81136044e209e21ef118cc237716f103e2d0a34099f44d3a467057d28c160302014050a048a16029202958572a8c6f0d99a190912eeb6381b9f070c219c8eb6d18df0cea0a6818fa493ca82a1136044e024821ef10930093612932b7880e048f8b46f701468097c07241b5923108200a337d089808a74380a38191bd606f8073501ce075b68742057782c690ad2085e05c7a17400ba20cfe468f14ab86f52738d1bd6049a24cf0cdf42f4a2ed817740bbb067f233fc85e0430403de2b7881f16851a8589040142f621138114e87014381237ac1bdc0dea0386039a80e70074a03af020b909208aef17768301d0c08b8460802840e041790b7d089c08a74380a1c091c0c8deb06f701be00e181fa6038801d085c0212420800c13c43de28ecc5bc4081b47c5a2128084c051a025f0337d5ab82d551d37017a5134e919c05dd02eec57d28cfe4302033fc14ac231042972ba2a15a10ae808a888a756ae01130113605e94fd322eda07a438191c0e86f8037d01d080e90beba19be8c7e05bd01fa55ab82d551d37017a5175c0bba05dd833f919fe0cae052b10a58114e87014381237ac1bdc071a03a5038ec1d3c075e04d58f1701a2cb88d18dd0401444701130105ca31046f52738d471a22e54297037ac0922388d03a703aed09fc1d050e848deb037c03818114e845442210221c5d8c1006173e41250200a17b119bec0cf56ae0e9b80e02870242f4a37ac1bdc0bbb05dd01c300e340e3e03a501c400e6c075e067f2124114b408870f5eabe1d830c046602d2031a8180e882e4c60a26a818f4044c04cb04ec91b80701a1271094084988f5607cdc24a877f83c2e12543c981f8e0d26107dc0b0a10c210c808684229211a22a5c0f120fbf03f30349813cc3db642c9108b87dd5033d0e028e0646f581be00e180742210bc0f582002206d0d348d36037888a891d9d033d1c0c86f803a11079610cc1001081808aa03c403c781e5609e6203781e31843c41e51e3705a82067a38190df00742210b8b8fa0eec1f385cf817b119bead5c16aa8e9b8819e85e94380a1c0917760bba06f5837b819fc870c03a501c401c54073603af0124114b408870f5eabe1d830c04660467031a8180e84c2028c119c85eba2f6898e415e208d4100117ae8cde60962153015340adf46930365d1b368d2f069b8377c0ddc49f65ab840cf45db01c050bd28deb05d301c3206cc1001120e8bd74206022ac08ac3a2c1d15a352d0d50ab4a0697834e81b7c0dde237f044e0299419386f5237d939c68deb06fb81c040e520eae03a60115183000499152d05927abf040156aa8b57074dc40cf4380a1c091c0c8e0746f5837b80df006fa06f501c180e180722072581ce00e940ebf03880393c1d5e0e5782f30401441722b58487285e20b1904c602990a1e845321c050e048deb06f701ce00e6c0b1a42f10581838d038fa02e41324603c13180a1c8e4b4393239391bd60dee037c01c041c6c0720821d071a071f37b488e18319c583c34bc0d320d4b03553fec82f6241ec6804af03428601324676219b282ee4176105d04c86805040142f62337d081c044220b202a5982a2c14f023b2226c177605e942e9033f923a20c0748d02f038200a17b119be8a6605338124108ec0cfe45d307af51196042204f5056ed0d0c0c670603a19846ed619b2152c94ab45d3024bcf5ec5788735427980a38eae60a9210085e0f88a6842f8aea83a50c078910bd89867f8b84424842ae918362c1a8276b896094812420a388d5a110e440e37b41ef20e6c90b617ad04f15399045e0c8c0335d193c0c9b16fa18d686df21b811a5e0d3606a583558c6a5030e0584113a08c411302c7433f90ba40b066085858186f5237bd1bd606f803808387c1cd60746070d83ade03641f450b24f5fa088818da8220be6a5f11903fd0df00b1a470782eed17442f595106f892114c89d6422209aa86338aba85eb262f90e8c874846f581be80e180e070453a1151112c499a0e8c874846f581be80e180e0704532221c09208534295740dc171f0deb03a08b8f82002241d0854046a04cda122545d2359e105c90370e030def071783a5c5e06907b1e1a89a685d30174809208cfe429a04744235452ae176c05e945d3063002484100109b4841c09b10d2e434d234bc1a6c0d4b06ab3fec822a2229d0898aee2818c85921e0e2f57d14fc0a7b73a107f02061c0b485bf108c82002241d14fc22a246efa1bc51bcc8d2f069b034e81a96069a06ab92b3883d8eab1781d01bc0f18077204ef81001120ec09f066ba1bb11bbc99184697834e808bc08ba069701aa40d50081b4244a488516bc1001120e8c9b064f0b7d02584940d0c6b2487825624fb60b22408f7d7f0591055f0ef542b84f00023e4164579d502110dd88dde4c8c234bc1a740d2e035481aa078004f8619ae8cd6465b8ac8c258492210dab931c866f3019019ae864e0673a5a6d0de28de64697834d81a740d4b034d0355de06c15e00b243b927abf05e945dd81241110e08a64f5ea2c580b4885020dd88dde5486234bc1a7404a8069701aa1718426a84eb41c204834241d0c9c0526031881a110b9cd2f20e02906f806f073446fb87198376237691a5e069906ef81bd05cec864e0293389782e83d8d851b8f1d408a888a7444d811303f4c8deb03840fab5120ca61a44971ce38200b00382f64f7855f5a85d1211b0650066ba1bb11bb48d2f034c8377c0de80fff04f3100341e340f5b077303f7d1f760fe607ef01f440fe204b015c10b57020102d6b2d370f7a42270b939114e870146f581c305c1005e945dd8124114b4c2a60a30b9ce12d673c219bc8a4a06330d820673c3ffc70168b7705b70e6d91ebc0fbe03c701dd07fbc1fd21c3ca88346fb83ae880443ffc77243fef5ffa2e02d16dc0b2b0fe93ebf5fd682cb81ffe0b2a1fbf0fff1ff58fa783fa44885ce54ffa07fcebe9e0f1d3e9e0ee93fd352320fb1c7d7eb80b45b70e6d91ebc0fbe07f583f9c1fdc0fa604af82799fd742a3c2010a05c42412bb903ad4ff457d3c3efa7f9ebe9e1ebd3fc45fe5a2db809e03dee7d7e86ec46eda34bc1a6c0ddf0374344f82583fbd866fa386c1d1e108742e4017245e74337d7f668522052383e990f74b8ad0322231bc089c90f27d3efeaa08028aeb45752156199cc28ddf38433790dd8bbbf1bb73fa71fd32fa787f5cfa787f3c41990df00def07330fe0870163ebf43762376d0ddc8d2f069b034dc1a5c0dbe03740366c1914ba6e08040cb587852fe327e58ae2b14e62fa6d76ec1fa10f180f7a43f728bed4cbe11f8080401e79146eec8e7ef83f7d08040fd307d3c1fba4cbefdb60af03add1fb98322918be063117baa2ddc7ed8e6da0dd0b8ad069b0376c7d8e3f6c1e7d3e9e1ef73dbb574a04199146c06f8038281c2808028cdf5ef0abeb517760bba067f22e9c0920870c46f581bf80e022efb0453a1151162e044642100ae6864d8293d6f4410050bd88aeb5cf98aea82bc0fd05fa4c2bf85eb4fca513cc0cdf4290814881e6e8a37088a3d959f1d8fcd91bd4be0646f5828ec0e023ec7523201ee909e083be7e528a3b1f63a91900f74bdfe427801d291bd60701539929cc55a1abbac8bbc277c13cc0cdf5f5e233e80fac0ffe1f86214487e3a895f051707a28517028a80f4487ca4817a1be01c0c0e1b0200ae101114e888702210124108e20896081c848284f3017b119bebebc46278315c0c580c5a062d833e81ece0fc70258014601a4cfbf266c6fb667da207a25f6f01f0148c83eed46f5237bd1bd606f8038081c201c3604545e2c2bb89f748fa5c1fd68b6e7d7f0401438421c291bd606f803860381808a888a7444381108805cb7dd0df00def03850fa55f48c10051bde0e2f07330269915d48aeb442fb67a9f65a37bd0df03ec752320b7dc3e04fb1948c8fb1e114e885b105d0b777d7f07c054e62b8ac0e028deb0386038f9f444335d19360c9e5eeb0cdf5f58a17200b923eb41f1da2f3d151ef9ae0a940a8e1f358bce9f5722a387c82421e7d4817b212be0a3709050708470b237ac0df40dea03a50399deff4f9a97ca286f806238312cdfcc3fb9715a0b6e1f3d8c8a85d30bd69d42040182f5225291d9412097cf0241a090489065f3c0e2b47f5c32297d0087084385237ac0df0070c071f03a3c7d020bd642f522e98092084a604a589da8543a8218241224197cf00feb45b70cdd419ac9b490dd9040144738cf6d105c870c42ac020f9d6c42ed9bf34f861d6f41be01d1e0eb70804286a9ecb8e8f875bbe428200a17b10e628e67439a237ac0df40df706f501d281c2c0719041721209085c3625134d040142f622ba915d68566056582abc751c20ba7c1ebe06080421d691d6e8deb037c01cc41d2ef7f215cc87314733237ac0df0075a08043ded83862f85070dc337d0f5207b007b7b4b7866fa17200b9207b003fc83fd81fbc85e8459781d191d1e8deb037c037a80e94f8ae0c7c2c7a1cccf7fa1bd48def46f581be00e8c0e1b211710890bd50738439ca37ac1bdc0746075b286a85eb22e9978b41e710c40f63a151e0549080421d691d6e8deb037c01cc5ecac2edc0bb8eb26165e39e11ef6af8180df00e667bf90cdf46950349c67f437bd336086f8070d83adc741a43be0a32d576146cea160bd8b6250200a17b115d68aea455781560740c301e1bde99b0437c02eec1c363d8d5a2584909eef8fba870d83a3c1d6e3adc21df09e61ef0248850d528d2f03680eb11172e0b2e606d3dce0f3909e61edd01e7109983dce45b582e2817160b7f05c303edd0fbc8d2603100f65058e8266379cb04015ede83edd7b7cb75c5de68dd6074e806f80241224191c0c074407478cf6067e6ddbe0c40f6ee0b343a9f71993ade76473db407dba349816ec0a2e031039a5856b816681a4c0a2e05bb8f6505ab83daa02f522ed9ed4c16f80fbc8c661751a18842d368d2f069d821b819bc8d4b03570362c0da008fa423e2eb1111ae130156a906f807330ec4947ec173019363d904f3105a08318817302be42e287dbc8b2466fcea808904257dd00c386de0f4e6f0133684ce4200211f111f4842a041d081b820022f5d0964ac4a08008bd75eb8a1530153407cc02b8a365d1a5e0ddf11510277c18cc6fd67ac68f4e7ac904bc231f3d6a451703cbd6d60a18650d22b121e5f040142f62f16c78c820ba13be8bba1ffe3d5f03c801f51e10c241d19bc84cc1e69a28ec147c052003b603c280f0c07a807cd03e9c0fac07d90487012c013cc09df1e7f8f4a01a4c3d2c05970f4b47a760f36451b8e9b820103b2345c302dfc4608bd3945151fa885170ef5917ae8d9746cd2366d1a5e0d36069b836f80dd006ee05f7a4db832242a98cbbc2f5d77988d9757468d9a834b014707a00bbd646cba36691b368d2f069b034dc1a5c06e806a78745d14f40a7e023e2f42c0f728400459701138462408a7440da381911b406f81e2387d282002365d1b368d2f069b834b81aec0d4f023e26f744624206e789c3cda17ae866606930f3b923f08a2e069721a711a5e0d3a06e701bb00dc40c8a43222335918be927e1e6c8a371e70a28a81f0cbce445c302dfc0b080b2e3feb3b234817a8b488044f3551a5e3993469b81ba419148644462f831bc2e2a0b2e15ae87b983570362d5b641001120ebca94455022ac115e0ec6077f83c2c0f100f1e079303cac100e080e1e5ea23b8745804b004f30277c74c22f5e1df6895f051b82f5d74d28b7f06930f1401e36855202b8a2b79086c8561069da1a791a5e069906df01b61e28cf275e10c1001154c0aa71197a42987850898a042509cf820022b797906da0a0800bc46429f08a89778c0ddf437821bc50de491f8069781a641a6c0d3706cb81b401b9c0da703700367c79020aee06330154815f48ade420c02139e144100117aeaf9005f7a2afc0c700ade464322a9c0af23c2844253ae68380a38191bd606f8038601c29d6fc2e18179e87464747a1d211bd606f8037d037a80e140e074c39098e044b8ea31134c861613b70dce4577234bc6cf414a54ccc25e808821386097c4076080284544453a225808580490449708ff8e2b0bef9de1229ddddd41a581716375c5bac0e9d06ed23c1777d50b7e6eb9055204ef83198778c3bc2064522b791b9c8dcf469781a641b560dbe06ef81b601b8ebf0e32f62c6a0802baa50bd90c2e143d05ec463f012f0137c8c6b5e12a30681c5c90b56a1b0c5f727d0400421b28cf440dc31f8711a31ae12f4044109bd09df77fb0b8675bf1b9b0e030e8f759b0bb616cd05521df38571866fa14840a442a5a19be85c802e481ec00fc007f907fb017a11d1e86f86eb9047c5e0388fa822824415bae430bc21841319d3541001120e845c045d93749bae2dda474e8efae08008907446d131f820022f5d778c3bec51512377d0de28d2f069b0365c0dc0057142b822a98154e0bef4563081b9de13bd69bac01be00e880e8f77b704004483a365d1b368d2f069b834b80d520d4f023e223e946244dd60802bbcd1c480120967b0e8220aa415c61b2e8d9a57cba34bc1a6c0dbe06ef81ba1791c2e2db804100117ae857142b822a98154eeeae5f6a8631261b05c2083dbac6866f2365d1b348d2f069b0377c0dd0bc12154c2fbe1b2e8d9a46cda34bc1a6c0d3706ef81ba00ddc0cd65d3422f5d19bc8612189c864182b03ba99c4839ab855f906e86f5837dc0e2c074c5e07040146f7838bc1d2e082e44bd2f038200aedf914d40a96452b8124111340bbb04a721141751009ba235904004483a3ffc0812040a040b021bc0870043a024401d881d960ed703b703ba80eec8778077b8277ddbc421b847d4337d19fcaa894296014d07556124209600d261d978ece916d63b6003b822e280b7c0ec74773a28b8493c3375066b266180c8886ec4637834bc1b7c0ddf08590ad74767c146075ba340545970ed611b9c8d2f1d71169b8645219110c5c0c6f1da803b3d0c60231a214d05ec42270229d0e02870259fd837ac1bdc071a071f01d280ebc0c6604d501dc913b484ec42a00263c5dd48c07465315bc9d8ea2b5c76628a8f051b83b1d0b783a6e05973af59d910ec9c763c13c01d9ebae20b4da34bc6fca8dce03180c8a84f30199874dc10081c4839a784f30eb74763c05bc647709e675713b110ee10a8f02a4840210eb48eb746f581be00e6228fd45958ec142f6417b176048a8f02a4840210eb48eb746f581be00e6228fd4cc30e8e91896061015d709e60cc30ba50678a86f81d750ebd475c6a8fd5d1d223b8145c097e75c9051215982d9fc19ae8ddb469b01ba05ab80c8a43180b5417baceb9d146e0b771d8f0b7775c70638055f8b0e973987699d6f0ec785278e74d0c64a06a74da241a7120e2e274dc4022741a17aa1cd407380577858e86f5839ac2c1415c10ae288fa423e220ec10ac206e19148644431810a68597017a917740bbb1d500490866daeb0c3374336d757e19ba18cc15f20bd88cdf465f01981cdcc17b119be8caa06538301d0cbc33fa20cedd726eb886f820d1090746df21b811a5e0d3606c5835582442687e0b341f72084220ba7368269a08028886755108be09f5362d4228225e944a42638131ee6c2168c88fa543586d894208cdf9775a05c863f038bc1d3688de1c3607200248214d01134276a1d5c875946f5837dc1bd4070c070bb3f59bd6100886fb27ea4603c17b11c5e0e9716d4099f99fd811042284cfec2284d634483410b178cc2eec11361c954841011c0120c84014597017a933600748441721be8107c0e0708a3070c470da37ac0df0071607573a6b85972b82978a0231824843a5db7bc14c82874277dd33cacdc66bc2f5d74ba0efb5d160e9790a9233a245ed028b9884ce941d28c2f5d74a6869102a48402167448eb745ed01be066eec42674a00d2604f333a283020e8a4165c3a47437c0349864e6b37705170efb870d83a3c1d6e10ef42f522e5c741a078c462f82aac0b428daf516b06d88200a17b11bde0e2f073303a5c180ea3b7462382ba90ad0061c041722118269429e9cf7c11e90a7823de163e3a17077dae8881e2c8d2605173a1f82c901e3113cccb5a0bd8ba0e437c039981d2e0c0751dba1545cf5c23b874180f1646930e8390df00e6619bb8e79dcf5c27999e2ce75c66fc16480f1889e61c4839498248211c0417415a041743ffc0bb416b2196e056116b7236f11b28e7a5120c8482437c0386c1d1e10ef42f521260129412420c64249e0c850ace05678301d156c20ba14fc22a246efa60a973f4327873a8335e1d2e0eaf739305ec42a882aac476e078c4603a337d0e948e9746f581be00e8c0e1b075b843bd0bd48ba602e9043c024844600e2b418c826d4301d156ccce619bc8ce6077781e483916a2e7244311f9464b05ec5ce08cf0d0cdc8aea4575a30d8183c301e465217b217ae8cd6466ba32dc91bc10010862086710370c0746530cfe88bf32e685b702ddc79f410050bd884c902640d118603c17b1097c097e1bb08c079c5c0e69d163e38ca22410d26059d3991820022f5d19bc854c054d01f301f8c0fb7456f2365d1b348d9b4697834d81a6e0ddf037401bb941f4357c1b1eadb208008bd7466f2e37c72e48beb02fb01918191c0c8f077b03f696ef60ccf4376237690ddc8d2f034c834dc1a5c06d806cd8e5240fe4855205a322b790ae2884e020c881b820022f5d7252396442590259812ce04b4076503d381ecc080f05f309439434c277dcaf4401c4cfc337919aeae864327191d820022f5d19bcb9381c9e8e02c7294854c054d03f181f6e8ade524f0365d1b368c8a4697834dc1bbe06ee242b394442cc844815ec2a05c48bbb404991d83f5c0fd0a49e1b18832290c62bdd665d0b93746f581c2008e8120a6ef4e4d20e1807121c7784908597044815ec2a05c437c022d81bde070a1b1ba98692bc2d7f214ee0a2a1c920e46d72463e1a4fd0e252205e86f8070d839580e881120424822999c79c100117aeb90042a602a680a9c0fc6020403edd0f8885ba0817a40a015bc86f817cba386c1c4c112046378124171de049c053301f79718223c61eed38e4437c0386c1c4c0e5603a2044810920b8ef1c058c8ec14cc0f8b454b229586c4485947123047202ee012090e108deb073b039f8166e0b6642c4829984a741c280904b8e0423a380b991db62482002241d102e040c045581158115c08af048781e481e540807040703c590b7438cd453b8c9e59694277d939c1668678aa05c57b0a1be01bde070a130d2bb840e02a3d7224504c604cfa41910df00e3703900395813ae91a2152d0b2b089021be01bde070a039703998120c84825c560e289c50c2db924f4100508c82f1404172124110bc070c4573237ac1694b88e5106d5760802b4330200a17b1105c885e6fe91c8b43e4adfb00ca055320c621a121a5e0dca18570eca07a703499c0f4cf3866fc122809220d26711505ec4305018384d3c337d701e892f049b014a814b40499048321c210e12870a470b237ac1bdc06f8037d037a81cec0e7e03a501d680df80e0607478399c19fcb83f44ef8da2c70d2385e47ff8e1743ea43ffc1ff48f965b082a060165e07f643f92319814540b6e5d55385c4595b61087ff83fdc0f2007b103f081f2117ae8a2a1c260d9f562128ddb45ed034d85eea86e8413337eb45df02b286f7c040142f6216c916cc8cc604738301d6f6620ba0b3011521ffe3832540c03fdc1ff407b103ea01f840f908fd644ef8e0980b74e0921ffe382007fb83fe80f6207d403f081fd10f908fd644ef8e095163ed9da0b6c0bd745150c42517b4c90a177417a21454d9f608008bd742590259812ce04b4077f03d98101e0be64c5f07ae03f4a1f480fec0f1b680b376c5bf48dfad7010380902dd07e982dc23b49bffa1260120c87084385237ac0df0075a072b37f885958d85817ac8a9643a3237ac0eb4dfde152cb7ed048321185bf8c2ba915cc8c1715770cdf482f2299c0df0d89e1656d87a16dc3faa1ffe0b6e0fe937781bd6011d1bf142b282d94337919ce991f52d90cdf424121c210e12870a470b237ac1bdc06f8037d039d81cfc06fc03af039581d1e0718073382a596f86b7c61be22337d0ce80d1f1a00a2d9d0ba22cde19be8d1b1bb18cfe87ff8dde56f7a0aca02da22ce859bc337d1a360cfe5bd3a11846f5e0aca02f62decdbc7c26a8276417b1156c0847430605748200a20fc0a18267e0eb4b3c046f58239c0e10120a080285ec423a012090e108709470b237ac1bdc06fa06f5037e81cec0e7e073d8399c105c8acf1bc702d99166e88c602ea0de181994301e0bd88cca02860301d0860858a05732305c5754470c19562d3e17ae8cde4323032383344241d19bc851e051f8b5cc7c3416e87ed416e87cf416e87eb41d291d2e874c46f581be01bee0708070d837d99fac1005105cb3b06ea7375a6ddf06180a210b2b1fb50dea46fb237ac1bee07160757374e85d3a2db82b526e78200a1be40e30082e426509a6871783a5db994dd34152c8729472b237ac0df0074a6e670dea46fb237ac1bee071603a636f78200adc0508c20462024c02318125c373b43a521d311bd60df7038081c201becdce219be8d1f068f0b1e9b91adcc50cc2dcda105c916008a1107b0200adca466dc38bc1d5edbde0bd88c0746530dca8218a0d165b2c8ebe8200a3ab90eb28deb06fb837a81c2e416e6e08840142f62337d1a36370d42fc0d8350df00e0602282dc400904842c0417237a91bd60ea607572e95870badbc51bee1d660802b34e59f78cfa00df004824417238180858114219be8cfe5b2c8eb7848321c211c2c8e1746f581be81bee074a038c01d640bd8907b196e0336d134c8c37180f0cdf468d90bc82002100517ae85ec47ff8d9cc120c87084384a1c291c2c8deb06f701be00df40dea03a501d680e480e06072b01c60152cb6a3453b814e01454252607fb83fe80eec079003d881f500fc207c8429903df96d16231a1b59225bc12fc04be0603a20b90c2204c9021202fbd134c99f743180311c19148fd646e7ac6850d320418035c89b684cfa14204ff4100117ae84b204b30259c09680eca077f03d381ecc080f05f309e49317c100117ae8fff1b49a12c812cc0967025a03b281dfc0f4e03d8a3d981ed6080f05f3286987ff8da0c1fee0ffa03ea01f8413be368a458fb67985eba337d14ce0cfe467f8bdd517b4c426165cd87a19148afa4ca58dcf83270327d7bac335d19ac8c9f6bf30558105d04544453a1130fd343ffc0b242df51fbf0fff045b0118408c4092e1b1703fdc1ff407b103ea01f840f908a2a03280335d1bb48ddb434c834d80db00dba03740d961163e0454470321be082f43ffc6ca289df06452632420ee0c5f460b09df18218c8a85eba33791ffe06460647819200ce00cd746ed2376d0d320d36036001b601b7406e8027ca2d190b44853905cf215e815ee322a0d321ac6120e8cde428f028fc1f0c86505aed326703f42927889342cb9775c38180e3c0e5602282137909d22a5a689633fa56c416ba18966ed61454102f1f170cdf474783adc21e017a219be87084385242091bd606f8068f81d69420439590e5886f806fb81c280e92bc0a125e093647510abb15cd070a03aa03abc120cb5ec19b506515bd109074319032291b9c8dcf469781a640d5206f40244a2e6c342437a80e1824c4092105ec466fa3ffc196c0a3719e68d6ad17fc0600067d01de00ff8b3e16bd708c60cb535ae03330d780680a07ec5a71232dc1fd6847402412cd90385410010802890745eba3379150e34e2430901850196e064447f5a339d1b9c8dcf423a034bc0d3204824354835d80d6206b9037a01c211bd60dea03910392c0a228a1f44f5227ac149e06321752229b8199c05160263013200f80882e44e7a20bc103689770447826d921be122619bc8b8a1a9307ec9a8fa2a1c15163530066facf846b3685c902e50d36869c48cb707f3a11d00904b2e416cf040142f623ffc6b20896b04b701ec920108eb646f701c9850f4d55c6b16b565201124c40231049085ebad14d080285ec466f2337d1ffe0611065b81fd119ce8474067f812090e10870946f5837b81bd407220725839d81cfc074a03ad01c90143e85114603a33f913d48d1705b3a2da9166e885f06578232916cc1d691d6e8eba46f581be01bee0708070f024190904b3dc20bd04015781a41ed78f42f5d19bcb4e243090309c196e064457cb8339d1b9c8dcf4374234bc0d320d360354835681b3c0dab06dd836f81b9406d806e381bd01bb6353745c502dfc0fd28ee703192ffe87ff81dd80fe885c007eb215c13690bf960bd88cde466fa3ffc192e0ef707fdad49517140fdb4a15affe9a71232dc1fdc847402412739450fc2f5d0bd88cdf47ff8d421192c0cf707fdad42c68a68cb707f7211d00904870846f5839f8176c2d9e0978052913ff0b8a05c58d0147edcd34969b40fff19f08d3840eec0bd7466f23ffc69c486120613832dc0c88af9703fa2339d1b9c8dcf4374217001a5e0699069b03f590d520d5a06cf036ac1b760dbe06e501b601b8e06f406ed815c10c64bf9668a62f5e17ae8cde45c502dfc171634051a6a07e985eba33791ffe0fef45bf83f9d196e33f719cf0cdf47ff8d3050b9005c903d803fbd0bd08e8f437c01c2809048474081783f9d1f1e8a2a66eb040142f62d2b512d6096e69750489452f90319a57a11d0696a3d7a19fcae750eb53375451501e9945e49028429522d0824127394288417b11ffe06661a2a81dd867c23486024121c210e148e1646f581be00df40dea03860392c0e94075a072b01c606910b4954308b41c82f623ffc6212b4780515012410f908a66050fa1445152c89f70264a8c387ff8d1bc7eb43ffc08e2047403fa232dc66ea8a2a03e4240bd0df00e1b072b03adc09208cde466fa3ffc62128a2a03e4214a8152c8a6767b30bd7466f2339d0c640c8a46e72373d0dd08d2f034c834d80d520d5a06cf036ac1b760dbe06e501b601b8e06f406cd0376c17de8c2717f2857085ebad11c17de8dbe4697837382c0e322a0df00e56075b9ebf85d382cac877c14a4097827fa0c22d11612fe20ba680a05ec466f232dc19ce8cff1a0b2d09568763423090504015a190239808e2082e42108118422bea3f60842a3f619be8dea46f7a37ac0df00729070d83adc19fc8471053381241125e2a5a0bd889064384238591bd606fa06f501d280e300c074200a312c134e89a644bf9010866fa1fa508e80482438421c291bd606f8073f01d681d1e0cfe45db8299c0bd48b6a42c42b27856bb267837c037bd30d441ec4d34337d1cac0e8f075b82a5921f417a20e02aec446f581d2883dc2fbd508e36fa120cb3db0905042c023801241125c11420bd88708470ba37ac1bee074a03acb34b82f6237a91bec8deb06fb83ab80e98cd2e17ae869c57d5a34e80c248c6e08e2ceca080288e7676910ce19cf0cdf44832120908c8046102482129012940a9642f421a282eb42f5d1bbe86f14697834d81b9c06e0124f864482cd106682cc258787578cd390c44336e0802875a475ba3ae91bd606f806fb81c201bde0e1e048321209105c847202308490860f8c078200a3ab90eb0875946f581be81bee0dea03a501c601c2e082e5781a108448341001120e8fff045581158115c08af077f83c780f208f2607958201c101c32d2078b2ce1466f2851205ebace1d62128612032221ba11a6c0ddb6511329e0c628cd682df02e281e368efb45170bdd566ea249e066b232291bb4917c65cf337359ba10088515040bc783c32dd884c2cad5c142f5d668e064446e721ba11a5e0d3606db036f81bb60bef59a98cd881df68a2e19ad059a037c105985958cba508028b5b45ad21578175c05ea484103a3d120c86f807330417908442b9a66a08b2b065bb2e9877da28b924f417b11d2e0eaf0603a336d182c336a1bd61d2a17ae8cde46378cce10c240bef46df21b811a5e0d3606d7837380de232a119150566105d330206452cc7816560bd7466f2cc7c17de861106130339d0de0869906db82d6c1e368bb605650cc380bd4874646f5839a80e700aef0b19191d19bd0bd7431881e31165e331705f7acc406df42f5d0c220c26198703c6d16b68db64697836bd973c17b1176c0aca02f521d191d1e8deb037c01d281ccc0c0745578ae685eba337919be8dce4697836d81b7c0ddf05f7a4298184c07824673a2d6c16560cff078da14c8176c05ea43a3237ac0eb42b2743320cfe878da2ed99714cb5066f4283d14dc283a1cfc8deb0e112b2e05db0725511ce0472138b849082f62bc0d20f60c1f0cdd0bb65f5b10f10bd12e9416ae286a834101a002d1433796528b29e19552cb3064dabdd619bc8a2e077dacb190dd88d2f368f0cde595aa1a00199c0ce745eba377d0de08d2f034c837381b6e064446130bea416b6327a0f190bd7466f2333d0c24064446e72373d1a5e069906ef81b6195042f5d19bc8bef46df21b811a5e0d3606d781bc429aa0ce7434105a28289033795eeaaa2103400335d1bb486990360013e5598c2f5d19148dce4374234bc1a6c0dbe069f0376c17deb28542890335d5eea864e5673327245170145814540efb4783a10d837ea8561078da2dfc82b4bffc78dc18c019148dcf434c81b600aa8715a62128bd7466f22f685eeaaea4434001a0819ae8dda434c81b602d142f5d19beb23b429081488148c07a903e703eb81f5e0fb6054b234980e528e5646f581be01c96074a07178c94062128bda648d05ec4517028a864800f3747c3a301d3a7284c90473050e82f621844180eb24017baa18c9752428b814540f3747c3a6fa0e9cc1001120e8bd758e6210e008740ecb03b703bbc0ef00ef70403010181a4c31f145ed0c88019148dcf437421a641a6c06b906ed8c8850a70136a2314bdd619bcb20459068bdd519fe063103400a8890ee48cd74697816641bb68dbe06ef834d80dd010b217270ecf829c028b80a2c0a2a021b21a790d3206b1035cb1e385ebac094605e2f970322215c50ae086e842a902afc184e0d3603b922cb81bb62b8216ae03359639ea1aa17aeb1e018f102fbd1b7c8d2f035801ae01b9c064458d6a14e00a2c0a2a04bb89af97cf81550cadcc768191486e8469b034f863a2c4260c600bd745f7a36f91a5e0d3b06e701911635a8a2e028b04368517028a856ee3b1e080285ec587822a78153e07e407e503f3c08220bf605fd8349862e0319b18d12c615165c31aa08fc08dd81e74863005eba2fbd1b7c8d2f06e70191118de31ac45138a8896fa4ad745a723dde17ae869a434e234d81a7406f103710bd245f7cc0c417ae8c8a4cada37391a5e0dbe23110bd745ed0c65860602fb55f473185582183e2963108bd7466f234b90d34afab4697834d80c2406ec0378af4a88fc03ce9165c83625f6a0c8a46e72373d0dd08d2f034c834d80d520d5a06cf036ac1b760dbe06e50377c0db00dc7037a036681bb6bf965e743158431c02afc5f2e2fab0322215c11b9c8dcf5820834bc0d3206a906ad036781b560dbb06df037281bbe06d806e381bd17f2cc4056270249318a0832291b9c8dcf4374234bc0d320d360354835681b3c0dab06dd836f81b940ddf036c0371c0de80d9a5fcb0cde5884a28a81f14a2bb42cc83eed5e64063119cf040045eba2b680ac00abe188d0be5c5f560644440da37391b9e8419069781a640d520d5a06cf036ac1b760dbe06e50377c0db00dc7037a02cd817deafe543028b468200216146210081b420c0c425144e0a2a17ad03e2945768c8a42cc8373d1f76869903688afa97b52f74866f234b90d34afb54697834d860024c2a61fa8abe187cac3cd7dac2f5d37ea857057cfaf5c820021580157c081b587982aa8cadcbd69604a0a275ee90bd7466f2c271189e06280314818a818ac07b403ff017c0190c8d2606e72373d0dd08d2f034c834d81a5c06a20359035d81af40d86036481ae40d680d9a06ed8b1e80f9289e7185c815c50ae0b0bb020022cb86158b0bf1862210a410ae139a0800881b4a30210782066262e144e2461052f043702b2410010ac0625e0800a37618572c2c5109c081b420c0106826cc100115bc88365e8f0b2e185403dfd5c9c8a5602992e9d82002c28415bc8836040da2128084c139a0800884e02b22518148c2262e08008bd746930bff90c5c30314b03a377d0de086f14379234bc0d320d36069b81a800d6006b806cb836bc1b9c06ec06db81a681b5c06e006b78191123f02376183882fbd5ed4860603028289c15bc8ccf44270bed81036af4f420ca4ae82002100517ae8cde466fa2f68608230430613018480c720ade466b2333d0aa20836032601a000b3c081b44bb8bea40848084b181aa2d6c087c087f42488ad6c165c04544e8aa1c051c0c8cef033c019d01bd606f80888237a81c5e2b770417246483ccc28a80c64bdd608008abf031c0be5c0c888ade46e7220d81a5e2f4746cf10bb96ae0bd696fa2647c0a7004d4135f2f9f1812b01d85eba3379184c061202b82339d1b368680069b81bb8667c377d0de28d2f069b0365c1b9c06e0179f064485eba33796022057046cba366d5f2e8d2f069b836f80ddc2fd617df040045ebac025158c0c2617cb8beac312e15c617ae8bef46df234bc1b2e06ec11818b9d954448a275eb5059439310bd757da832291b9c8dcf4374234bc0d320d360354835681b3c0dab06dd836f81b940ddf036c0371c0de80d9a06ed8bf940ae2afa32311040045eba33795f860ade42a902aa80aa80576040da2fbd1094084b02130bf4d0c240ce7464d8ccf8483a33791ffe0c2b57a3832dc19ceaea442ec0326c0a780a6e029c01a11128c0b9b0913040045eba337915b4084e040da10640834187f05f7a1584166c2b5c19cf05a9166d0d2e434d234bc1a6c0dce11ab8c8a832c91788ae605e985970b5702f5434b95f361a6a0c620552056f2bd7d7cbc37ac110e421608009bf54cada2b18c4bc2f5d18bc060617a585718697834d81b9c06f15f230d9746cd234bc1a6c0ddf037408a883224100118be0aa6064322b790b0a084e057d2106040dc11510e0287024703a37ac1bdc06fa038601d680e20073603a402c1d0bd28bd645dd816903d7a124226c8baae17ae8cde4673aa8891a5e0dbe159b82fbd19ae918c20ef0bd746efa1bc51a5e0d3606e701bb00dc012711915105948a0848285eba3379184c998617de918e1b2f0bd7466f2bd3c17de8dbf437021a641a6c0dd60378832ed7a542f5d18bc06050cce0ccf89870cde890a0ccf866f23178673c10010c888dce4697834b81b4c081b44250b0e84a3048985eba15c545fa15c2184c19120dd88ddb4697834d81b7c0ddf03740bc8c32242f5d1bbe86f14697834d81b9c06e0224f05ec466fa1924192c2d2e08028704038b041a823442f5d19bc86380673a41dc5f7c269912f4042e105d06f80717a2f2842f0b1b82f62bc3866fc3ab95e18448a08028def038501209120c847020e9064903250cda8757a1d650df00df707478385c0bd4894a09052ee219cf107b134f1069120d092e024d0241917ac90f10e1515e1295704014453a8ea4105c8468021604808380a381d1bd606fa038601d214f3c1be0757c251c248415a818f42c6e125cb32619bea65f08822e9d8200a229d4752627a1bd607014c3506311915205c4241224bc4c348cdf4703a44410df4068a22e70400431d091f9417e8aaa20e10cdf55c10b57019fc8bba02f4a17591d0c8e8746f5837b80e180702201b0dea0386100b8200a17b10e028e0646f581be01bd4074a071782699134e897b04bd0301d099420ba09b084da44b7810f8134e97ae08a908ca05c3205c82a602a6856f4b7d032242f5d19bc86460647019a91a4c63161a4c249e191504004483a26d909b0843809a92893054b28c411cae8897037d2d5883a3240dd715c196866d41d691d748deb06fb81c040e8c0e1e209d0d2f069b036f80dd00c8a43222317d1ac42f5d5d020cd7466b2327c8c5c2f5d187c0c3b17df2b3d1df70cde453fa339d0c9c25fe4334a281c27a4339c66f437ac0e2c8bca19bc8fff16f50aebd19fe052603270335d0dd88dda46eda37791a5e0699069b034e81a5c06a9036001b200db00daa037401aa05b0a0584171f0b9380f328ecf09108b8c123f00b26083b832290d04b8de080285ec466fa1138114e87014703a37ac0df40e3e073501ce00eb40e5703a404021711418c40b986a5a0c6404da426c212e421be21fe080088be04fb22d1d0834155a0888088714b704004c8c211f1521888bb4533074643a4237ac0df4070c0703a634855702e7c2c041d185eb433f95c3e85505c090cdf467f22ee814d40c7b1702217a5564e8a9644edab7fc15de8a1b049b152596fa05a6d1a5e0dce03760190919ae862e03262e02866fa2e9c0d14289309210bba063d858e852d2b0185c7a1198f5ec10050bd8896b025b03d29089c08a7521d04ec870309b79110e115217ae8cde4673a377d0de28d2f069b01bb00dc0249f19ad123011d9ade782e6068482660b7510edc0788079d2aebd0a4c064e066ba1bb11bb48ddb469781a641a6c288b06bd01b001b1cb6c20800ada7420483b2c100c04060763a6f69575e8cdf467f8193819ae86ec46ed2376d0ddc8d2f034c834d81a6e0dbe06ef81b600dd00d3f085d221b90adc2b8216ae0402019fc8bba02f4a2e5c8c3c241d24420a7f452f014c009e80489422e04f984bd8c0782c20b60515ae2d9b16218647c48c48fff06eda34d81b5406e85aaf0fff02930193819ae86ec46ed2376d1a5e0699069b036f81bbe06f406d501ba021648b264318819090d0890a642bd1bf882002241d115608ae09f304004483ab5c911560456045703bed11ec853a16ba2193819aea65009f32b33032804f996b7a1e615a741eb25704100816ae0aebd19be8cff02930193819fc8cd745dd01bb11bb485e9469781a64172e06f40da4068483a42b5090df4044c070388a783212686c322438bd573886f8044d83818453c337d19fe05260327033f919ae8bba06ed217a50d320b97037a248886df0462d5f3c1d190e908deb037d0381c114e8454444d9fa688fc1bda8200210050bd8ad0e4258825ac1d960eff03d403d581edc10ea517922dac17140b7f038b238b91c5e87ac47af237ac1bdc06f80693018800e18072407030229d08a8889b0248224b809320887115f83d6d0f4ca2a14f54a28a80834b346080285ec5663a2a5c153c0a9f03b701e200f540f9a03f203f3808220bf605fd883601f148d2605150194059ec07dc4310016e967ac2e2908041001120e8cd74376237691bb68d2f034c834d81a5c06a906bd036d81b760ddf03600363809e8169b42930ad8809f288b60230022fc40b8881b4244a2e2816fe2b4c03ee23ef90ac405ac459da1a083280335d0dd88dda469781a641af406c05827049812ac045495c10ae2520100b6b05c582e2816fe0b8615bba27ac57662c03467f8b16d18742c7a165923d380f9807d806932c4f82002241d17ae8cde563ca2fac0bec064606470323c0c900ef6079503f690fec8d2605150aed50dd88dda4377234bc0d320d37069701aa41ab40db60360034fc1b362c87027c213e90a74053605258118058968489440da24fc0ac42d6e0800896f04cfa13203db2ac4d03f9216480aa40ade42b8a1588083410da1454aeaa1a4c040045ebab1d058c6b13e08008bd742a602a68080a040807dba28a80ca00cd74377234dc1a7e0d9b021b0adf820022f5d0964096604b3812d01d940efe040782f99424c1005134e89a6426407b653dc82c12441f8229d39c6889b024ca3a09615ab1055da4aee111cc62ae080089074230022fc103684894447811b84a343379193e6686120e8cde428f028f8147e0520076b024381f3c87d2451501940196e0cd7558da1bb112de0d2f08ce0269d2e2a860457d32c244515033591bb68d3606af036395b64af5458400f1b05152c1b85150b0605838abba57cf0f16159c0accc0ca0b04e581c0f16159c0327c566604f43355040144d3a2699107e40420ca405540318075f466f411513db287014473011301bd60dfa3e510cdf467f2299c17742bf2426407b653dc82bb80453a226c46209fa6424c837ac1d0c0746411105ec44cfa26990c182be9466384501550a86f80ec305ec463f2bd985eba17b118fc0dbe06e502fbd214c061102b0830ad130c099f44d321830180e8c4e43a5237ac74d4337d12de099f44d3a132018741ed94f720229d11361fa646f581c201d0c074615dc0aed119fe0cfe55caa299c17740a1b1188217a511fe892f0bad0d2f03762bb58200a1108110e7e9e1454335a1454aebe0e2cab9c46f581228e534337919ce8ddf469781bb123142f5d19bc8628031483f5d1a4c06200328154d866f2647c139e8d77434c81bc0673c1c591c5e8deb037c037a80e180e064a570cdf467f2299c177406905593a1d811bd60dee038081bd81c3494ae0802a05c483321be020bc840e041f1ed983ad23add1d748deb037c037dc0e020def070f0229d4a4c403216fe0b863f51101f435c21ae51a5e069906ed033590cd28c3b566f0907466f23ffc147c04850487012a91ba4241d19bc8a3f09e9090747ff81769127604a214ff053256b10c9b168d040142f6225ace6a41138098c09db4af10e3e8483a33791ffe09270244a28f846e888ef09550907449d138585eba1aa124568d3a03090377866b41d202f54a7310e04917746f702e98110ea0e60800890744558115847b428bc783cacbc66f42f5d19bc8dbe06ef91ea866f24b8c6bfc1468783c14683b4c4c2c35f417a921a41c3217ae8cde434003268493e190a19be875a075fa88486f594ab85eba33791aac8d57469b034e80dc00de623d50bd74376237691a5e069906df01b0017de8c9f09f1040045eba12c412cc0967025a03b281dfc07aa07b301010101e0be61545212440a302aac56010ba71a2d04cc147f214a813be0401466f2ab8855c807a44673a377d1bcc8d2f069d0362c0dd80d57066b24884196c0a7f429702a59522284c60394a12f0097caaf24b8a12213493053a029b01005120e8cde4673aa8d91bbe86f046f3234bc0d320d3a069d8352c0dd80d7706c3836dc1aae0cd7466b2122509ac0cb611ad85625167c199c423c0aad00f48853202630a445152c84be0394a37ac1bd4071a071f0392c105c89aa132285118483a40810942086e42d622cb815b614a6533f0cff133783d2d0a540a4f0483a17b119be89df094fa34bc0d5212210244a59ec14fe852e029802a590f4887294263037ac0e340e3e03a501d6819fca911425e025f813540c07431e09d784efaa82866fa39581d6e2863152d0e460727027a850f41461540414687a5c3379547007a44ded2a68854dca9c7458f8a9c90a6c0681066ba1bb11a5e97ee23148dda434c81ae51acc10050bd8a5c50b4da48841a5e0d4b06c581bb019ac8cb614e3a2c7c224086f806f7838bc1c9c0e971523029fd537a1a49429703d2d117408f6423481445099004c904172301d097c28fd04d3a3d5d182e05920c608f5a866f214d819ce86f04378a1a641a6c0d77081022238519e88a742c9045dc7ad413885344a8a219bc8ce746efa1bc11bcc8d2f034c834e81a9606ec06c38355c19ac9221541f2a1e467f8a890222083be163e2a2153bd285a19bd0cde468301a04c634a8250a480907466f2339d1bcc8d3a06ab814c8152c872946f581c300920849c2cb909074cfc011f10912a35b33f50c660c850cde54f784c0853be090754eb03d6953ee169b46978352c1b1606ec023e229fd19ac893e0282290794eea1648519ea0ee069b02a591b1c052e14ff0cde42a00a77c224086f807230393825c6a79a211a17aa0dd80cd6465b0a78413d4a72214ac111053970b1f53310632523d1120437c037bc53a429d6533f0cde4633299a889e812410a68113147a30524147f229582220299707ad2a5e4200c1ae0135e843e08a904c6143d07a4542f04884536e852405970a6f41e968a560888291c933785a6d34928d2f022e035fc4f7c2cb8120ea99e07ad244f40920849c0898812250bd48a4e03a4aa4791bee0632039605a6d152c8d2f02970362c53fca3f0532c859907ad23379532e8c66052784d8c6454a2fc2f648bcd18cca47a0802a96a536f21be01bde0e2f14c2a14d00920870c46f581c04114e8454444b813a8471c20ba0802a8fe54a7214a40a48291e4319031981eb4a97646f581c04114e8454444b9bde866f21c300e340e3e0248226a8113409da4673a31bc1bbe99190c8907a44ded2a178244228fe466f2a4d0529c852e14ab212700920870c46f581c04114e84544447010f850e2272a120e8489466f22938523c8a7f431904b8c6c5c10050bd88a964d3b01ca51cac8e5746f581be00df40dea038601d281c5e0e0702482229d08a888960417220fc107c119c04d3a1409182c301e120e8cde466fa14900a800a56148f218c834928484146ca51d852388ce7466b21c0529a88cb606f5831bc0eb40ebf4ccb0c8a4d9884d8866f21151087c09af435c21ae51a5e069906ef8373d04d426384eb42a591cac86f80717918f860b09ff8483a1bb132308d2f022e233b866f2339d1bbe86f0469781a641b160d8a02988a7f94478f4b946285ec858f8a2e40f489bda546101241093828cc07ad2337d51b28ad70c60a226c177608a74380a38191c0e8deb037c01be80e70075a03a101d20514805e945c7a17480afc0cfe458d229ac16be5496120ea88b0244a2938519e8d36035d01bc4135e892a43410d3e035a026684374241d51160489443f02e68149c219d43410e2f074b9bf48df909a78386237ac0e02a2fa09788f36114e84544447010f943ec1130def49b790df00def144f083cd19be849c029a02268512688a74380a37ac0e340e3e03ad026a813b4a477452b031ec67f417041eae859207ad22eec173e17a6512e870146f581c300920849c142b28938200a229d47520897105d0534044d02a594794229e0ca008be4ca50cde463b142c866f21aa51aae8d2f069d01bb01bcc49f60d2033fa0e188e1e46f5837dc0e8c0eba50d50cde5439027290a6c09af435c21ae51a5e069906ef8376893ec33791aec8d77469781a640d7006f0411306990d4d20d619bf2855136a0277c50c48b1f04f3284982960cfe84f3098bd4dbea7d850290cde4354a97151a5e0dce0376032290d00335e0a5291de50908549080421d691d6e8deb037c01c201bde274842f30277c4ef698be13cca1121a5e063206e70c8a941e81e9113bc98be1d6e1eac21df0936152d121519152836541c0277c4fb09dee0e2024de163e09df4ef72820066fa14c8152c892f049b0296814ae0906438421c291bd606f8038d038f80eb40e8f04d5033f90bd0868e026309d78394a39591bd606f806f501c293a441ae520e2322a19be8936052d083642f449fa0500a0f4b5405012090e108deb038601241093891de08e204904386237ac0e1099e60802a7f94473011c40920870c470da37ac0df0070806f7840a44834337d090487084385237ac0df0070c038901d681cac0490429a02a5914ac0cfe42ef022684a7428a81e9684c60832214c8205006f8070d838dc0e400e56024822a5908e211a4444f1cde85bf82e280bcc0bc705e509e744f8a8a2a07a5a13180a6427c8125a237ac0e1824c0092108e602388457ce9cc92780c888c6f029909efc4e143d2e19bea79e024821c311c348e1b4387238791bd60dee037c01be81bee0729071f81d800e380eba054b29e900a520a56136e226a819fc89d7450d86908200a2a590a5209aa04ed221684ebc14d126049dfc4f242793047fa1c290df00e56133b83d2d0a5499c211cc9e3e14540f4b429526e68200a92781914a70a07a5a14a80a640a964394a42d10e548dee038803198126e888a1eb508b6023103d2d1454994e4e62a73713a6a2e284cc00f5742c903d69089c08a74380a1c091c0c8e0746f5837b80df006fa06f501c300e24071a071f039780e70074a03ad03afc0e20073603850395c0e9027540248298e4110e0ba6132b1ebd824e014d0177624775049a9069088446f24e9626d44e87048a119d0816c0802848244832239808c220ba08029120437c037bc0e140482448322398105c88c707a5a28a936bc2dac4e6826d44d39048a119d0816d3914337d4dbe848a138ea2dac46742722438421c291bd606f803ad0395821de90084e33040142412241908c2267f105d2660138283d2d14549c2a126c0ba722230401466fa2dfc4700082e42308241947508708484122e9c1bd60bb745a30650066ba37690d3206c033550462029509b980a640a964394a1ca91cac8deb06f701be01bd4071a071f01c401c760e5b039b01c28120c8b8a05c3092780c888c8a4637818b818cc0f5a45d3264e844f8430829902a591cac86f80385040bd171498e64da89b261c0c0e1b4499040146f781c28105c88c711ff1120437c01c2933cc40210eb48eba46f5837dc0e100e1e02482127049a08b6b4a23268c134e09ad148eea6c1089021be00e14416a16fe0b8a135721be00e140e2f0727026380a6408e602872267d09f823fe4d488b7f05c5091dd4d5c86f83a730cdf470d839581d6e0490429a093010bbc0a96452b0cfe8200a44810df00def0385020b9120c88c748ef040142f622dac224086f806f781c281ccc0e970241224194cfe082e4211016e8474c3d5e0938049043862386d1bd606f8038401c580e520def133e22dac4cfc120a11ce943e16dc04740f5d266c07a5a28a933bc2419116c994e0ca00cd746ed21a640d8004f84292014c854b419384bfca65019af040142630267d0a6404be125a22398417433f917741a4219bc8abe09870ade880421d691d6e8eba46f581be01bee070106f78387931a422d808c40f4b43280335d09f48dda434c86c08200a9910126e88ff44450222c105c89aa0217010b04eb410050bd8892e023082c1d105c8aba43080227c09c209aa13b50a2a07a5a11883a7288e611ff04014453a1151112e089a3f4707a452d322c7c4c2a900843ad23add1bd606f8038081c201bde261c45c503d5d0b240f5a4453a1130df341209120c84014453a11510858083e105d25ea424e014c04be4233a12fda34bc1afe26040248244810e1886f806f581c280e0205844ae3205c445b011881e968a2a032804fa8515019380a4c13e219bc8d7606ef8408119ce888e067f895382220229e17140f5742c8895951a5e0d7612a7058188104241d19bca5d545b582e281eae859112b2a34bc0d4406a906bb0377c091299474a302339d0a6c0a6e063f82e6d0b24241d19bca5c412e28122509221120437c01c28120c88b60673a377d1a5e0d7f0817a5a389808cde92df83d2d4b80846240b91cfc224109074515019380a4c04f846bfa1b011a5e06990354836180dd40dda0244a335d0cd08491089021be00e14048242348969d14bc141a16dc32ee4a34253512be25a087a5a28a8149627be120e8cde52cd012410922252009130cde43862386d1bd606f80380896191a5e06a206bb0377c328e8a6e0673a82654a100f4b4817a2dad24f4111022a410051b9c06ec0322218e8165c045452ab08171107c417a0a602564024821c311c368deb037c01c040e100def129501005165c04544453a2238089809ca4417235d9107c0d2f048321bb12ab495391a5e0dce0376019110c740b2e12ab08ce840b8a526424c0381d37d62f5a16d60b7f05c502e184a9e0cd743281f4085151f40866f2337d1aec0ddf08102272d111c0c6f0673a2cb819fe08a74380a381d1bd606fa073501ce00eb40748067f22ee80b1c85e945d30aef880421d691d6e8eba46f581be01bee070106f7838784a4c12420892063a04e52499432241005165c08a7422a21130088020ba0d528d574697834e81b9c0de64135049c0245093f116d6250d480421d691bd607080241211c816dc1eba0b743d5e11360bbb05970229d437a17aa19bc8dce46e7a34bc0d3206a206bb0377c0d801947429b0582027c4934048eea4f20322237391a5e06a206bb0651d14dc927a08028cdf46378226c17760b2e0453a738c0e028e064703a37ac0df006fa072f039a80e70075a075f81c280e90058e458f293110bd28aef45bf82e280ba40cfe4535847444834840e15ad100843ad23add1bd606f80384037bc498e24c448ef0b7f05c501799243c1005090489064238102982f62337d495484c60238892d11bd60e4b0755014450d18061919970708038b01ca411fe899f44fd0a9685eba2d19199e8554231704c6494f0650052504f9924d074e50df00e3703900395813aea49b152d061217df0cde46e725518374414a44d5411c0131c089e04a72276d1c4e86fa0e430bd7469721a711a5e0d3a06cb837380dc40ade4645218185f7c18c834241a441a560a87054582a3c0a92069405e58179122fc2af84836498a0bd88471050fa1439186e332e0800890745eba12c809680efe07a703d2d14540650066ba1bb11bb48d2f034c81aa40d800489445f84fa8376247386edc194066bc289c1974335a08028cdf5216890d9105e2451067f21d691bd6070103840229d08a88947474305ec466fa315c0c580c5a062d81de01e4c0f6703eb03f1c1ffc0feb43f62188013be243903f8a7aa40f80889a0453a276921d81c0608840b064ad4845482f6290c917fe060048390cdf467f21d691bd60701224905ec466fa18040c040c8b067b03bdc1e5607b603ec81f980bf40bfa07f723f6d0c402412044da41a8f5106e88200a229d0e028deb06f501c48105c8470129d04014207020bc13be0c7e11f288ff80f849ea907f32110808a8870146f5839780e700750056b018f811362c7a08028c7e044d0229d0e0287024703237ac1bdc06f8072f039a80e700736074f038bc1d360ad6031b03138134e8b1a441f82118160e2bbe475284410380a1c091bd60dee038901c681c7623d9444d011c44a7426ac12f4137a224086f8038501209129404a402f522a590e928df70e59119c04d3a8f204df4395d0df4381e0c14301e129417aa1ffe0ade46cba36691a5e0d3606a3836d81b7606e80931017680b588b57465d08de82f622b99185e2bae16dc1fa6281a47d61bd48def46f581be00e100746070d8241946642f5a08821152120c914121df0aeb4573230bcdf9413243e5c269a107c23fe0802882e46f521bd94674a38546f5837b8170c09eb038081c104724a34208d107090395023fd142e2a5a107e267e1bd48def46f581be00e020e1b022a2221824848ce9170c0b8a05bf81610fd44337d1bde99b0437c02edc1c360eb70877a7ab0248483dc2004100110d48d06120e8cde428f0349853fc2e9889141c210e148e1746f581be01bee074a03ad03a3c0eb28cba0e628e664733a37ac0df006fa03a501d681d1e0758465d08d6052f8506831904d8831c0bef8378a2a283d621898080285ec44b5025ac0f5884d242e201c591c5e871846f581be00df4075a0747843bd0eb08cc6457e892e08a9086610370400440da21b91a5c8d2f1a7706a909130dea46f7a37ac0df00708070d843bd120c8498092120ae0bd504f11eff2327080105ec42e202f590bd4a0ae431101890603c34b83928206e08f888fa446ba2968483a36f90dc08d2f069b0352c1aac8c260dc42fbe19bc8dbe4370234bc1a6c0dce0378850ac86cc117815548a62152c8729472ba37ac0df41fa6070384548244a488411ae11f20ac4206e173c2d1e0fa4840042b8a15c145f68aaa02b1106d8303030985f7c2f5d0ae2857042aa015845f7c2f5d187e061e17df05941eb5040142f6225a812d6267e0aa422a142b8a8a8926ca365e1a5e1aa6176c11da32321aa60df03a5e19be8dea46f7a37ac0df00ebb075b9a4a872588b090cc4287a176c17a2176c16ca105c84c10a05046a08f90d2f034c8377c1b9e43660df03ade0eb433fa0f308462048328afd216a1c26171605c41e770eb7067f23a3cdd1c383c1c9c0476143f0cbf19fd07060725811d8287410050bd8896a04b709fe8200a17b11ffe0a97054f02a7c0aa00c0603b701e200f540f9a03e701f890fc80fca07e703f3c0822082605fb02fec41b00f3a4333229488538cde82c9031980aa4656e1bd68a72098c275a19bc8701038b225f8235081b82b8a470447d4236808bc42fa1a4c0a2e02660279844f08694080421d691d6c8deb06f701c040e62073903a88229d44f609df0227031f80c7c20fd02c621f710bc8840218740620057387dc85eba337944b80f7744ef088ad18740620061f030ec0fb88bef4573a36f90dc08e66439a234bc1a6c06f806fb81ae00de20e06038c81151134e843e411505320263089510a540a96472ba1be81c0e83be44940a964394a395d1bd606fa03860381c0920889a114f2240444d0229d0e028e0646f581be00e340e3e071791a4863f01241446c870c5072237ac0b7c0716074d031384d3412410e188e1a46f5837b80e2c0e0e03930267d08ec09f70a1d0907466fa31f81eeea0fd03ee2840116d605c102df0839524600fbe50e78861d0e188e1a4387238791bd60dee037d037dc0dfc07010382038e81c8e0729073581d180e9c0ebb039c81d440e380eba0453a11511356088e02c2087c9172e05e2024d016310c7c8d1e033a02a590a48052910d9a8681090804a8348f0cdf42f4a2eb817740cfe467f82958152c852e10f1a2218097808cf04df21a1828143ffc43a48578044381601119e062e08bd04db40a049d3a44b78327819ae998d46eda6fc4c64c3eed088c8491427f0cdf424e0122814cc218b4292014a414ac21b310de237b81bfc0eb610dc033f9088c05de0df684548df58e07838103a38114e894b0bd30c7e039b03a78fd5411512b52160608008b9710c9a86810af00ddf46f3286751a5e0d3a020c034ec0d400d570437221fd2442084b045d08f6866f2339d0c648592120e8ddf46f3234bc1a7406ac06ab81225244208ba092d05d64743a3a291bdc06fa038101c00088c1152152c8e57437d0381c8924337d18fc04904248814a842c48deb038081ca40e8c074e075d8229d08a88a9644470221c0934088602970299c1f7685e945d70319842c60cfe475b237b80e720751031f084d9149e05cc064d9a96867fa13f866fa31f80e34073803a801d6813562126054b214b814ce0cfe431f033fc174e213643812381d1bdc06fa071d81cd81d3c075e03a4017a5175c0b1b4447085001f76a13f4443012f026f4221c2c0c31f80af00c66063704db41a2c924b0cbca1931094c229d08a8888e0443816311f768bae063304db43a74924b0cbca3278244208d710818cd7866fa31f80e548e574396237b80df40df7074f01d781c0e07490453a1151111c0887024d022181f768c6e02f4a3198175c0bba067f233fc1a2c936d03260492c32f28cd74910814c011ae06ec44a3234bc6ad4419915cc86f81ccd05bc1072a10d0086411f84a069a328433810c43464940d103704904386237ac0e02044e114f0729472ba1cb11bd606fa06fb81c301c0e0749209d1bda1eef0cdf4386238791bd60df7039481d181d740a9642f522958176e33fa13cc83560b24745e229017aa410e20a9423a011c41f7c84904386238791bd60df7039481cc41d5c0eba0804034984178205c45c502e2c413e1f720c647ade0b220abe104c0644847d82b980fb8a09f505982a5937448a1a032a0cda866fa295813f60cfe465f8cda866fa19b919b68d0e068d0cfe869307ca91bd60708024122e2817160b7f03ee23ef90c40816a1a5e0d3606ef81ba019ce863219150dce4697836781b4c0576161d0cdf4453a25391c0e85de037d033f91cae0a56152d096f080f8ce782eb05e9866fa11880a54205c45b582e2816fe07dc47df234980c402070022a21c050e048e0746f5837b80df4075a03880395c20107abe087c088707dda277c18cc059202a9032291b9c8dcf4374234bc0d320d3606cf01b441b340afa456f22af8577424192282419a17ae8cde466fa31f8404c8471024821c311c348e1e46f5837b81bee0701038b01ca41d340760075d0229d08a88c4e080401138087c09a644d3a3ddd130c0a1b050b825bc13bc0a9642920295819fc8bba0348231bc3666863203180339d0de086f1434c834d81b9606e005f7a32dced7c31f83e7408a7422a222381136044e024823ddd0e188e1e44ef037ac1bee06fe038401c580e520e9a075d023fd189c100804d32269d130c096f025e027e809fc0446454b214b814ce1ba24ae2a33fc0c5c1ffd04e7a499432143379323e8ce7464f015500c128ddf46978dc682f62337d3f5085c802e482e581dd40f1e07af83e9c1f7e07f903fd03fd809180676033c81fa91fce8f8f4693018800a3209e60fe7223980990044c0453a1c051c0c8deb037c037e80e940e2f0f940267d12fc301e08028c7e0e9ca1be01bfe0e06073701ce81d3e07520453a1151089c07be44ef07ec8105c8dea437b237ac1bdc0716072d0397c3f5e119c056b018f82c6420bc08841ea91fbd0c7e025e025f8088c8aba031b058086fb874c86931fa18e71882e8200a37a80e18082e422004908200a17b119be85190fc0219240c940c97033e03e5d13cc1f860e9ca1be01c0c0e1b022a2229d113604904220024b80a54082e4280237a91bd6391e11cc044c02640229d0a209ce40e030cdf4fa0228ec0a420522052303b5c1e160f4f07cd81f6819dc067a07cfa3e991f0e862004f307d90114e87014703237ac0df00e4b0e9ca23980990143a0802844c0227074e50f7486f804ef0381808a89f4b46f707d1511f61f4e0417237a91bd60e470753027f90a00897e0cb1082f022107aa43e8c10050dec07240417220fc107c27fa0e4c0eab02872287d0992332e3e2288e60f99011303e4084514380a38191bd606f8038601c2811fe84623e53044c04f307c98f96c1130453c30b82884229d0e028deb0386040e8a55c265c0ad410c2125c08ff438521be01c0c09e6114f09e602640229d0e028deb06fd01c881c960eaa0218227a80a1c851042b50299c665c10050bd89d7b431007a801e0e0f9607a581f100ed20f8e43e503e1813cc1ed94f720229d089c07b844ef07b9c105c8dea46f7a738d1bd606f804970221809320708038a01c580e520eb7047fa4020152c8a1704cfa26990c18130a105e04420f5487c68200a1c051c0c8deb037c037a80e18070a041721100107c7aae080284544380a1c091c0e8deb06f701be81bd4070c038901d680e200e5703a4020b920101ec402482299808e252a219be84610f5ea24d8174e0a9645338cfe866fa24dd0bd28a5a224304c102ae0847866fa33fc19360a4f067f21a1117740b970bd30a96449ba299c174e33fa11fe847109210c6602c901548191499f74374215881a6c0d9a15bd09e60e9ca1be01c0c0e1b072b01d101d1e0e9f075b83af8114e84544447010f83d0c8c4f03bc03f1c1136044e024821f01110e09de0f3d87f18804079ac3cd81e70076783dfc113609df02482221c1ef48c6602c90154819148dce46e7a34bc0d320d9e036882bb857d422680a64049042950a9682270f7685eba138813bc10480f09879343cc08fc605ef1e4b836ca34d8369433793cba8ce63bdf0907466f2792d3bde851e02900226c0c600490426d2221c0d7287d0434c816481b9e322a17ae8beb3c09100c4200a2f5d0bd88cdf44438110008c4052a024d020b9152c85e946f5237d914ce0bae06f5837dc19fc8708038b01d303bc288ff43260195808d20a170603a267d0c22096f0f0f02fbd1b7c8d2f035c01bb019ae85380ee7a241d19bc85202013040045eba2a680a9c07de47dd216b118cc059206db264646454100117ae84b204b38226c09208887029503d69152c8c66029701365214692640d710bd7466f21918191c0671077b0333d113606ec46ed212411a5e06990443836780da207f24577031980b24055215f50bd7466f276b83b9e8628062b0722d1b9c8dcf469781a64323886b9029b04da8200a17b118fc0a56054b2299809208887022001268105c8d1646f5231b91bd6097e030501c584d3c100517ae85ec466f276d119fe0a56054b22998092084400231020b91bd48df646f5837dc0e10071603a6023fd142e099f44bf0301d0c22191d17df0cdf467f2299c152c852a201905611857040145eba17b117b60604064f015503b2404904533011c412960a9642f4a29580bac84420417237a91bec8deb06fb81c200e2c074c047fa301d13f44672080285ec466f2337d0880052a041722a591bd48df64533837ac1bee0cfe438b01d3019fe0c0748ce225bc0c60060949718dc68200a17b119be8fda07eb83e781eae0fb707c5a1fb013cc1d39437c038181c360e56075b8229d08a89008044d81138087c049043de2221c088004620295027780fd0882e454b231981bd48df64533837ac1bee0cfe438401c581c8e074c067f823fd142e050904cfa26990a00896f04bf030e80c980c074308874e91556198d4304a14e00dc889b6469b06ba8d910bd78200a17b118fc0def0385038bc1c940e9b0417212f8118e09a748ce0267d11fe8c4e428503058280c337d0b9005c903f003e3d179e85190878902f8200a116008b2048044f301c290df00e0608a90c661915056215bf05ec4e85073ed17fe077a03ca01fc50f448feb4e7722798c604337d0b900b96077583c7c0fc00f3f47ef23f9d1f1e8580451782dfc1cdc86f8205f1cef0e7b03d1c0ec8077e396f1cf44e73876a8e64a3cb81fcc9cd81fdd0a3721d50fcf397b05ec45ff818000fe28feb423a02798e6ac3be839741dd20e108deb1c970dea46f7a37ac0df00701201d0401481401209133e8708425f10b4823a02798318018ab2b77040142f6225a80f020f5e43d801e6113cc0a3705bf840a04cfc1005397a1cb7422c011640efc878e43c222ed8145e0b7f08410481879d23ef91f148bb6051782dfce4b4337d13cc1c9b4e4fa6f9820100cfe42e9072901f1c8f3e452b034592b8a0ebb4248237ac14cc047129570b7f03cd2630014ac15c509210cdf4c5f26f980ba433fa0f3c87ee451b82dfc176c047408410482820022f5d19bc8d7606df02fbd214c0c560b9609ce85eba33790c5006290c850bd747ff82f680c081c020e02871d50c0c18c946078335d1bb68d3606d501ba00c84863a05558b26820027150237c86ec46ed2376d0ddc8dde469781a641a6c0d37069d034b80d4406b206bb036ac0db00d8e06b501aa010369947453fa7154131697b644778236c166c0c9e168d04b8099d1c0d44a7818c031041c4b064521ba11a6c0ddb237d1c1c4e10823dd2f148d2f064f0335d1bb68d360374019090c7405ec47ff8367815dc0c9e059d822f819ae998d47c3237691bb6896f051781a641a6c06d106d502c9915f6843e04f3011510e028e0646f581be00e940e2f08ce0c078deea23681aee8b36434c86d6864f03ffc19ae8dda46eda1a641a6c06b906d501ba00c84863a0593262fd15ec136a14fe8d8b46c7234bc1a6c0d7606a706f7423e46ffd17ae86062eed0b1f0c6486ff92f12660e16563e7a0800847c447d26224919c3a5c603c327c097466361596301e2254322a134e919c06258c078593234d86d5417040ab42b9a1c0e85e9437d074883988ae685d311778264025f84cfc10050eb48eb746f581be00e020def022a21108417410010854084f204104004483a2f5d19bc9b90453786e6837688816021c010e408740eef0de1a6f250c0a0c5e33430cde4c8e234bc0dd80cd7434019218ddd864711a5e0dce03760190919ae8c9b323f0cde4bc5234bc1bbe0ce74937129c86238c078910a1aa51aae8d2f069d037380dd80de6066ba2f5d19bc9ba74314121485eba33790c84862924630bba0bd50cdf45330299c09208cfe470f237dc75d437ac3ad4100117ae896604b383b28101e14824910a18e821ac1aaa08008bd74dc4a1010101e0bdf05f31ab185eba337936bc1b6a0dba86d5d0c520c5605ed817c00c849b0346e721ba11a5e0d3606a7011f111f488b735c304004483a10e408740eef04030101833ea1ab1431c84634a28c1001120e8bd7466f218a036ae8439021d02018080c19f50a299ab1820022f5d0a980405020402f780be46902120e9230023e223e9367888b7022e01248124c19f50d81a18e4368c99f84697833791bbe50ae26e4864246978373d0dd08699069b01ac423320977366b0cde4d8da6c7836601a470673a326cd6d436f8214c09b64321241c435cc1001120e8bd74527855ac26da130d0244a66cc11ac08d7040da20ec3340191f05f7a1909323236fa135c0cde4d23942b8d8126c48348e1b14469786b8518bc5a6e19bc86ec242b040045eba33791a0c169b469781bb019ae86050c8f811783606940d0a28a213c40dc6b3cd1941001120e8bd74d76255ac0912846a046b0235c35e48d2f069706b8510368bda041d99a9866f21bb026e40cd6466ba1a04cce43379348e0ce74d6d2326835c28d2f06c584dc814fe853032f309074354835d81b7c04894853014c09a4c335d0dd88dda46eda34bc0d320d36035481bd01b1c146514ff040045eba3379101e04080d5ea18a00c52064246e721ba11a5e0d360375035381bb6047c4c448cd685eba2fbd24600dbe46dfa11f11a5e0699046d011b00dd80dd63111040045eba6a350a981aa4420022f5d08140eef05f7a48c01b7c98c411f5040045eba68c912cc096707b3069a919bc88ba0c8c023e919ae8d4b46979479866f2335d0dd88dda469781a641bbe06f403420ce782002241d17ae9a4042590259812ce0eca07b3069a934dc1a7c46978352c0d7008fa42491009866f2377c19ce8c9b066ba22e8c8c4391d0e488deb06f701c300eb4072a084394fa8483a3379124c052825cb09074d2e0335d0dd88dde4697834e80d520d7603540122508f88530024f09ca866f2326c3492853609718241d19bc8d4b023e2339d0de08de6434c834e81aee0d5704e521278244c345867f4337919ce890746efa37991a5e0d3a06c58355cd0fc100117ae8cde4d19a20581dde0bef46df21b811a5e0d36037601bc493ec68a008008bd7466f2206d1a5c91f54697818a00c520dce0c85040045eba33790a9c0fc60d0d26881193667e6193668760912853014ff09074d030cde86330b268483a337919ae86ec46ed2376d32308d2f034c834d80d520ddf036c03638117404894298029fd19ce958a19bd169b46978352c0dd8047c466b2339d1bcc8d3a06ab8122511ac08d7333912e306a591f982002433440dc2f5d17b40bdb02f702f7817be18e008f4847d408f888fa4ce08677511b4046c0cd9a667c19ae86ec46ed234bc0d320ddf037a121382002241d10369983021c021d8193c0cde47ff8335d0dd88dda46eda34bc0d320d3606df0377c0da20daa0374042c919ce8c5e0321218e8164c85cc15f70bd747ff8303c0c0c18c9466ba376d1a6c0daa0374019090c740aab02aa0b2682002101808d465e61bd48def46f581be00e8c0eb720f90a4a09f111e9023e223e9116e1979446b0235c0c60668226ce335e332c8c9a0cc80335919bc8ce7465da1bc10d32375a0acc2b9a08008cd74cc6a377910740d3a329906ec46978377c9374335d0c128dda434c8dc787ff82cb80b2c3f5a1ffe077042cd07768483a652832fe848832611975422f0100130ec206e114e95e10e7109074925848982c90317ccadc1001120e9959040da65b5121c04a808f488fa8483a3379237c86ec46ef234bc1a7406a20359035d80d9206a8047d223dd0a7404a90ca821480979c15c52252322a1a5c8698469781a641a960d97037601b28325023de1bbc9944469d029bc0d5023ea0d321b460b2212624894857184e52272d0c74112a1bb686ee46ef234d81a6e0d3a0374035a81b3606a8093102b7d11ee844a02b22408130fc08db04c5a12e08c341001120e91f50925847a424c08438021d1926856fa472066b45e2c19bc8ddf093704a74673c647c28a249ee19bc90a6486a0ce786bb036f8214c273a1a5e373a0dd88dde4697834e80d5206a831a9040045eba63fd107618c34697834b81aec0dbe040da429817de898a0c818634c9f1c241d19bc8a3e029009cb8483a337931c4851e051f01480090a090e0b8aa5dd91a5e06a006a581ac01ace06b806cb837380dd808f749310335919ae9738431c831fc312c057045ab10c28961218e4c6b41001120e8817045581158121e0792079513ee869781aa4910c48782456122111f508ef0c6121bb11bb68d2f069b01aa4279806e809c2064285eba303c0c0c0cd748c60c8a869781bb0167e335e2fc25b4e14cc6276193c621a080290ef437c037bc105c8442022a21c051c0e8deb037d01d680e9043b61bdc383a0df041ce114e8454444d9266827e05108200a221c088415254533012410e188e1b46f581be00e020def0453a11304174122811d6549617ae856e06078429832242aa840dc2f5d17de8dbe46dfa34bc0d320d4b03760375819ac8cd7459f823dd08d8621e1976335a11b432ee19ae8dda434c81b602d041aa11a740dde237d0c9e0c130400465d02d5808f888f74537820e8224a40822f1634ba17ae98604219047e11a5c8698434e234bc0d320d3a06e701bb01a8c0d7703710498819ac844a05f7a42980c28139a17ae98294b84229bc14bc18410c04a1a641b7e0bef48530612c15be8c27061502afc19ac86ec469781a881aec51821b2e8d9b4697834dc1a8e0d4f0377011f119ac8cb711bf040045eba60c415be8d9746cda34bc1a6e0d7606df0353c17de90a6023e22628109e139a08008bd745630215817de847c46df234bc6a5c100130028a6f052f06061303c8dbe46978352c1b2e123208f90bd745f7a4298158c064248948adf85eba60250d320dbf05f7a429826e48642469781ba11a8e0d3606a7036681bb660160d4806a603660376808f88adf466b22d5846fc100117ae971546978352c1ace0d9706e701bb026e40adf49310335917de8dbf437121a641a740d4606b3035dc0d38173b08612112810368cba05ab0272911ee898b441d04ce82002241d17ae8cde428f028f8147e0520076b03c281e9c07cc07d581f60090a090e03dca5d742eec17b50b8aa34bc1a960d9706e701bb026e41262066b22fbd1b7e86e2434c834e81aee06ca034e047e015be973b02b222d581036845e11ef0bd745ed05e242f5a843408fc254a469744380703410012f1811be4376237691bb686ee46ef234bc0d320d36069b834e81a5c06a2035901b241b8e06e806cd81aa010369262056fa11280ac889ca464f01825107404b8047ba236c4c5c35d91a5e06ec237d04320bbda35d90d788d2f069b0365c0dd806c406eb82b7d19ac8562086e0cbb8b9d82b7d1b368d37037711be82aa0100117ae971546978352c1b9c06ec09b90322919ae8bef42b7036fd0dc48699069d035dc0d380aaa040da2cfc11ee884f021509ca8200218c02e109715469781a801a9606b006b381ae01b2e0dce03760498819ac8cd74b9c218e4214c8c7f06dfa1b890d320d3a06bb81b280d3811f802b825cec10368564441d82d5847bc1001085208571395040045eba19110adc172b05f7a49ed1b7e869906a3035dc089484281397040045eba32dc0cb8061404cd8272d1aee86bc434c834d80d300d4a0b8ca100810fe10094328097782002206d11be083b11ef0bd74351035d81b7c0bef4853027391396898a030a0112919ac918c24c50bd74b7a234bc1a5c0d7606df047e02df00bef485302b7d13968d9b430a034dc0ddc335a17ae8bef4853030a84e5c100117ae8d9706e701bb024c40cd6466ba18142dba8c2705f7a36fd0dc48699069d035180d3811f802b8a31fc24f6842908950adf456f210c823f08c7f034c21a641a8c0d77022509ce820022f5d1ffe14ee454b815301534054e05f703b6c1dbc0f0f03c483d581f360fbf03f0a3f181f8e0fcb03f30101408100bde02f903dd9096016054b2d859782d3486320b4da34bc1b160d9706d781b7015be89e60b53829fd095204792bc10907466f214b814bc0ce74378237990d320d3a0a972355c0922122625c4337a120e8cde47ff859a019ce9678469781aa41b6c0dbb037504884091284910b3d829fd0a5c0a5e04e3019090dd089e6069b036681bb60ade466b21644197685da0a9685ac86c7234d81bb6462a0d4006b0035c0362c1b2e0dce037602b7d0c848cd74435827180c9c0a7f44bb812a4931c377d1bcc8d2f069d0362c1b9c0d57032124884138c29fe120e956b052704898483a1270090804a80298058750a480a4f04d7033791ffe0ce746efa1bc11a5e069906cb837380dd80d5b036f0562515be926203212335d116c047804e3813d8128c87c444f302eb80bb0851a059d016a02c48962a46f581c300920888705d301151126e870246f70710838081d040e8c045445c782bfc5e7c577d2b960694053381241152c90f30e190cde453fa362d0d8c8d8e469781a641a6c0ddf035081ac40d720d9a06ed821fc15be8cd744358581c136c897743270ce78a158cde8af20490866f256690c5c15b2424e012a00a6015f6053fa362d0d8c8d2f034c8377c0db056b619bc852406830339d1bbe86f0469781a641b2e0d770ac4a2b79116c0c7f0ae582739092089e6044701c31114e8deb0e030b9e0b430cdf452501f112b9604904386238792b8a8deb06fb81d040e8c0eba0804033f90ba40cae02f4a2f59176c2e3e110e0ba6049ba2c1d0e2286fa1cdf0cdf4386238791bd60df7075d83ae820100cfe42e90d16822a21c050e048deb06f701c300e6c049045d30b07866f256a10d3206d803780339d19bc8680034105a0887d870286a3035981aee06cc06e782b7d15bc92620435831fc0894146044e7229784c5c56590a7404a90a951221866f2552d0a6c156b0ab7256082b128699036c01bc019ce8681068385a08353037581bb408f6466b2235811ae32ee19bc957d434c81bc0149e339e19bc86cc06ed02b7d19ae886b0340813d819ce8ddf469781a800d6006b804bb94858483a5589124c122619bc86a946aba34bc1a7406ec06f30335d0d02339e2aa4869906a301a981acc0d7706e78376811f488f649310335910d6044a04e5214144c5c241d0d5406d80244a24ac2d0c19092318335e19bc9542053fa362d1b1c8d2f069b0377c1bb649f619bc852e0298029782a0889e60a87054602a5884910a9721a640d620d7b036001bc012ee84f40673a193827cc53e508d25496120e84894354a34bc0d4006b8043f84da8200a52ad1bd60701022a2229d0884089b022601241105c8e1b437c0def8a89a1a640d9814f9423c0adf8483a1aa80d620489422e0977843582b7d1b3486ce469b034e80dd00d6b0321213904cdc337929de869906ed0335d19360ce746efa34bc0d70136220102a5a1ffe0db7036f0373c1bac0dda0931033590bb405ac197706b909b1040045eba33791ffe145c42590259812ce0eca03b303bf80f0007a447a783d7c0f628f6607b581010101e04b00a3b0335d299814d42463121419bd0ddf4378234bc0d320dce06a3035dc24c45182120e8cde431d051e91a5e06a006a581ae01b1609e60a41052450d000ce74378237990d320d3a06bb8355c294c0a7f4804a14b8087c087f422a2124409240701447b237ac08d2070c0389012411776089b129d09074292014d8149c10204244a22380938049e0453a23d90e028702445b037ac1bdc070c038801241110e0ba6126f0907466f213610a6c06810a428339d11ec86f0434c835181aee51e2120e8926043f84d98537812a0244286aa434c835181aee044a20410cde46ef9231881021278225433790dd88dda46eda34bc0d320d3603548377c0d720d8e09108339d0c641466429b04d885278a7f8483a14c00a6c0489449386848483a1399139684a0089504004483a4d8828888439021d03b3d1dec12af431c8511417ae8cde466b2335d0c2804e646bb235dd1a5e069909b921bc090a450c866f41001120e8cde49fea10c8280a13484a06847e111560456024301e0924600639047b229bc285486ec46eda34bc1a6c0ddf0374019090c64339e17ae8fff066b2335d196e06140613850611a5e06a206bb036781b4c0dbb04e7a15d80bb2122c08950cde46e704dc924c406800673a1bc10d320d4606bb811284e7c33791a5c869a4697834d80dd813724378921585eba33790c8c0f2a066ba47e10dd88d2f1a5d0bd7466f24f8027ea1348432303ca827d2335e0800890745eba17c427da88ab03c1248c047bc2f5d27c68612066b21bb11bbc8d2f069d01aa40d504f86243c122b0910847c82002241d17ae845609dc84d21273893cc46978352c1b2e06ec066b2335d0c240c27090f02b7d24420b3f11f50cde469701aa41bbe122109c2048ac11f492154483a33791bb68d3606c7022e80912893e053fa3418673c100117ae8cde4323017c40f828cd743762376d0ddc8dde4697834d81a6e0d3a069701aa40d9206e806cd81aa024421262047d222e8210888d70235015909174241d19bc934849b6a4dc91a5e0d2e03548488427080642491581ba10dd288fa469b034dc1bb60d8f045d0335d09128681049f0a7f82002241d17ae8c260309033590ddc8dde469b834e81b3606a8056fa23e9107608ba040da11a8244c2f5d1b9c06ec03212184866b42f5d19bc936403212184819ac8ce74376234bc6efc337925c6373a120e8bd7466f218a00c520c56077781e481efe864246e721ba11a5e0d36069701aa41aec0d4e08fc0488408f888fa445d01225127c049e139d0cde495783b3c0f0412c2498e0335d0dd88ddb4377237791a5e0d36069b834e81a5c06a9036481b981bbe06e806cd81aa023f01221023e223e926528ce7463b2164483bc1001120e8bd74321219110c0c0591056fa21580ac8881b446b822dc244c100117ae8cde464d01814181e06080986847e0260e9309040da215815be92e31b2f0cde434d234d80de2339e0800840225fd0cde4971833791a96047c4910a355d19ce8d3a1bcd0cde497084ba025e68d2f06cb81bb00ae28adf466b2164496ac241d0d5206c9091081225127c08d7053fa36391a6c0d9a24750cde4254822dc11f48d4b46978377c673c14e819bc92cf0321232290b2212d046978365c0dd80adf466b22d580ac88ce7436521a6437841b9863b410011b9c8dcf4374234bc0d320d36035b01ae41a9c04d4047d220dc26cc1001120e8bd745f7a36f90dc086e24697834d81a740d4b06ab01a70244211f8023e223e9117412340913124b0918047d40800890745eba337924f81297421c010e819ce929e05f7a36f91a5e06ec2315126e062f0335d1bb48699035c8293c26d41001120e8bd7466f24981115604560457823dd24fe8d2f06df02fbd19ce8c9a066ba37691bb68699069b01b600dd0107742b70b46866f21bb02462335e24da2f5e17ae89ce46bb235dd1a5e069906e701bb01b7e0642466ba18145f7c2c582c0c477866f4377d0de28d2f069b01bb00dc046fe0e021152110e12421b9c8d2f1aed087f136d063a02c8864482002241d17ae922108fc011f111f49236469781b241b7c0ddf05f7a49311bb486ee434c834dc0de80d9b248111df19bd0bd7466f21aa51aac8d574697834d81a7406ec0370037988f04484c091288d702350206d10760571456fa16442b2432785f7c1001241a846a022f081b842b0adf864d8ce788f4a18e4915c206d10762b7e0b22161a19bc8d4b46a721aa11a5e0d36069d0377c0dd00dde242d09074254812a0244c33790d528d574697834e81b9c06ec06f30190919ae868019cf0907466f22498124e0ce7464d1112820022f5d1a960d9703760335919ae91fd469b036580dc00bef4607815c515be85912393090746ab01225095208ba11f504004219010d040dc2f5d19bc8d2e434d21a711a5e0d36069d01bb00de206e223c111de17df0bd7466f2352d0d508d2f069d036f81bbe0dde05f7a335d1934339e120e8bd746a581bb008f88cd742548327809128bef46ab234d8370417b121a08c7723130d2f069b036f81bbe06e82165085605ab056482f6215a80860861a163d05ec460d91bd86a7a34dc6cdc2fbd193c335e183c345a0bd88a9648db231e8163c861c13b7040142f62337d180e91aa067f246550a58055c04d5020b9085c275a08028c7b058f21a4110bc05b115ad099f44eb226dc4d54326c342413040980296e0c6804c0137f05ec44d3a18604cfc10010d3406b4085b881b866fa17480d122c1e1454079a425f013184cfc34bc6df419092246376e196e2fbe1936335e186c1a420aa82fbe117c2d1e0b78086b066b213391ad48d370ddd117c1bb50d2f0dd906ec46978d86834c86d886170511866fa31f8868c31a868b4381d222086fa02e901d205eb4100522ba8ba60877a2f590df00e8e43a4237bc0e140dee037d01c401c0e09374230820b908a2842c090506f8070d849088a8842080bd4848243a321d211bd606fa03860381c0920894708a30cdf48a3012410e188e1e46f5837dc0e8c0eba05eb21748890c252c129404514241238190df01c2a0bd88c2e030b0690866fa1c311c3c8deb06fb81ca40e8c0eba054b22f590bd485d221f504a6087ca2a590ba4072c45eb237dc3a4c15c10dd08d361b350bef462f8c8a8267098b844d88a7869b06e88837849085dd0cfe866fa386c1cac0e8f075b843bd092085ea425301778152c868a19fd06f8072b0a96862f068488820a96866fa1c051c0e8deb037d01c300eb407480248233f90bbc17aa0df0381a14d433fa080285ec454f015401f768ba605eb2435c2c0c37b839b4347c67f4337d0bbc04a6067f22a590eb48deb0e5306f81cad06f81d1f05de19fd0e8f075b840205eb437ac71f4252c248410050bd8896a076701e040f5207b004f304199133e86f81c5f0907424a024a83424100110ae08560a0d0cde48538c8a885b0736834c835dc4e5c1b811a6c1bc61bd61d1a0d0c18da17740c77163d0cff19fd0bd7466f234b9213e8d2f0314018a481ac2eec58f417b10c140c1a0cdd0bd745f7a159120ea36fe08009005120f107b19b705790aed0400420503bd88594261c4cdc37b8747437b8392437ac1bd420ba17ae8cde4856218a4214c907719cf0bd7466f232190c88862803490ce785eba33790c52424208008bd744b30259c4e542f5d19bc8d2e434d21a711a5e0d36069d037380de206e20673a1a4820ee0644431c8bef8483a1f58244c2eec24842ed82f5417a917ac8bbb05d304908256012b824841c302484241d20f0337a0e10870a46f581be00eb40e8f080405ea82f623128188c301e0ce412260d240c5e191506990d950464105d0e06081b0454834c8dcf8224081b86f5870c85f7a206d0dc48d3a0d390421134f049817ad0b2e20b306f8075b8402082cc10050e140e2f082f224190842267e08028def0385020b911cc120a1c0c0e1b0747904e8817a1be01c0c0e1b074783adc20100b2e022a2229d0bd48bd644a581268248414a40978101d437c0386c1c6e071e072b03adc13561008026f22a59110c0a660921082e4384237ac6f54221c807c3738643418304cfc14580c42133a0a4c0a2614ff040146f781c280904890644730231c41741c590e308deb037d01c301c2c04904238848284ef09ca83190293c4db410050bd88def0717839281d2e099f44d3a1860180e8c1602812231c099020ba1c0c0e1b0453a226c24841241112c20ba13be26be2008337e08a084e809bd10021037069406958cfe834d234d81aac1226

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21589 25684 == pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21589 25684 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 126, 136, 145, 155, 169, 183, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b68 b72 b77 b84 b91 b96 b103
