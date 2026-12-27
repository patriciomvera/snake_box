import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 955748349207967563039883952259))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776547054372307076)))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081))) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346057) (leaf 48929945329673)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 55528894341157) (leaf 88253503491431971867082756))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898317) (leaf 59927477723179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (leaf 130303739125901)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412517))) (.fork (leaf 64324987412501) (.fork (leaf 64325255864341) (leaf 64325524299797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 67624059232283)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953)))) (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57730333810761) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 51132727140421) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088))) (.fork (leaf 140244250521373594172850320) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307415701) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254343))) (.fork (leaf 65426781003799) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 68725718556749) (leaf 51132995575837)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144474900589715786290544798)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 147498100659037338227769512) (.fork (leaf 67627280851043) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442033838))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129722695761)) (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905641238713)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4342047) (.fork (leaf 4227361) (leaf 4292897)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (leaf 4325687)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4309351) (.fork (leaf 4227433) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))))) (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4424073)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1532043))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 98965710602256) (leaf 100065222246416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 1794067) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 16643981331) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 10201030680) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1532067) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 112161729380396)) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 136351522422836) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214755382)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 13691150412) (.fork (leaf 136353133035596) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15033327712)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3c6c0edc0f462af6a16680f1c0749076f01ea40f4a0f5703d603ffc0f5487a403a403d1cabe6565a454f957b90b4c05a90783a3d58acba8f5a0290541583d423d3d9a2f473aaca8543543f521e3116ac53921ffd04d5026b026b8148c0a47051b814780a4007a645ab016a00b4a0ebb47ab03d681eb68f3f43d0297fc1e0e87a847a7a1290646810082b07157e87540163746df21b850da406d6037483858ac489d3e46b5a53e9a4a60cd703d0a34381a4e0509052f21450abe81e8a11f488fb5c46a58bc0d8a86c84335033781a340d26067b0c335a39a07a1426c8142414bc9633028a024390f44890fabed56021c46a58bc876e1a26436321b2119ae0cde0342833d86d96256e3a7c8d6b4a7d3494c19ae177246870349eafa4213c29f830cd4e9f383b8483a18b2685c18b27c9416b016ae55ee07e7845968e7526247adc1d201eae07a903c703b781ffe07aa475da12900e920f4703d203d68a86a84d5026b026b8148c0a37028f014800f4a07ac2ae881e99a256d2ca2ae336cca4c4957251eb68a5a0527014a413fc55bc3e49498907ada19a267bc1e90a89c84f6052b814b014b40a4e029481e381dbc0749075da1ea445a08f5707a381e94ab608a9f07ad150d109ad41b20f4cc98907ab03d6d13f404fe07ad150d109ac09ae05230291c146e051e03d121e851e7e87a0648722cec8cb887a86aa535578ab1c87384eac21b480aec0af602260226c9d008620aac90aef2ac321ba50da40e462ac3955c82e1411302e14100111f6d57a422601118111c044a1b952206d121c8e47440f1eda8200223edaae44820421d021dc1036cf42121d0b86432422bd811364e80461f01880190c065042dc955910da40e4e2a2b16e78200237980df20e5b278d0fd461f7c19210da28da6436a236b9221c86d206d3836a81b5e057602260226c1cd60740039d01ca89d008c87061f4e199d6305b3915de0f4e641c954c90da286d44369036a81b7c0dda0723037589276494c6495833dd2980066a273cb39fc9ccc05509ced0400447d35350aa368aae0a60235a90d6c8d6f43350336819bc0678067d019b80810882e04678206d08e884590483a110aa3fc1921a9f655044643830f80ca085b92a858227d1b7c86e04369036a81c9c0e7f073743af847da10e810ee384e448721b481c8c8a66080088fb670c210e810ee081b4487216e811bf1d7a080086e94375237590da40da706d5036f80dc4070c038e039ac0e780dfa072f81d000e50089f421d126041036d4d946439381522fc86694336219a819b40d7e06cb0cfa567ae3e8e915f064861d79522d0ca0a90d150d0400422001118111c0897040db51fca96054c1047da243908c25455642c2124517ec0ddf5b20236bc73f423e90dd286d2037c8132517ec485845b51514908fc33044335019a40810917e04679313c60bc100111f68b8643242209c12be04152a4d2321c8b8a8bcf2a4e024390dd286ea43690369c0e38074019f23616995fb3428248c23ed0c90d48b0487212451bb48ddb437721b481b4e0daa0727039fc0e6c0e3ba90106484374a1ba91bac86d206d3836a80e380e6b03a001ca067c9386611f48b864647a1921155c05520a60235a91ad686b646b7a19a819ae0cda066f019e00ce00d4e067d036580cdc0aea420422da8119e15c8423a210791b540459025901ca0120e8b6f03262194490b08b7f43282257c90868606174f090f242c22da80880342c44678119883ad50ed09ac09ae03c703d5c0f520fff03d523b780e92543d64c483d6d0cd00f47075da3d6a7ba41e991eb541b60f1c0f5707ad03b7845a0874903d483c6c0f58074807ab03d1ca7388a9f03b71505c0f48539464c4853010bdc06b64f92033681b2c148203d283d6d0cd00aef29d9a3c1d0b18094702d61360e886c11c80f48539464c4817b8298085f105ef835a91ad686b646b7235bd0cd40cd7066d0336c19bc0678068f01a641a7c06c2033801a041a1c0d2706ad833e81b2c068e0337046742904117e03d283d6d0cd053bd263414f010b340556059f819218f3607a869d9a3aed8cb88a4e04fd013f89ad407a243d0b0e913ab00daa0394039b8a7a005256880228780ca207a0432830ebd0b7223201cff08fa4647a19210a34050402828241d0c988466032d011d10ca084dc061f02779189e19126cbe4f90190bd3b3827b028d813de53b3459d94ec81e9e85a92886a15da6c854e7c3d442bbc11f4b1ff1889b4e9408b404b602042241d0a900558420f22c18a64423e96226845a02042241d088275560b4c4d0629be510d83b701e940f4c87a428cb949215d9852c81eb7074929c88ebb833252c8a9aba1988198c0664029101490290486c94365236590cd40cd7066d019e01a7c0d7e06a701ad00cd806b6076f537b82bb4739a9b8a3c6c75be859a116823d6d0e90076e07a381ea67bd48b4109480f1b03a402e19a6ce85d203bf01fa1a2a63feea6c4536469085226a8a8a1f86913c1dd00eec077c03c001e091dde8b56057b94b28a58451177855076e076f03d5c0f5253412998a13d81e3622d043a414d14a44cc9892919a16680f4a0f4707ad5072854f94d08a46e3d6e0c734b2e0aec0748078d88b4115ee0af6299a32624a466859a03d283d391eb54b961f8e9065083651a2a99783c6e991c3ffc08080e9a03a701d551d5c531b431c92624a5904b006965074483b714c801eaf4c7e0c734b42a5f8076e03c703d1c45a084a403d283d680e9007a4298203c6ca39cd1bc298023d6d0cd014eb298594b947a744438a6108472a1974f14452b94bf897693a0e153e530043cf22d5a8855489d0b3548d614ae0a4e9e9b0fff02bb01d20a5e6880e076d81dd01df48af7a5af078e07ff94b911e4e0f9703e603e990fac5235457b82bd80b340f9b47cf241b28dbc8b4109480af7078d94b780f4948d60b3407a407ada19a00f4a0f5a26b507a6840781dd80f00078268dda19a00b35366a0f48498907ab81e991dbc52c8a4910b57042f512b8239027d80f520f56078d94b011684169487a144ae0e900f5a23cd8323d0c908f4703d321e941d76a5ff287e216680b5005a5291c349711e9e87a845ef017c0a0a80d6a46b5a1ad91adc94fc43d1219a819ae0cda066d8213c19ce0678034201a281a3c069906ab01b141b340d0e0346033e80d100d96034711d18233a526a0bb901e85a4fe07a04a85825e80a283234080407621140c0509050b03cfd92081942191ed26d025e042240c988c2e063f349c863fc845a02d8023ad0b1c16120a340a0f04cb2416908825492a4d6851aa483525b0a4b52564d16a23e9191ed05527d4a1468143c0510050f825e80c9889074617d00e8e9f52388647ac7f90a24064c46173c32845b0186862720d6a435b235b90cd40cda066d81a101a3c06c506cb01a3a1c7c1d241dbc0f5a07ab81e9045a087a5a47308fa4647a14950a0c0a0e0483a193116dd205a8eaf43f613ed487e1eb407a5a32f5232454f9473916841d200edc078e291323d681dbc07a507ab83ffc1eb6d1970f5507a5a1fb0fff07e721f640fd007e603bc01faa8dec18e40cc849891168347391eb407a5287e216940b500f4707a7b1d601d7684a4a41f0b561eb7066404fb046a02b060f4f63d98467467aa884f28fea542d2ad487a85c46a1b150cd406c9036747498647a19210f50b88d4362a19a81a3406c9036713c800f44d1d008041473ca3a2d1e003d0214503b108a060284828581e7e8650432d019316f2c0c2e02ff47558647a19212b4eb6c863a491d141e7e864c4284889710ca206e1432821b580a2c51a63a5e1e8679c2f0fa6d965dca902e1e9a116c061a0320a1b150d8c86c843350335c19bc0d1a068f833d8138c88eb4d16a233ca92543f10b3546ea8eac3bbe0f4cc8175d6f876887a383d6d9f1a066828d3a11c822fc0b3b23cd946b096ff3c3e09ec09fa027f01e899f1e1e8691e60f0744ff13cf59b21432e0f4a076e28b5059701dbc519247ab81d24a32c87f903f322d5a87ed464ca25e0f5aa1f7059aa29f518a03a801fa00fd407e607eb343f5a2d723d61eb6d16f28bb946090ff007f9078b22d5e87ed46010b354522a25e517b478bb44d110bc1da6a1f6d12b43c62217876b423ed090c0eaf03ac81d1516ae512a442f0e86a8b581d241eb40f57a1fb059aa2930664029101490290486c94365219a819ae067806a703d6d1dbc515303a8145450b3405a60a47216a40fca87e45b582df9c20442d580e92512f2898d068a8a4344fd75be514907ada2d583d3427da89cd4518a2883d6e16ac35c9291d4989247aafa6516ae3a6a6cd9513a42d402d580ecad1351daf35c91d8f3ec5032025ba44450752213ecfb161eae50fd689587ea83fc01fe687ec3ffc1f4c8faa03eb510887ad144081e8c07ac07ab03ffca22a8a47288f23a681d360eeb28840fa6916823b781e36074803d201db80e9341a2877c3e570ed90fff2887213580f54874907a383b7a830c1d26886418e6838c1d2045a08ede2882a1dd01e4e0f97a1fb0f1b03d201dba87cc3ffc4bfe1eaa191e864c430e1b1d83d483d1ca0d025ff287aa1e99a0da84caa1953661287801e99955ac7a81e0f05612865a18e40f4c8f07686c213d814ae0a5a075dadb30877085ee0e9f235a91ad686b643350335c19b40d7e06cf0365877d52b161d76b6cc23e3143313a7c8d6a4335035f815dc46c808162443de5ed0f4e3afc7c9283943d1c1eac07ac03d4941a01d7684a4057b941e109ec0a5a21e810ee144ba9d5802f7036a86c9406d4038881ca01e9cb69203d422bb8a11a0f5b5f2a9342461ba310303d0a1e891e9ecc4d450f011a4116c5098451f0467519ee867c43350335c1a3c0d7a069393e549f282f9a6f64c7fe5df1019e10cf2850403350336863b40cf7069b4d12831c874f917bc059e1b32141501ad48d6b435b246742ee4866a066b833686cbe8d7e068701a301b3c068806cb4af5a839227d887a043d242f70d92a83843d6d0cd13c5613ec43d242f74acf83d283d1ca0b407a923cdd06783324f8d8a8583aed0f40a5ff0e9c04021e95c13548f360ebb43d0297fc3a70100877b90ebb425202bdc6c2087a9221d3ee09f5308fa67ee216681eb69d3e45ef017c00b3c0c7a031e035a91ad686b646b7219a819ae0cda066d8339c0cf0068a034c836681a1c0d2706a701ad019f4068806cb01a38233a500104bd14081119e04660aa50241da0443c6807ab83aed09480f5a03d2845951e9ca5ff21e83d3e828d01410ab0540650a3409de42782c60812dc841908e908fa4647a3ffc78d0052542880287c0c9885b80483b403108b21ce9790308fa426c8881912dcc3b0020c820ec08e88917032b21824575428783a7c863c06b5235ad0d6c8d6e46b7a19a819ae0cda066d833780d32068c06938367819f4068806cb01a380cdc052567f30136409dc8966081108fa4647a40840a080a0703262241d09780cba4497099a87ada74f91ad48d6b435b235b91ade866a066b8336819b60cde033c01a641b340d2706a701ad019f40d4606cb01a380cdc119d0bd3823e9191e8fff0477223ad08108419041793ea90a340510050f81931120e8459048b81364440c862c031d016e00cacbc68030490de82ba4542111f48c8f4e9f235a91ad686b643350335c19b40678034c81b141a4e0cfa06cb014952042050403262750c483c22da1c342f1c18bc13c25eea154a3aa909ef930f10651bef4d448331033180a4405240a4121b250d948d9643350335c19b40678069f035f81a9c06b4033601ad81eb68f5707ad13cbc9e82847227b54f7282520547268143aed09483c2952ff81e990f4a43be21e2be46854f845f88f363cfe459d93cf514ae0a4e04fd01e890f4a0ebb43d422bbc9ad4114d088713d3c0f40cf520d1205b381e9cb5d71e7f4d4e07a72e52e5ec53d3477ce3d3a11f6b77b42e1239190da406e91ca58e0e4707c090e5bd3216e8884d3ce5153e36610f9201e949e288ebb42bb4d6aa47987c901d76cf3412ffcead820022e1914ce053425098f0e8a6001e946caccf290f92097fe78ac97fc1d76cf14425210ef8878a0f4f43d421671bd9411a4788c88b60204213640832efe2170c86484304032b80bbc301e0e920f4603a413ab508e4479b2740a293c0a54155f075da55a91e3607a403b703d589e0632370f4d0a9f277f83d390af13b2a8748b0de06d5039b89dcc0f4f632e0f2510bdc14c046b521ad91ade866a066d033780cf00cfa03370467422fc4902248281e8587521e8a170c864842e1239191c8e86d206d381ba41c4c0738073f8376c0e2c072e073d0158071ac47ed02b7215c10ca08a7f044d04315174ec7cb590582dd8a5cc3d3917fc4eb761d2236a81cdc4ebf1e7f286bc1676117e964705ee2592a32391676062203d0a13e49a2d243a8cb83c944a60235a90d6c866a066d035f81b2c1482871d48f32740a14a82abe314e075da1d241e0ece8f0816236a8080088fb436a037386438047c447bb3a50229a0450424c81088103688ba28f704004f95010447d74bc9310ff040048a52e29475ba910e044b021d81b54081b46e7023dd11aeed5e3e480ede03a4cd0283a4ce608334a19b10cd40cda06bf036599efc35f867be90a19b6108fa42aca29bc081088cf2735219a80cf00d7e023a2cf7d08b3372a19be0d6a03649378d9efc34f90d40866a066d01b240d80cf7e0f480748272e03b7a67bc19211ffe0a4e0294827f813f404fe0f9223aed0f4c8ede07ab01e811e7e876e03d0a1e8915ec490e47a722cec167e465c43d4338610bdc14c042aa02ab80aa4060a06b5235ad0d6c8d6f43350335c19b40cde0673819e00d4806b106a7033e80cdc04084467811d108b2086f082d22b5908840b6745752194416d40b7f4ae4239191b5406d20394039b80e700e7f21d78650832433815109e117e641c8227d0cd2866c46dfa19a819b40da706bf036581cf433d7060ba194117ec1966191ecdae26f5a19a519ac866c43350335c19b40d7e26d8233ac1a9c0d7606cf0365814de055005cd2d141182e8bfb03262316c69e0241708894ddc46bf21b010cd40cda066f81a8028e40559453782e69081088cf04b50528234bc23e9191ecdbc453781540173484084467825a8182e8bfb26e0a19a80cf00474422c937180c9886cc5a1aa33780884595a18b634f0427821af119b61a56191e86a6035d01b2469de1932191ecdb0433501ae80d92341805cd21518182e8bfb03262d3c0204434f8683415661ad486b646b7a19a819b40cde033c034f81afc0d9603370cf7d1b540e3b2213a14d8081088cf023a2116058bc3d181e36074826b9a13d80a4407a403d601db80e924d85477f01710171e07684a6a212901afccd0543350ead4a8551e6c8e7207a843d323b781d76cd05457b03d398d908d7e4335035a86cac3cfe61bda2cec96243c1e0f5807a407ab01db88f3607a643a483b781d768af607a7334ad13f404fe0f9221e890f42cd16248722cec167e4d4308360419492fe216008bf13511198c14824364a1b290cd40cd706bf035380d6808fa47ff830690bf80b9a42a311cf10ab285b845633612a48c496d8557053010be20d6a46b5a1ad91ade866a066b8336819bc0678034c81b081b340681067d036580cdc148224bba4085143e497820b54739261e255a917fc4d1a0783b2c4886f637b64a60235a90d6c866a066d035f81b2c148218370472268b12ece633d241ca60446756fbc8cfa48b7b656847d2323d2042052543262141063c0241e08cc9fc61b541bba09fc3c486628a25b829643cfa582218e40f580f1b03d21315909ac09ae0523028dc0a3c052003d283d1811f6ccd7075da1e380f408f5603a401db81e7eccd547a7221e815ec3add5d63244381b5438a51ca583c1d2caa914d02930142408a287a1444712439121c8b3b232e2eb483d44158499a60ebb43c73ae0854f815e01eac0ebb43a401e380f40876e079fb33081e0eca0e590e21b51221c8daa239cb3d18239132bd98d20b864816236a81c7607280737132c08cb83cfe6487017b80f4286464647217b0a78d328832443aed98d2102c46d50386c1c6c0e3b0737019210f1c07a0479fb324999303cfe459d81ea1640ac4f00b6727560109e453a0ca105ee2592a323916760622248707a185c3216008cb84c8a5e7f215090bdc05e0191d4c690816236a81c760e3f073701e380f408f3f66368f3f9921c05ee0a6021e850c8c8c8e46b5218840a120622061f819a8296a1e5347a7a19e00f44884f920b0648459d91971930c1ea298bf319e1676dbca0f1c473903d422cec79fc94c065d1053e87a7c45f90cdc8cde06b78530079fc8b3b03c711cdc3d443d180f4a078e261e0eb8075dc2e19787819221afc92778d2f0469050f054509888866a067b81b24233a3ab178dd067806bf023b91836919d45ff01021110d2b8e153e0aef25eb83d580e90076e2608a213c985c3cfe475db19717526c73986f705ee05ef853011ad48d6b435b235bd0cd40cd7066d033781afc0d0e0346036780d100d9603370520822fc0ebb4783b0de03d3e8af603d423d3995ea4aac0f414bf8475db30258e72110e2603ac8700bdd0de2980a437b79fd102c591cba938a6023d3d0f50c37b06b5219a81a7c4bf90816244381b54321c3dc30af697bf0ebb632e0f3f90bdc14c047a7a3c1d1ad486b646b7a19a819b40cde033c034f819f4066e08ce92408920a07a143d132f6c0f50cbdc07a7229b80a8a156215ed0ea68e720c6b1b19102c887f3bbaa58912eb01eac07480783b2ecc0edc4bc61e7f32ed5167647390816236a81cdc0ebb5bbdcb4982f7053011ad486b646b7a19a819b40cde033c033e80cdc119d25ba236a820588ebb457b4ba29e7f22cec3d4410a00edc04084337233781ade14c078ff084f075da1d2096dc8af607ab12e8879fc8f07459dcb7f82f702f7c29808f0743b703d391ad48d6b435b235b91ade866a066b8336819b60cde033c034f81ab606c4067d01aa80cdc119d25ba236a80e744b754735a1cd90da40da7038d038e896fc47390f51064842c602cec0a8a1dd942c0815610cb4053662f536442b910e6e2592a323916760622248107a1847d240b11b5406d406e3038d81c760728073712d4079fc85ee05ef817c4964a8c8e432323d581e0e876e05cd230f80c4006220a5a924240f42b78658d22122248743d581e0e8b3b259292ced640acb4825918f4e82002e52c0b84b83921f20391d10368da7041f81c581cf44b1143213edb847da2e190c90858125932e52c0b84bf5e4723230f80c4006d205d3a1ba40e700e7f04873240d0ca08b76028c110ca59187ec82f70c8143d4441b00f50b205658e01db80f44a16088110b8646358c4ed7d9485ea061f018882cd693eb428b318e8239490a820021921218abeca590d2423014fe0c6602b92194108224981450b277ba57da1e381eb6cafd95fd040624c48e9f83d24af683d28ef6075dc1e381e364ae903d203d6d93121e9a191e8c1b45ff02fec0978064c4844a144816d60419065d218b84b7c2a7c956a4add255b83c1d5df03aee0cf88cfb466b8336c0d18068921b90f5b4332027d80e904ab707a301e90877085ee1b2501eb095a00f56959f04d60f411d3e46b5235ad0d6c866a066b833681afc0d9e06cb0323d0f408ebb47a7297fc44ba8daa036a01c440e50369203d422bb88e8ac78e0800cab2170d040045c332abd14ce053418f1146c92ff875dc75dd1fac7a743aed1e360f5a254fa15d82058910e06d5037380e224aa003c71df88577bc3183c712a6495348fb6457b1d729d630f4e82b081e945df04a7a6547aba8d9482845e02f71093c23e52a0d0b04347c1a3b0d7f077ae420124da211f111eeaeb961c249ab9f3a236a80da80dce037b039a81cdc047c653c88f788b2b2b6a53ab0de18e7205ee75274a594293129a54792846c046d81ba50dd4a44c43690369c18ce8fbe94cc2ec74284be73847da1921111c08d7049b0913148fe86d2037e01ce03e5e06504657c13a82002bb2894a08a2e04470235c754e081b4208889f847da1921121caec74374a1bb10da40daf0384039dc14bc8a2f0328304e90c3cc57211f684841751a17b822cac378251b1284594488daa152f902a847da14281434091f023e21b950dcc8dce437421b481b4e0daa06d781ce00e64072407378b425583423ed0c90ca1146d501b901b9c07280733011f111eeae6b045d0247808e2a6a613d323268ad041f6563c4f09e0e4447fb575415c883d281db81e7eaef803d3326241eb6c9be07a7a29b893ca852602848285c0a1830b443d0af9d11b5406d406e701bd00dec0e36071d838fc0e500e660737116242b40847c61bd8175008b03adf42f705301191c8d6a430abc82a4e00c5187ce89e3143d1236a80da80dce037a01bd81c6c0e3b071f81ca01cdc4589047ba1ea186f6046402a28eb7d0bdc0bdf0a60219191ad48d6b4627819a819ae0d3e06870349c0ab084f057ba896e847da12113e0d1fdc932c35fc24da221dc213eaea353d1099700bdcd91211f6bbd7121e824390dd286ea43690369c0e10baee9350857603d2499e881628049229a3a1006d5011490dc8088e0238b201c2e141e3893344988177c07a6854f92624932c07a59215064844d703cfd0f4a0f5b450b814308fee3bd703282eb0875808daa7d190a9f920331e2398117a711dd33b402e1216211c8c8c3e28f908fb448f08c686b521ad90cd40cda06bf036582904de7608b2553611f48c8f4326218700a203c6842820241d08cc0b6f62c3379d4836035f91afe86c143350335c19b60680068781a141a2c0d1f06cd834dc92b4052564aca2ff9049d2444647c23e9191e85255e342287c0a200907634ba193108b204ea061b012b8270c23e911f6c93c048725721121e087705b50241d113e849142330110008b004744921b1c982dd15c888bf2239819ac866c466b833680d020cfa114c823e911f6890e4ae42243c10ee0b6a67a908fa447da35ad0d6c8d6f466b8336819bc0681067d019b82b908b6a02dd02439121e090742330287d8b0c1b251b2c866a066d035f80d6c14c00c1d051a02828c5ac3264eb7d29808d6f58d1365f82d5437584f7813e47bd5167908b4c69213df23da7794eada0b350ea209f2cfca0c72066402f903c6c0f580f56247b83ffc0f5487a991eb43b11d77151a11dd07a66478a1290128e3aea1e8e4823426a81358135c0a46051b83d5c1eb407a5241203b780e90076e03c701d24080088fb45c3219210c103cfe459f03c1d1e8c3f6247a7a3aed0f408f3f64009074c758c16ce595b22bbc149c0529241c9219c90f08b6a02dc816e80ca0c89f2454221dc0874090e440da1ba50dd48dd6423701b481b4e0daa039e036d81bf40e5f0394122bd181c8bd74c070b8644d3a1351098a04b9032ca31185d3c23ed113e8dbe46dfa1b481b4e06e906ed8e3dc4874100111f68648422001118112e081b445f92220121c86e946eb21b481b5406f9038601c700e783ea64593118f10b128cae90f304004487812450ddc8dde46d501b581c763ea646fb81190164c342c42c4a2fd8082b0fbe11f6a47f436901ba40de0406505bfa1c910e4a8daa036b037380dc2047a64220fad8213e243a0da286d44369036a81bb40e2f06eb0572111f6864842dc816e80ca0890e5485bf39847da2dfd1c8c8e474392a1b481b4e06d6037481bc00df406e1038c92110121ca90b1c67a227d200e099f9087482d08010400447da39191c8e86d206d381ba40df80ddb1f4a04d4839c21ce91cee86d206d5036bc1b7c0dda0717839180da806ec9055088e049db1d0c44fc100111f68b7f42dd02439521659f20b35205e1e0e8749076f481f88a6845187ad01d200f4a0aef240ba16680f1c4375901d3a9b1d770c8f46b5a1ad919ae0cda06cf036582382193290123cfe63a0a2cf890021d961fcc8b3e80bf0e46439221b481b5406e906e73f5388042f9f164721cea08d20a1e08b708eb86eb01c280e74438a75430738439d239dd0da40daa06d781b940da806ec190e323b861f09dee2e4c3d1c8fc486620297019a021ecc7c043d4817b9b2551f810a591f6a8fa087a91b25218e40cc805ee8f8136aa63e7236a80c72066423e021b500e22072802f7362683d48f1a87adcdaa91b5436501eb708fb5d1ca24396cd20896092306d15102023dd08f89578452dbec383d481e901e3607a523dba13d813ec078e07a3c3dd87a381e388f520ede8f570cf7467d219a819b406c5035b019050c30f0f60e90479b87a507488f4f094787a3479e076f11e6c79fc910e23af8d8401d7485a00ecb0a77076f11e6909483aee11f68b8648162f3f9221c0daa23af8d8400e220e3b075d216780eccc7774804242690e708e76473ba16e80da406d606d7837680e2a0e5b038a01bb00ac0090e4da0a2b79123c0b175e38b8cb8200223ed170c864842e1288411c8cb82e4369010380dd20738040da20fc0842055c45db84a9d0b7405b9048721941123c0cae162f30e487a508fb45bfa39190da406e903783c5182bb36a285ab8f079d6f8eb78362a1b190cd40cd70687819d01a2c0d9b04bd01959130c85b008710c8f587811d14326410644b7c18a40a250e2e087408df103705f21e7f21684167c3f500ecb054614842d28c2acc18e40edc459d46d5037580ddc0df6038501c600e48073a073d81d048c708e6b439b239bd0da40da706d781b441bfc0de70381038681c7406e82363a17b81dbc074807a381eb01e8c0ebb457b0e35c0f4c88fb4647a19210be20f5603d203d391e0e94c046b5235ad0d6c8d6f43350335c19b40cde033c01a101a3c0d3e06bf01b081b3c0cfa06cb019b8233a148208bf11b3d09aa04d604d7028dc0a3c052003d023cfd8daa8582236b01e858ba806504b37a57210ca2050c05170145016d4064c430e024390f448cba577cb192913ae045808e9062278a1465c1f3a316792c1a290b022c0491860da2fd86c9e465c07a7a29b828e41562871c55aa0e900f472340119b909aa04d604d702918148e0520075da23e911f68648457b0e35c1eac07a643d603d181e9cb5cf43d023cfd1e0ec65c6347a213c2b9085ba02dc824390ca0966f4487858348c948514022c01e898c8a33b246bf21b010cd40cda067b819e4aa1423e91afc86c043350336819ee0679231e89078ae4223ed0c9085ba02dc8d901121c86506332858345216464a43008929908c212c6080088fb432421158115c08af077703bf80f020778447b01d711db4ba9b459f83bd92b9085b981cf07ac03d20f3f91eac0f46075da2bd871ae465d0f4d08fb4324219412b908a1602dd0243908c5192a8cb40f4f459f8f078200223ed0c90c5d40328257210b743640448722fd80cb021af2325211841036882e0811040059f221245521a0826150d06c94366219a819bc0678033f011d108cc416a08b211d20800858842c52459e2cfc1d201dbc0f4603d323d1c8bba462e47ab01e900f5917060c908f5603d201eb01e9ebcfe459f83c1d8c2084d5026b026b81d7687a0479fb174c2cdebe744328214985d46a90b080989dec6438885a22e4a1b45195c06d28b8f08fb45c323aed15ec0f4e4836085808b988a6e04278a20486f0c5e5430a81770641e45c542f10bb39187e229922f9a1e85121c89ee1751a1e89149e08de47a508fb461f88a640f42890e5751a55a9089c0bfe0503853745aa48b9a422c2807847da19210c8ac5c94633042300ca09b195df50b864324317500ca095c8461f0d9016c888bb78b9305b92b910b8646330c93d0c8c864545e7817722e2c11c886ea44281e9f0c8e539845c586f3012c61f7c2e190c100ba74d1c8beb8647a19210bdc365643232323964288d6b435b218d018cc0c6b0727a1ca519ae0cda03282d9500f448da7036b0367819f40d960328838f81c6e1482032622dfd0b0005100593816559e1c1050543512486b7c1b501b9c06f4037b037fc0e0a0e36071d838fc0e500e6e2258a135409ac09ae0523014780a4007a4076f010010e900ebb43d321eb01e8c0f47079fb15ac1e0eb21c023e223dd86f0b059023708a250bdc0580040db0e600dd2aea31c9d010e80da443a321f7236f80e110fce170c8ebb47ab03d1c0f408f3f457b03d398a8a884f08bf219a50cdc866a066f034780d840d6f0a600f3f9167e08e707a7ac8157ccc3e6403d0b13c08a944534425602eec7cca13920ca20c3e0862a17500c38f206897a3cfe459f83d3d640abe661f32113b48a0a453a2278453498d681430839e10c553bda75645bfc100111f68b864324219410e708739473ba1b481b4e0daf06df01be41c5e0e5b0378837e81cbe06ec1f4711450174e908c22842a42c0874089704872206d0b740a2e0af2893b847da2e190c100b9b02f50301c8a10a90b044b8243909a8849a67c708fb4264adc9444fc23ed170c864845dd843150962b1ad021d113c00ca08738473ba1b481b5e0dbe06ed01bb0113e888e04872285d8fb4e4fd0b72313c1cff040045c321130113644e6440f82eec258c2e1989a68b9b1398217a8179e31ad226d2e4fd145e07424ada84d48324218200ca087386264a1b481cb6301e170c864845d3a886121180c66225f913240ca0850c87d90738439ca1b481b4e06f906fd0397c0992be8e029304d48200210804bbc2e190bdc14c0590281919191c8f4f431a02cfc174eb65f031087a185c3311e50bdc32050323232390c680c6b05d3a18840f4807ac07ab0100111f6c490422b022b81d0e0eea03bc23bd91dce87725d058530113dc0eda46b7a2cfc116c0cde18d0b78683d3253010d6c8d6f466d0337819f4066e07a3112110e90117e89050748223f83d1c1e0ec1d586f1047208ce83d3d617a07a1459fb65f83a41110d109e07a643d203d580f580ede2237af1fc8bf410010c908f46075da3d1c1e0e8af614d490dd408f888f747a7216001e9e84580232011b84512906c1c9d0206d0dd28650445f0209c082206d20328810210f4286f90417911100c8aa47f5226032b816d443ef079fa281c60f836147a59059548ff0ede03d203d580f5807a647a303aed1e8e44305e1622cfc884c8f4f44f7813e40f4487a1463581888322c3aed1e0e8af621ba83d391e9ea1600836029b828e4156608008b86432422cfc1d768af607a723d3d42c0106c1bef0c815881007a246358c4ed75b8864542f5011c0635a0622040da59ad0a4c051609f5a194108c20439755344004a4121b291b2c8cd7066d035d80d6d0fee6f3a8d7e4335035a80d74040845470156514de0b9a42f1025a8694c88620a181586452f297e844fc1360264c192153521942170c861e13bda32390e7c8bbb036b037dc264c23ed0e708e774369036bc1c8c06ec27db0f0742002251c87aa842c021701d241dbc44c60e920ede0886b67a9f223cfe888730e4825230d3882c21ba51bac86ec4369036a81b5e0e6b0394039dd90a444387d8eb61006d501c440e5030c46d25102c46d501b500e2207281b0831039f2fbcfe8334a19b90cd40cde0362835bd861c17c9f6e420dcaa542e190b720c660330a1818209a191278890e920c8c8c8e590a0c82ca7b4daa8816437b91bde86f84369036a80dac06e5072301b501bae33f07cb90400437ca1be90da40da7036881ba40dcc0e4764ff0b37871b0bfe18370c8f430d438785b58cba847da12800944243a3aa6d95617560baa09c908fb58a3211b011b6050c048730c081bac8daa489915541e9f0c8f45f78abf94d48a20462e4c8520b04074807a383d5c83b63d06213bb0d2d0bdc05f2055702a9c3e48434e612781eb01e36076e07ab0fb1811ee847c5b2b21ea108c8045e045f835ad1adcbeba466b8336c0da40d5b0355039ac15fc064646278b1f87fd01e7883ba3b5e86900f56078dc1de831c827f86282b47c1afe03d581e363cfe4553015540f580ebb457b01db8170c8c8f47a303d398410106c03d430bed0a440a3603072d8501afc8d7f4360219a819ae0cda06b501b240d70067221870c441441805e205cd81e85173489ee02fe01e89862c064c45b58ef30c8bc1944186c23d745db236a812b436184ab52ea385c32323d0c100c4f13ab019310ca2430203d1227b80f42846085010c670635052d56ca82632445f81505f3b50ac411ee847c423201178117e04601f5d21e850da442e24663052090d9286ca46cb219a819ae0cda03388356c0d8806a9057f1094a15e4323d0c1c8d7e46bfa1b010cd40cd7066d01aa01ab40d6a035d0361c0d920d9b033902bf88590064c432d02dac629a361f03d1211b081ca91fe191e864905fd8141485788c4f13fea16c40cac8429461b01065839423ed48feb11045b5024d80bc40590462fa13a40852882e4dd706484372a1b990dd086d206d3836bc0e700e3a0737909152a16956a4a6e8424417fc0c1a46bf235fd0d82866a066b8336c1a2e06a6036481b380d4a0d9b069b8520879244287151821944141c06504292a28787aba87a2430a94498324219680a240b6b0328232e9187cd0720c44047c58952373d849e8bba036b017a01cb42fae1e3641df431c827f86282b47c1afe03aed15ec424842f7017c417be0f5603d601db817348d6b46b72335c19b60d5b035502bf8849e3ec6047ba11f10f508464022f022fc0a8a3eba4369039ac0c8c8c4f05bfa2da82c841b950dd086d206d7839380e700e6f64253cfe60f681eb21224ba8e100c3d188410076e0647a1ea11e9c85450836085800ab28a6f02043086c2904060e46bf219a80d500d5a06b501ae815fc0b9a42f10c441189e0bce425a0107012d4150b189701e895d46347603262319c84020651023e222fd31941b250d948d9643350335c19b40d7e0675835381aec06b605cd2178862208c1a462782b18179c84b47cf30fff02c602d191abc866a03648520960a423ed0dca86e646e721b481b4e0daa037481c681b74090e42c087e38487ac1ee445f8fae8707c16237ccf2ea56c310c8f47ff82fb817de0c1a46bf21b010cd40cda03530357c168c85451b098ae687ab03aed22c007ac7ea141bd60ea240210e748daa036a0c87075dc3aed6438c1c9436a216e4ae4c2e19187c10c54322a2ee80b2416220c90b21c4368a1b51221c86d206d50226c1bb40dd6039d0fce432843c6c83688a5a04ff10128831e41af08b00fd4205dc3d58831ac1af43341012a0d6c1ff97ec102e2830cb21c442d01b451b4c86d446d5a1b481b4e0daa036b01b940e18071c07230395c1cd60deb06fd01c101cbe073406eb037bc0e74102c4380038dc113c0581812b0ffa5fafc0b8a0c4a19a00ccc0ccf80bd404a205a102ed8272417a02003033d2b908478041f836a881928e36071d81040959c100111f6864843041056908f0083f024d10325082041690ae4236a81c7633e403283052c39c4182082960b86438d039380e700e7f02c09040d1b540e3b07370c4b18122320b297541561d05a37391b55040e08008608045f8118081928420041f1051d0a30093b437821b481c5e0e46057d05c18324257211b540dff0382839a81cdc09b61e39904e9187c0650484b8b7f93981f2b8200223ed0c908608208fa2dd8127409362081a36a81b9c0dff0382839a81cdc08f6445f81180819289b60210027983ed28c3e03283042039c423ed170c86484304104090cc0065e2081a36a80dc80dce0737088610c8c864542f5018882cd64105047b21178121c86e94369038bc1c8c42b20800883f08e30608675f040043243039481e03a0b441f90325082040c7461f019410e70873a4369036a80e380e3602c0c066832421b950dcc86d206d381c680e700e3a02c081941187c162a11f68b86422f022fc08c0090e4374a37590dd886d206d5036bc0dc4070c038e039ac1c6c0e771b222160463028bba150d08fb60660d7604874117816fe9f2611ed04005b94085f8200223ed0c90840e02080c4b11b540dd6037701ce8121cb83c0ca140b703f6301307ef417c9e7f43b5d0be43f676b93321c442d01b451b4c86d446d5a1b481b4e0daa036b01b940e18071c07230395c1cd60deb06fd01c101cbe073406eb037bc0e74102c4380038dc113c0581204a84581fa85023908f040910543058985c32188056982c5a11f68b8643040e82d08bc090e45bfad8616c88893a0fca82dd8187c04be060789cc00b108bba047da182010b4085605f582a180c8c8c8e431c21888136c40661d05a1178121c8b7f42e12145478e6849c044f0269c4bb411e02c4c23ed08bc08bf114482439707c24ee75361da680ac3d0643ea03eac0fa28faf42f902cea02ac3d1e02a4ea6c3b0c19210ca0873a46d501b50643811651fb3bcfe82f902ce9e7f500990bdc0f5a03a482e190c90c04045d303278193efd6e0f4a403b03c701ea47f561e9a0be41f2403c701ea47ea805c247232391d0e4886d206d3836a80e340e4e039c038e81cdc058107a383d6d65e8fd7a11f6864843a40ffe516b40b5b02d701d501e6e079c07dd81f780ff007f9064d83fa916fe8e464723a1c910da40da706d501b440e2c0e3a0397037380e223ffb03f33001515ec3b3a1d9cbadf5fae82ce80ff489fe1faf211f10c400b0f71f505791872368e8200223ed7fa6840c040d010d010d4086b024283a3c1d3c0eaf03ac83a9d7fce0750453b815e486d43a1915ec3adf42e1240b116740e474392a36a81d6c8da7036b039b813fc0716039701b840ae08451426c38d683242fe851e4e079407cb81f301f5407d6032701f457f560f9b5fe2a2bd83b0c17091c8c8e47439221b481b4e0daa071301c680e2c0e3a0397037380b023fb55fae876183b0aeb7d16740faf44ff0fd7908f88620058781581c7d415e40b848e46439221b481b5406d1072701c4461c8d8a67efe3f851fce81e95fcb42e190c908c26030a01fa96c7085797d893f9342528fe403cb41e387f1c87d842bc8d869fa94f3f97f0e84f604ff01e996c342ecc7cbf07a642bcbbad85c3219210bf205fa03f4215e5bc9c2e19153e3f7b45d33f5b878d81e901eb43f6d476322bd875ba85c246d50391d1c760da7038b01cb9c57c1e3879fcbf661fb00fd7c7ea0159f1daf09fe075da2bd87ebac5060f508b3a1eb7305d0ffd305b1ff53639218b0af60abc321c85c3219210ba405f902fd01da515ece31615ec3aee447c23ee2942da06103e12c60c90badf5f9a23d5c1eb68f0743c702ce8167c321c43d423d3d0da286d4488721b481b54089b06ed039181bac073a0b05a23ed2b9085ba048722869c7bc1e381eae076e07ada3c1d1e8c0664059d02cf815de106c19258b0500f508f4f5f7d0d85553522245182ca14a82a16956a4372a1b991b9c91b748488537478fc06d206d3836a81afc8d7f437481c081c340e3a073d01c902058866a066b82bd81a2e06a6035283d3917fc3c9217672194462742a304ac801e850a24d8c609ec0a5704fd813f00f4287a25f7883d3915ecddee6f3ab6140b32835f91afe86c143350335c19b60cef06b501ae80d9206ce06cd834dc7d688c8f428e014406da419320b42eade170c86484304038d81c7e072c0737019190bb80beb45cf817a40b30859942c0216e4187c50120c8a8e6e46d501c91b954891582cc1681e1f4de1c71d423ed0da286d44369036a81b7c0dd602292f3984534100111f686d10374b105846d011b8a1f423e913f604fc03d321e850f44bea145fd8141420428c2f032b216c47d30241e080086d406e70206d117e11ea191e864c5b18218a80c32242605cd264f1921450b0eabc23e9124e09260a390aea844b82238088c090e440da1184248c2e190c10f2d2080086d406e70d0513ec408f7423e21ba50dd488bf03690369c10368e4606fd01c85f3ac19a07a0e3d0655c72d4a02a28c4f8573cc4a823e4baa4af2cd75447dc1b500dc80dce047babb2d2ba414f00369011c50db80dbe0223021fc44fc1451d6241854862c2e190c4405090862a2eed8b342a7c7c8810f67cab06e203728d89c08f8a275118f0ef742ce077a92ff83d6d6cc00f075f26236a80e4836d75b953e45836a01c440e5030c418818da481e9e859c0f513e3b426a81358135c28f1075da1e811e7eb2343a7925ff1f1c22bb9eb14f5890ac20f46047d21eb00edc0f560b2e041b02cca3e125eb803c1d0b40119d1bcea3aed2a168d7e46bfa55a90cd40cd71e3f02ff878bc068606878345c0d920cff068b01ac81b363ddf5eab0221c7aba5482191e8fff1ec2216780b40119d03d423d3d221c3dd3480421ce11cee86d206d7836f80dd8379d5b0a0f29d1d768d7e46bfa1b0508a4866a066b8336c0880068606878345c1ace0d6a0364833fc1a2c06b206cd834dc7abe3ddf025e0f531354ebc6f0266247240c9205b81eb00b9a847d22ff87aac063e5eae8dfa81336890758fa2179416de3c59685906485b6ba36a80de80e06038881ca06d24b79d475da35f91afe86c14eac043e47a56066a066b8336c0f40868606878345c1a3406c9067f834581a3e06b206cd834dc7abe07a25ec605dc80f42bda30328219680a2c2a30452f22fec140c05090292a3cfd7aacf57611f68b864312028580b848a5e47232391d0e4a851503690369c0dac06e9073d01b84121c8659445327a9408720bb7043bb8539ea1812f07a988c760617892715460850422bf0f075eb98c8e909f809fb03d121e857af685827a730f4f589b218a818ae2ed745af0141460d0de767a0e3d061b520f4f847da296c14ae15781dd683d3d6d48bd2a5b49a1c4108dc08da0369057f482ac3d397a7c3aee0bcc2baa143c3c5e346d08fa4647a14680a2205120483ad83c326423e918ec3bbe1ea7814950a223c60120f0c8f46538141924e423e9191e863e5ea2a14680a22051278c714231bf409978647a2ff8140e124109171aa28816236a80e2239341b40bd288647a3ffc5828379d42d1235f90c58066a031f21b24185e064c4288275685b53bcc84d7bbea82002da8447dc1001170c902c5b252443861bc0daa0388838d81c7e377b42c00295c775430ba5e8782e9d2b1285e802f4829e80b30881b446f81089dabc1001170c8bb705dd02ae90a98081b443b3634852d3167852d040210e70873a473ba1b481b540daf6b973c9443310296814b61008433401ce10e748e774369036a81b5e0dbe037281c401cae06d403760f3810aec3ce747632eb7de3dc1e39e72c2478f644f3891d76badf6da90ebb5c9036c883d601db81eac3cd5426b01e9479b03ccb0f4d0a9f03c70f335e53c3d1879a08ec65d6f8c789e3dc1e387992bccc5b080ebb9e652eadc75dcdb50763cf2f108e429a91b138d0507982badf1e5ebc9f876ba3af90eca84fa6d490af76d8f0f0747ada27d82b063cb548bf0c4450e2cf2cc3d342f3c6074f2912cb8341703202307944500d7e43350345c0d4c0d671de4097fc1d7695e20f413ca142bc82bdc3b243aed72403d3a1e5c0f0f47eb2a6a4479236271a0a01f191efc87e444f736a49e160ebb836906dc847d21470147c040844430266d0968083b05cd22ba9124e09074244821b815ac85da2727066a034203478ada43d18836434dd19b606c10c1d040045c32182014ce053402e7017406f121f6608d8051513cd087e050b84918288899a8647a40847874862e0c99364a586f30c4847d2323d0a4a8a1f02880241d0c9885b15d79086e1e2c048e850f014950a0c0a0e18dcb1f4820e096f847d211f8122c048a048b8e35024544e4e1276243a11f68509052f228b80a28090e44db811884e7c1ca01cdcc3d213ec11a811d70daa0737032390c8c8621061f94b5833236a288cd0b9a8310830fd903c23e9191e85254810814100c98890745b7319f82ff2409820022e1914ce0534055d07d99d6f81e380edc07ac03d2bc26842f146c9df0a13d814ae07a6457b8efa41eac0f461e070db3044ba8daa036a0de003e48bc140783a13f03d143d39780484d604d701e812e5e3cfe61a6225d46d501b500e2207281bc00efb01e9cbbf607adaefed6f3a8aee0b2e035f93f1a864143353ab38bb92db204b0c76262b4a862c617709fa18620c40c0f44b69207a7a1ea16f3ab7de1befb79c826b01e813b04170a1eac0f466c1b0c1a42fe02ff817348967211104696f973aea1deca135409ac07a6457b81e8161a675de75c0ef2615eec34e11f6a245182ca1b950da406e9037802439145c088e02dd3aaa841781068575417f9101ceec03d343ffc282095244417810640834101804cda2ba90a2216e2191e8ca61518280a8920c100111f686e904872223808a28876043d0206d0840deba15ee30d307a33ba58816236a80da8c4be6f24102c46d5037181b9cdada1eb68f5603320ee100c8286c546c7219a819b40cf70364834d80d80379d0647a3d396f24102c5b3e83d3d1b540f3f46e3037386f00950b5b5b03c1d233a060c58780193176ac457e0c2a3b4d07a72c3786c94b79208162d9f41e9e8daa079fa1860185c061a06e7038180f42b6c60783ade010a54150b4a08246a0769cbb561db0846d81734919d06b521ad90cd40cda06cb136885c32178823340ba748ce82eec09d084580475a1060a924e8e42e1423e90a34050604bf8501d110e090748cd12918903138c9d7883c1d15dc36140b2e0de75709e37961bef059944b0c34170320235f91afe86c143d421e850cd40cd7066d81a181a2e0d670364833fc1a2c0d2e035281ac81a6e3b164ab52542d2820bb224b31014183f3e1291494ca221c083268de11f48c8f4292a49040a22064c4483a1858194c086e080ba48a8247423ed1ffe30b51d82014950a1c165f052f251a033d4850a08a681790121c84524249011000b702baa11f48a060b310297954609f9f1240280a80c5405d803d122b590a28048c03d024a450a10888704bf315085770e13c4b0c0f4f5b6ba1e8508c0d14675c007a6457b83d6d2b20aecd44fb03c1d6d98110d203f35d60f4d0a9f03d63ab7857b102c85c3231ac627686454323217a44eec859844db218882c0419210dd286ea437621b481b4e0daf038401d001cee0a5e5c9f9618857b04438d12431ac7282c4ee0c0c0cbb622108fb4370037580e143178448722238145c2ff4113f0f567569095e09850a3629db3a9b45a10c57031519ea834ca34d90cd40cda0334833dc0cf2cfca11b424ee092294ee0e710dbe4370a1b480dac0738070b0d8dc52f423ed0da8956946d501210afac1290752a8576057b01d206b923d3a750e07486f6f08fb4239016b05d4620124a20240b161688daa024d01b5061b6243a0ac23a0e427b014800a440748076f03d1c1eae0f5a1d33a296c0cd00666066781e94080088fb432421ea40ca0873a46d501b5074d88434043537a09d342e9a4fd0c27d8783c1e3990e41e39c9041ea4747a87491d27a18e409f407a51d2c81e3874ae102c46d501e85203ebb360f1c38a545a70e84c15de07a843b703d1843b8ba3e2a17078e07ada16b02058910e06d5037380f4a321c17aba14a82a16b67203d421db81e8c0aef08361dde8783a27d813de04f9746308fb472321c950da406d6037481b846efc243a743a102c46d5038d81c7e0e6e03d283d6d0f1c0b8643d121e8574328c6b189da19151736062202c00e4e8a4e4e8681f5c0782719b05a603b703d180f508aef1b7a241b08bf4213c1e8c36f40f5104004211110083a401d241dbce82a13fc23da729a84d5026b026b8148c0a4703d281e380f520f571cb90e5dd1e8e040043b701e811e8c0f5a079fa21e873b039c407adae77c733086d203688c87010368f074223011450dc286d603928dca80f508aef02a282ad96f580f4f42d485c282002104010b40f075bb683d3d0b52e33a080088fb43330333c2010b7a05c7b01ce11cec8e77441f022386f4c86d2036b036bc08200715038a01bb1bb7c10017338885a040f83c1d6dde07a142848e6d408a2844005778cd706e7ca1f166d30b864324236f91b7e86e143690369c0dac0e4e039c01be81c2c04c9430103018174e86504303028bc14bc97724aac81ea10b7206362dcf3998436901b4415dee65a1b7c0e4673090400447d2c87010368f0744170cd706e7c866a067501a880d4c0d6a055f82e6966d2a90844970444820021145107c081b4368a1b510da40daa06ed01c300e2a0dd60713b27787a383d686e7a38ca080439718427b9709cb48f3f87ad0e53c0f408f47079fa76083a70087a0453269091b7c8dbf43690369c0dd20e2606ed81c580ac00400447da192115bc85c042b8230180ca08b7604872285c09228414058738a283d023d1ceb3c1ea41e8ce4ca0800843c02e121c95705c86d6020801b841036883e08a30645425c321585c32c81518cc324f45e7a21885c3216e418cc05964323217a510c4296c7240402271e28662052d0296c0cd0066606678e449109e392643ba0e4547d7c1e38724687a5724139141c8c2e4547fdc23ed0e708e774a0ca1b481b5e0dbe037637729c8a040211ffc8aef71db077e03c0100883242e28d1db6077403bb01df80f000782432821ce10e748e774369036a81b5e0dbe037281b500dd838fd590e38fb8a0cad0986ff01db20c100ade5bbe056e822f049183242c8710da88f5a07ab94899c6c2213c71b20f4771d938e740e107a507ab81db80f1c0f5a71cd06646ded110e02002dded0a540a570577841b022fc0f0748a5221d81036882e25c7387a712b076e7147321c4597108c08a790c58647a2fe8130e924102ec9320850b898e9c1705c28577885819b5c17788a7c39190e4a86d2036b01b85c21417091c8c8e47439221c950da40da706d501b580da206e9038b037380dc2321c02b7215c168288540021e0295c707c114a08008b864533829a814d605ce02b722b790b10887a229f321c47ad110e8577a1ee821e022991b7c8dbf43690369c1c4c0e1a038b01580170c843c1bca946d83a405474710a2ecc1c4421e090ed885aa700d0c8f4320a190161868c2e5f2f0f5b5b7b02bbd03841e19693e8fae42d502d380cd4066407cfa1f411ad41a416187047207a303c6c191eb85442e502e5817dc0756077d82e3c192c0fcf5c3083fe90b5205a603f921fd915de0c1a46bf2de710cd4066922fd0664186c850891afc86c04335033680cd20d87033c8363822fc14200c81074870a504b009d107ac1bf78e0443d342bb9b514100111f68648436881ba40de007381c1f0206d121c8650446f907682292229910ec043c02002776c47dc2868248c33d92aaac30e080088fb443b01040103c38171c17017010b7405b91c16090e87232494c723c1921704086d2071301ce00ac00650456f228681c5c8491436b0dde8324237680e2a376e4248a1c51143406d6073b06508374a375d0da406d6038a81c508ab4e00d0850380c1bfb8decc2044203c0f04b1141c0283bdd168e36f60ef50aef08dd2f019bffa203c0f04b1146ff137f71bfc8dfe9168e36f41fdf37f50fe906640577b24a83f122bbdb08cdce06fe2377d1b860fde82b08dc307adc16a40b4c076e03d20ded5bd2c14950a0c43720bca25be11f4841804178106811d6845a0483a16d8575411a5bedc1490233a94b86f3b08fa5be5852086f3a8d7e4360219a819b40cf7033c823ad08b408b60a922241d0832892211f486c94365236590d98866a066b8336819bc067806938346c0cfc08eb422d022d82a488907426c81064aa7c3d390af0d7260f4c917e4577906c827f027e80f42b0be0f450dee037e36d3869f21a850cd40cdb067b819e9b584dca420041e996f4287a84577b7269b7a0fdf852d840216826114615dc183a1afc86c043350336819ee06796d610aee5eb10a8745df05709bc41b4182e1239190e4886d206d501b441c9c07111b08362985f5055c838b241cc2e1435a90d6c866a066d019e019f449ce6ef6910e6da9043c08a105786b9d087a0c0908fb42e1249891c8c8725436901b580dd206e1022922299088a470e121c856028db04005ba98dd950cf0866a033481021105cdca6080088ef4477222d808b404640a8d053a8642e07a243d42dc900a280c6b02d30206d20588420643d0400440f8dd1411de88ee445b011682a3407a14a750c85c0a1207a842d3322e833c219e90cd40cdb033481a846e7410221a7ccd760e709d3803691b7f857782a3855b423e90a4814824364a36590d98866a066d033780cf0066c033f023bd675623ba0b4c170a0860881b48118db790b014c78447360e8368a1b510da40daa06df037680e1807150723037581c4e371647bbac9dc3da444390b4c36f15b88ac33c67bcdac10cf48cdb035082bbca63c23e96dfa06414362a1b212508866a066f011680cd20cf7067b01021120e919d293f08fa430c047a12428127548cd0ceac905c2bbc2374d9b215de0545438931ff11dd07b9593b87b28647adb7c6cbe06414b4a030bc0c989a4b46cb21b310cd40cda066f019e00cd8067e67e506c54364259150cd40cde024f019a419ec6fb61e9e87a642d4102c9b0807a684bd84d1847d230bc0a0a0bfb032b216c5195c50b4783c4674116c35d937db0aee1e9d36af5df109fb023e223dd117c08bb1765a1b481b7c06e2038601c406d688daa036a057715dca8a5b0295367886eb01ce86c4e90082af1119d619b0a5a08042510111ee9e270e7108fb4324237580e48105845ad05be83d422cdc2cb8d9b26d26846e046d0206d2bfa090e4374a1ba90da40da703728371c1c3c2ee108f9143f11ef040045c322af961d8157a11f6864842d701fc10b848a7707232391d0da40da7072701c582b1c6d060b848e46436903939b14c21e809b0114d583f159044fb366e823e24529087808760463a43f9765c100111ee914a423714119766a407c783c1905185c0618490108fb437501c58121c891e0ae10cfa4848a45bce9f4251c783c27f9afec35a90d6c8d6f43350336819bc0678067d019b99f9453003d34589063f42e190c908620061f14b18388b0e09902a36a80e740e7b1b2015c882bc8c3782058910e06d501c45b1341921191c8646461f1448847da19210b7205ba032822439187c6c6614fe162214ee16220c908cce0332865082e1242902b947c543234281c292c323d1afc86c04335033680d920d8e5da10a770ac7221084fdb155820022e19157c855e429e029e861f42e9e0c5c0590465d21ab919b4367e61c88579221d08fb46eb327e99278650991d326a8b2506a685b50b7f84970ae782f930569868840082d88656850b890e8331019900a4405240a4121b251b2c86cc43350336819bc06780336019f80f4c87a46bed110e61e70e46439221b481b5406e906e7341487a383d681eae07a507ada1db81dbc074903d481e3816ac25ff075da1290646e84fe04ff01e851e0eb3f24427840951b5406d4038881ca062060f4f445b05494475cc4f0374c2ff860d42bdd91bc37581bde0dfb039201cc05d4c243a153e07a4078d8d72516841b940dd8d05269d484d5026b026b8148c0a47051b814780a400ebb43b703b781e8c074907a381ea41eb40f5703c701e941e7e87a042520d521109e359d5a3703c1d13fc04fc04fd83d6d0f4487a159738631c692e0aaf5a0b220bc6912347d42b102b399a5cd1b8191e8f075aa68d5fc1eb6b2e71a4e83d3d14dc0aaf42a302e691ad486b64335033680d8a0d960320a1901185c061a032621e850c52062a03d421e89169cd28a0c72066802d607c956abe0b9a42f1015186ad80aaf453703d3d682cb11044178313c6740b4cd45633305869f234fd0d40866a066b833680cd20d1a035d01b240d0a0d1f0360350b86b521ad90cd40cda069f035f81b2c34970557a29b81e9eb416420c820bc689c07a859efa8915a09417f014de3416420d0cdf4557cd5110bf80a6f19be8ab7997c234f91a7e86a04350ad0780cd40cd7066d0336c1eb68669067b834681ad406ba036481b380d0a0d1f0360019e80cd00b9a42f10d46911dc88ef59fd8c7fc67d60f4f43d421e850b5204fe028481021119e07a2428a043ad89dc323d1e0e85ac04ff0d42d643886d4514c236a8189e0c1745fd8193119748b6a2b910c8f42a30305d17f6064c432d01021095c34f00d1681e89629085140286014242cdea63243d0a36a8087404e24270a1b640e500e6e030a81161438c316d7734323d68a08ac6041b8847457341db8694a884f1a708d38114de0aaf420d03d18aa443d190b043d1820d8117e075da3b780e920f4703d483d681eae078e03d283c1d094834c01a5b2d31c47fe164a06b501ae8173485461a0b210645e74542d2ad48bfe060f235f90cd40d17693514824364a1b291b2c866a066b833681afc0d4e035b349182042106808320aaf453703d3d40e005aa07ada19a013fc060e46bf219a81ad406ba66130c4f179d0f4610b032f885630c1a99352407d293a40221a0c0699346905aa19352333da08428d8692c0aaf420d34168537853b5682c84b40417899b909d82e690a8c0aaf460d22b18682c882f6487062a032021b151b1c866a066d019a40d4c0d6a035d01b004246d0665fe0323e1b7c86e04369036a80dd20dce6477071c471d21b481b4e06d1037481b981c8ecfc2191e917e4214019a519ac866c4337241b10cd40cd7066d0337809ac0d3e06bf033ac1a9c0d9606b78d06d0aa20c1745fd82b3c158c064c5980a2b9916de1112221e11f2182e8ac615cf0c8f469f035f8686a343f05cd235ad1adc8cd7066d8356c0d540afe082022dad96cc323d182e8bfb05630193164868c5a06a7a2f3919b435de0d948d96466b833681a9c06b605cd2c90d158c305e11f48c1746bf219a819ee06803f590400447da229908a48445021102439123c11e642c0852065cf0c4f0c8b0aaf42a302e690bf8305e0bf8bd3e08529522081105aa647713e31b7d0daa06e73059820022e1920108738439d239dd0da40daa06d781b940e3807310376011f10f1c315342300299c14d605ce03128588853702add1a7c86a143350336c0cd20cf7033d33d584772cfac477c100111f688f7423e289d5908423e908b246be0c9086ec46d7839dc67ae1942187c2c5e145c088e02dd0c4f449dc19210e740e7b19eb819410a180c3e18d006598647a196996ccceb44774241d113e8440093108fb46eb037bc1bf6070a039101cc02b90b3c60487228b8fcac23ed09080a17609d08fa447da323d0c908b2e42cc216e80b720c4f048721941121e06510483a905c326431980b72165a0e740e7b19d50c17838c02be8816423e911de845a235f0c8f432422fd817f6064c432d059bd0ca08526061f0659857b0ce41148e14824364a1b291b2c866a066b833681afc0d4e035b0c90c1734a13b1e9d336c43b70ce0c64a4866a069f035f866c60f4e420422a38155e8acf182f0f4e42fe029bc66e089ae19bd21a8119b406c0182f08fa4557a2a380810866943350339c0d48086f448d056890b00cdac155e8a8e4405334f1e9d106c08bf21de99ae0c9490cd40d3e19aea45f919ac866e466b833781a9c0d6f64a11658156f33584335035f80d8ac45a0cd2117e10ef21a810d428cda066d81b001b1ec45a669a0ede668f04f603b70cd141e0e89fe19348f5b83b70cd0965e68a46029032a3997aa14801e0eb301199ba34f90cd406a606b50c90c205ac9f665f0884f199703d6d6574b26a596c216a814dc3d3e11f485ac19818cc54155e854502a301ea117348d6a46b5a1ad90cd40cd7066d01a901a9c0cfa02b4acb300ae8890745b502d7c62703d3e14dc055107a7a102115ce841906a72353d19ae0cda06b5835dc17348bce42f10313d888419a81afc305e14de1472155f0669466b219b90cd40cd7066f01a901a9c0d6f637b0ab7455b229bd966cc7103074c82c3234183965440d7e4360219a819b406a606b501a8064860ab745378b9a869f21a810d42866a066d0336c1ad406c903600363c0c80b2ce4647a18a043e4305e155eb2cc42a301a910d4a866a066b835a81afe06c6188b0b9a8547328e8647a2abd0ad4854602fe02fec17348d6b435b2335c19b40d4e06cb3287820021b501c76081b42308b17993483c69656032b51751b08882d502d380fe88fef45372f77847d234f91a7e866a066b833dc0d4a090744878c1f50b5407f445373285994ca45f90cd28cd643350335c1a7c0d4e1946a1544573cca491a7c866a033481a9808108a8e15cf0ab7455b229bc2490054620730ab759452ca108bf42add155e85466507064c45b7857485af85698812066988bf215440cdca8010ad5227510372484121d0d3e469fa19a819ae0d6a0352ae77847da21e808a2888e02b002439142e049142e1215c115bc860205870a879751b0718647ac9310bf80bfb1929219a80d8a0640592c02e691ad686b6466b833681a9c0d96182805748647a15180c500ae74326247a46a741a981ad4219315cf05b9051783198330cc71060bc59286934c4444020a160030722ad90d8085e42885054615cf0c8f432627e7d0a202ee8427822c698afcc54c23e4ba8d77bc36a80da8c87261a6155218709025820021ce93a708daa042d8215c926417091c8c8e474392a1c990da40da7036b036bc1bdc06fa03708385c131c845152fd0a5e84f5a36a8382c100110acc862217e8a7f2565085a103709fa027f0f7a8311166b83232c83c647419196416323a08bcc416170c86484633018d186042e190c908620061f02e9d0c641942170c8728073701919191c8634209b0468081108fa46b521ad90cd40cda034c833e8233a4bae08008827092308fa551824244634c060e4483a35f90d82888703350336c1a1e0d17069b826690a4a8a0e097921f218370ec6457b87d983600367c1836a42642fe02f185cd423e91ad48d6b435b219a819ae0cda034c835f80d180cfa0344014951836890748d68221c4cd423e919ee06800483a119824c435f91afe866a066b81a981ad406a50573a1518173485fc215108fa4647a1358208e9091124e235f9120e8cb6033501198110e52fa187e0c3e03d0a3d3d116c0b3f053714758523059948cec35bd29d08cde0337117e85fb0c17847d232e91b3c8d9f43682335c19b40cde066b019f00d2806820483a1198093084f0441b84088324217091c8c8e4743690369c0e700e7a032822868187c277b218b04dc09b308fb432422439118e86ec46d7839dc0ca08c3e0b1108fb46eb037ec121c8a2e044709a78735a39bd0da40daf036881ba40dd08b2e11f485040483a2dbd8b1ca6a4804437fc1c0c09b7139d119d0233012610884102209e08bce441d08d68324237590dd88daa06d7843151ceeb32208f8a38c11f708fb4fb1011784874411d250a6a9e135e3aee191e8cb7032e01839208416425d4607a0428a0bb2814bc88f74887870a8816236a81b9cc3da106e11120de086d248ff0c6b4431313562470a07138d22450ae53059830d063e847da2dfd0b74090e422f0ba51486c373987bc2dac0a9416421c6c0e3b624906e5437321b481b4e071a071d0160458b410011ffe05820230040b10c4805a2458ba196509d08a9f020a82b5c543419050bac305e0a44c3a211d4852108ed09f661f322980200223ed4430a2a006d5023dd08f88dd6022f022fc121c88d710370b8658620c3fc52042afa080095895862014f80abc8a9a1037127210b7128f9872011f108bc7dc26188323a61c815520886b0e08647a19240bfc15bd0c190a9702a602e9d14fc206e0a4814824364a490ce9dc10010858042e10370daa0394039b98664443439441ca01cdcc36a3c4e1ba613f4c332191e8c9703ab03bec284494b8233b040048870215c10b6206e0cd406780a3b14ea85c32c31044b68c8e42af22af90bd805e0174f14f3170d06404320a3158a1942e9d0c3c1942116c73aa1e0e89ef0f451152440d30b703c4a16787efc2cdc0b401e2a15ee43e611f69f6c0816236a80da80dc606e7039a808f888f74fb80c205080088fb43242917d612888da0ae9011b0126c08c742e0a10441c8e8da707070c25519340caf139806388fa98a1b847da1921121c86e9437521b481b4e0e460390817050b2a065e16f52ef7183ea15d820588daa036a0373983fc29792b3a599a3bf00aef1d8f30711eb70cc6051d014902904ad754364a2d7c10dc066a067f048e85e70b9a83320bfa10b04306b078d8c17d82c423ed448a2f0060b30c8f46bf235fd0cd40cd703648366c0c988bfb545f07a8459d07a683f4a2ce87f743f3d16741fda208c10020f582fed60a50530029883e581f7e96720f4c87a4609f0cb60c990f46609b2ea814bd08fb58212118008f886e5436901ba4121ca43d42848acf17f4cbfa55f3e0f56026b026b81d76876e03d0ac0453ec4a43d4fc7036a80de40def06fd81c900e60302e0fcb07ae8286059bd0cb40b7603d02323d111c2225049da771008c8046c060bac0580c988bfb061783e390fd886414316015140d8a866a3edd06c94c63819a81f1e86c55f390400447da24390dd286ea46eb21b481b4e0daa036e036f80dca07080723037e80e4206d4023e223dd117e081b4237010880848089f443fabfcd5d5204d142620a5e87b7a1ee55f3abe720c988bfb06179328829003d180f4c87a403b722e18647a1db85fa08b9702e60307c0c20075803f4a3f9d51d20c7b4362a363d0cd40cdb033481a840ed4af5703f7229b8155ea02b156f2f2f078d8bdcd135c051e03d203d180f4cafa242c603d3d167c0400447dabed45e6686d20372811f111ee88da0237024391bac8daa036a08b3040dc18680c8286c54363219a819ae06a803428347c1aae0aff1799a1b480dca047c422c0161509c88538095d2ae307ab0be795eae3aee5f103d3e0a8abe5a191e8641432027531185e0629250f06c546c7a19a819b60d6a067301a84155e8ab64537810a517348419062b126783d421d205efa0641432023d390c520c5602a2829b84d4e67aa1b1e8cdb067301a84298eaf7608530545155f05485c170418020c84f08647a3d185e9c2ae317ae214c00a620fbf03ec23edd1f748aaf4ae0834f90d428c1e43350336c0d920d8f0320a19010ca458925616af5657ab81da04450597615ec7a7e43e807e447e783f1d2b8224d6060f22fed2404100111f6af33436901b9408f888f7422c0236808dc090e46eb236a80da8081b445f0bcdd0a600a6603ec23edd0f7c8b3e4ad928ea117083df91f9eb12a11f686e903780bc804874148009f404f8078d83d180f4808fb5786a36a81bac06f204872bc8055c621f40f4d040045c3223680b7408f751fda1b950da4070e038d01c781cce05800597217b05e1e88470a9d093b483baea7820021b501b9c047c447babc0955c6846e046f0206d117c3dea43e89222445019020dca8dce4369036a80dd20724114c890e825704e2857b9e9f8200223ed51e2102c46d501b500dc80dce070f81c4408f888f757708206d11ae75d20c1c92854b17096a179d040045c32206d084aaaaa08008409020a0562415748a9e446d02378451298212ae90c8f47a7a3d390f429f9c0b2e018680c98862a0c7d160b0c9104f80f4506641eb7240211f708fb423601450918c100111f6890e4374a1ba90da40da703710371c118e840908e30bfb0cad072117548a5e9757823ed121c86e9437521b481b4e0706072301c85756c23ed126cbaaa0c90846011908a1b8ae49f6285bfa89ec32441454637c28b8fcb41921195e162a11f6848404878b315198c0cc70332028e8147e0522052381490599422d057488f5b847da247c0920b54a59b2ad3316a403d585cd62e76174421d605c941fa60f4c88fa4647a3ffc5c9484320433824180900064c43652335c1a9c06b402ba22b9d0a8a16e221502e6a101c080f077f841310ee286c946cb219a819b40d1e035b2e63845d811f10dca8dce572b21b481b5407385c0708fb45c3265dd3490861502ec82e690bc40ba7572b011f11174091f4d4d06e54373237390dd086d206d3836a81b5e0738073d01c901cdeb8025b3e2df7023e21b950dcc8dce437421b481b4e0daa06d7836ec0df8071a039c038681c740e7a037001c901cde05811700218545c0607ac047da2e190c90ae1f42c4a30f80c400b7f516b21941174e852602480923c5a120cbf157f064697048b8701e8c520a0d928d964335033681a7c066c1709214c00a6227c9155f07a847a7a2cd808108ebb42a402bd8155e8a6e1e9d0c8f4253012a01e4c0791569c04e2832421428187eb56e170c8648539801915174ead0908460a1d83632194211f488fb45c32323d08b008ba045d81178123e091e135302e9d0bc42db116eaa14041e4c0f9607bdab7810c2a2730532e076084e3234791a3ead3743350335c15ec0d6a06bf81f3942762e6a191e864856d8819310d928d964335033681a3c066c035b0b7095b7686150862a9cc11b5422d6464d242583c881ef80f8287c053ff82e690a707ad209c884a6169e02e690bb4040843d423d3d166c05484b370c8f47ff8307c0c22061207c3a3f9d4fde09c6434821a4919b40cde06b301ab00b088585453705b4847da2e19191e864854d48a9885ad88458045d022ec08bc091f048f09a9851260ba7431a09cc10c8ca452430a832b80bd20c9a14462a0150da40464046f09fe11b7c0e46044fa2dfd08800b6a07a30b5d50c20061207c3a9d503e4c23e9191e864c436521b3119ae0cde0340819f8fd6411f10dca86e646e721ba10da40da706d5036bc0da20ddb073d01c600e480e6f0b068b56852f49e10328410010c908b7f516b219804ef62a2e11132805823e21b991b9c8da706d50376c0e48160d092305b602a28ae6847da19211c9c8e4f544081b481b4e06e50384039180e42227e08f90530029883e584f92966e2c9019321a3c866a036481d80a41415e45a428e4e4727a1ca10e5486d206d3836a81b5e06e50384039180e420dd606d7011f1450c23de59fe86e54373237391b9e86e8513d21b481b4e0daa036b036bc0e40073806ed838680e1407240389039bc5a120a5e566c222e9683419211434144816ff08fb43242247c16fea2d6432f0a215191423ed170c847c447ba22e808bc091f135302e9d17ce2cee436901c300e200e6b02a209878323410010c9086d1037481c804512081b42120109459c00b7f45bd232fc0cbc99061c8e872446d3836a81c34071102a20abb922a27b7820022e190c908526065f019414c400ba75398217b017ce0c3e055da9884248c15d8598e8b42187e194248a827b7558508fb432423ffc55ec8a0602930247c0a140a17050d01240491e047c4372a1b991b9c8dcf437421b481b4e0daa036b036bc0da20dbb037481bf01c4c071a038f01c801c9c0738073f81b601bb60e1a038b038e80e6406e0038c01c900e240e6f03282196857be8a9f1647a26b81ecc875e457ba45487ff8b22d0aec24544c45064847ff8b1d858c487d25641a2dfd0cbc89ea1ffe07d247d723ded2c1a04fa02c081f41581c165c07cfa1868166e19060c908fff07fba3d9d1f0ea4544b0682dfd0af2058107f7219780fdca27a05ff0b0380ffc8fe7427d02cdcecec19215892a4544b0682dfd15ee0581032f089e825c42c0e078d81da0550a2c4c43c123bdd1dbe87714b2e0537409f475321daeab1c1d7d165c4b090fff07fb01d541df40f3a07df03d990f84840045c3219211ffe05600b2e0afc40ff884fa12c22b02c0f74ac1342c60b0500b448582030d016000c7c8c4f160f03f69583e2ba94303032fc174e8596429e015300ae2881b45df841682bd08a68647a2ff8183c8d7e46bfa19a819ae06c906cd89058326449a46afc3ffc0b020feb459b81fc50b12858a453d8625847d2323d20fc10910483a18390a22088706bf21b050cd40cdb068b81a980d920d3704cda19310a4a8c2f0493818f915d485e5058d820ec54b41001170c8608113d218c8174e908c02fa032390bc005e102b88105815768abe440da2bed108e227e170c8fff15c0a16302c1a0ff607fb81d541df40f3a03e903ef81ecc87c247e7226b856e22bc415a581ff118cc0646515022f3c0bd404d215cd87ba87ff8ae1c0ff88b3e027d01fc5170c8fff0304015802cb82bac03dd2a3110890ab9b44532313c0c6c057c431f22e9d14fe0615162f0fff15d405788767c7e3020041001170c860802bf215f1113e8446040da1500162e8571420b22efc312c10010c1004ca08dbaa3110890844946bf21100114c88470211019a80af88599435101a980ac20b6a055f857487ff818e418cc2b0642c10a9905a343ffc0b022b4607fb03fdc0eaa0efa079d01f481f7c0feb47b321f091f9c89ae15b8215d92c0c2e191ffe2b63459d02cd80ff887f142c521880174e8632032322ddc88643ffc569607fc45c32158016ee2b5742c521880174e910c0319064685c323ffc560c87f1431907c88174e8fda4846015c50bc00bba191d04fa10f7a2e1c43f885fe49010648522a22dfd0aec065e065f8ac14560c2ae3159da26b879fc23e956662b2d420201014120c075810fa0e9f829803e581f7e07e007dd27ad03ec4ac2d564c8f9f47af23e693b4c8af60ec12b14457b0ac6856429d950f2d076e10f608c911f9e0f7e4b2e013e92c241ff91fce87e947b3a3e1d09f476ca1dae876a078d81da00edc21ec03f223df909f4571e1e6c07e543e803fb81dee8b863e642e1a170c858942c52a6a90bc006465150217a809a40ebb420022bd8113e8a864204844993e32a26c550422d0556d8ab8d08bc047c4a2021b950dcc86d206d381c681bb60e1a071d01cc80b027df255be0fef43f2a2cf87efcab701fac8b360fe90b3a2b0b2abf1567aaa7c0fa00fee15680ab290aec143f023e27a943b34135955ec3eb80ffc2ac215652135955dcab2115eeaa1621f205c2452f239190da40738557105760a1f8929c23e41178551e11f20f72aab90ecd07bc476ba2bdcea3c100111f6aa8f023e223dd117408bb022f0247855102a9e1375a1088554e3d6e0abc8aba45dd0544954f83f7d1f1e87c1430d013e0552e865151ef0b371e9f06484815214581b540650439101c91191419210ca0866005bfa1c950dac06e1044faa858372a37390da40daa039001c9046448b5a1ff487f6459b87f283b2a3b5d166e1d9a0b18288114d48a8b508dc08de152e8a98814bca2d05533222e808f886e646e72369c1b540ddb071d01c90545c84004248a2dfd104c059505930162552aca378533ea5ca1abca61d1abf070a546e236a811740dce08f90e2f438c21b481b5406d1037483738451211f22bfa8579151a019210c10065054b9222e808f886e54373237391b9e86d206d3836a80dac0dfe06ed81cb80e640e7a039201c48136e049145bfa21ec287005941478018140c4c19660c908c9a146f222e93b447714647c30bc32b452dca1fc182011ee86e54373237391b9e86d206d3836a80dac06d1036d036ec1bd40dee037e037f81c0e0e0f038d01c781cbc0e6706ed81c081c340e3a0399039e80e140718039201c4814bc850e1168250fd0aec29d913c20a5c911740491421f010e415f4840045c3219210ca0a9724204822e8111e04914413021ec0824097b14f30166151e00abb42c022e9d162e85ea05e781890134c09b64ca10b86430402a5c174e8c0e14ed8146512ec09ea44db2311c2744145012ee269a08008b86432421820189e0cbe03282194416fe8b6a02c902c9c538888ba0248a10f808720826057d22aed51e059260800881b54e022a7d4d242e19535428e614710a3a453680ba7463702f680a32884e42230ebb85c322e6c18de851414d6a13584924323e0f708f6e459f07bc822f1f7c839c289610da4046e037288f794c48a67c11ee86e64df5a99c8200211b80b2a9c4a08008b864372a1b991b9e943f43690369c0dac05790368838680e24081b42a60a3c0174e854402f40abb87ff8160808bc05a2423e251010d6086e646e722bdc19bc0da706d501b201c74072405bfa16481dae858a430a818902b2018fa08008648547f823dd0dca86e646e72373d0da40da706d501b580da206da06f701bf01bfc0e070707838980e3c0720072b039780e700ddb0381038680e2c0e3a0399039e80dc007180392039681036865054a52a52149cc3ffc528a1ff2287e8af7076ba2e191ffe2907149c83f39167c07f1422f0a434174e8a9b02de0599820022e190c10143f45bfaa4a80922845e144622a6c108e0ba7444f8459c51be2bea080088fb45c321820123c290b04bd8a45451188a9b042381098174e8c0e04d301465465289b6462381965177e13a23ef88591148687e250c480b17432ca2b6c5434459c188c2c5e0c10087e043b8afa82a30ae682a60a2310b32845e14808491853d8ba782de2a3c4f95410011ffe046e040da1b51448a0daa147987aa947a8597031f4323d0c5477162058a8eb457b8ebb85c32459c157685dc05db9b1987adaa38c3d341ff91fce8b3e0fd30fae47cfa2cf87cd42cf87a7c3fe91f9e8b3e0fe50600297b0648465f28d9820021c2120661c2a08008648545f023dd0dca8dce4369036a80da2071e037001c280e300724040da29790cc0059944238153016fe0fff030403b3d113e8452421e057c8200223ed1ffe046e040da1b451b4ca24503690369c514c8dbe037281c201c8c06de02ca011f114bc891e051782dfc0892089f1d9f040043242a2310da406e50384023dd14bc846e03300a26840dca1b1168436991b56a24506d381b581c7c0e37294b04004735a39bd0da40daf036881ba0817c10010da2071a038f0206d0b00046e0b310b86431a0993450f02e9e1c9c8728439521b481b540daf0372837581b5c8b2e0c3c269f0c8b064846e728a811b540cbe21d50b86464729cc0174e8bbb29070b86432429edd0aec284d445d011f10dca86e646e721ba10da40da706d5036bc0e400e4e039c0376c1cf407180392039bc4f08065053bd8124516fe8ba7421c89de05bd419214d4c2842464d09a410c6423ed1229229791176066048530400447da2e190c90a7cf5402aa01911bc046e137f8206d0da286d446d7289140da40daa06d781b941bcc06f9038601c541c8c0e6b071381ca808f884b105bfa2e9d08b0091e02ca817884e60a26602b001854195c0a8702b8813240f44a70a478d83d580f4807ac07a7a3d390f428f3f44f7029b8135c0bfe05038804112b492824fc63aee170c88f7536888848372c33780bf853860f828b360f8108fa467b83568120e85b60b210400431a011b80c8c881b45f389fc13f6c287c4ef49f6847dc3f9d166c3fba08008608057d238bd0e3286d2036b01b440e4007253f3d0400447da9f701036a7a6448f09b5c23e41b4547e2369a0da286d44369036a80dca070c038a8389c08f88a87048f14bd8324219414e0a873a537fa36a881541f611f6e8b361f752619516829e6d09ac09ae13d109a980c90a7b8464d09a410c6423ed0aff07a093db26b78afca68b93d109b451d76840053d183cfd0f40a7a6040da1b450da886d206d503798202604b1494d0400423701089379421dc79fc22e808f886e646d38376c1d7684390923040053b9210241174047c4372a1b991b9c86e843690369c1b540daf0390039380e700ddb073d01c600e480e6f0a1fa9e090c908c9a45ad0b864324219410922943e13bd89de45d3c18782118196646448634113d14a485c3231a80c8c85ea13d506485345a15d84d4c2766464d09a410c642452445d811f1484e373a4d6ea6d1423203c6c0e9007ac13ada40a911bc0daa039126d2937f89c150ca20f5603b7275585b5a40c87a3275284e329aa04ef410014e6a85300298829984e72863402370206d0da2a266112281b480fb08fb74372839ac155e847c5398234fd08b00615066b8355c2c2c9b5c08f88458022f26e89387a2a7c484a272f12d626eb88608b868200223ed0c90863402370191510368c3e065701b450da88f4f4369036a80dca0de6037c81c300e2a0e27023e212c4150e0560048f013240ae20f3f4ee78f4e840da2dfd212c1b46484a07a645f381919189e92720800881b5375a18d044cc1e9a0c90a63c4328211780e70a20408f90648445d811f10dca86e643690369c1bfc07380381026dc0ca08c3f139f089f46df21b850da406d6039001c94a56c10011036925508e305300298829981f6e8fba52cd81f6117ce2425032323239189e0615058fa16151ab4866a1aad06e546e721b481b540720039214ad82002192111ee86e546e721ba10da40daa06d781b440e34071e039001ce00e480e6f040da194116fe8b7a431a09ae50c8a8c3e0b010634054d859885c322e9d1c9c8e4f439421ca90da40da706d5036bc0dca0e460390837581b5c906a22a2347a28382abe170c8b9b1348098c90c3c269f121286459326842300cb294ac039e239e91cf686d206d3836a80dd20e67037308f244c9e11f20c908c9a1214232f80cbc90c608008b86432427ca821f21578052f2206d287e047c447ba22ec08bc0422046d811b8205885c246d5039191c8e86f40394039981cd406d206d3837b80df80e0f037d099a117362218465f063885c321921174e90c5425885681195c04c9064d025ec48fc8bd648f504004735a39b91cde86d206d5036bc0da206e003740206d2270227e4652146611eea2890c7104004735a39bd0da40daf03688399c0dd0081b447ba11b811b618e217ce064645eda39ad0da4395a170c86484328298c90e70873a45cd81b481b5407312b4104004324219410e708739439d21b481b4e0daa037281cd00da8102a110c223dd444c18e2114c3b3e104c15120c3c05f4191d05ec1577066a066d01b240d8041c61ffe257d023e21b950dcc8dce43690369c1b540e4e06ed81c081c740e7a12fea14800f54943f42bb03d180f580f1b4c050a9b109d07a403b708b841d768af70f4d0f1b12daa97e51684267825f450fd0aec25f244d7012451e7e88771d7725eb4298014c40a640f9607df81f812d44323d4bd08c1f3b1325d4447d2323d13fe050207d38124545aca5de12e387ce8b2e019050c2a259a032ca3ded09d084ac02630593c7af4973d1df622e107e7a89743b44124545ac843603288920124e425c012e222b680cb286153b130779117083f1d44ba1d921ffe05fc060f235fd19ae165c035281ac80c828ad6430c0b6787ff81e081f5c07fe03fe21f88287e857612d5a43f8417154884d703da94b183b5e4b3a07da4248a10d84b408bfe07afa21dc3b1430790ad4928d1aff057903ec28580557c2e190c2a061a030c819651f3e8bf6058ba307922ce0d7e45d3a19a80bc4457a10ee1246191e8d6a036481b3824102e6a185e0619490106414320218651ffc3ffc0af00fda4d698ecf847da1160117408bb022f0247845a08f5b52a20951d09f4255212b4895050a600a6607dba18680c8291530b0b0c8f47ff8307c0c220612032503f9d0c8286c646c72335c19b40d1f06ab81ac80d8009c642c2a16110a3c05b442b20159860f4323d17dc07f2430d019051b1c8cda03600305d0aec1ea50ed10f8707c301ef92a0c1298095016020f3324d1075da7a9515ec0af7129b2148009f40f7b03b8887f47bf4937449f824e344d7028dc0a3c07a15296019050c343d3e11f486c54363236391b1e866a066b8336819b60669067b834680d4c0d6a035d01b240d9c0685068f81b0019cc06a105cd2305d4a2284550ae3077a847d2323d4a080e9f03f223f1d120e861a05fd827190c9884da462da4178647a1518156c9917425701004345421230c9924e144d70147849da07c047bf23dfd0c30053802fe01905255686c644ada335c342c18640c8286c646c72335c19b40d1f036001391175e305e0edc23ff2cbb24df430c9d8983e021860ec4c23e9191e89ff028083e7d1ef6861a348b21fd03f221f951f8e95c121e3040042bb055e00b84902c4f528206d1c8c8e4746d5020b80da40da70394038980e2c24b005c3252790ac024a8475f215c109f40bbe05d3a178817348d6a433501b140c82861a0ecb1590075f218640c8286c5433501db80cd24afe22ac527a3d4a3b5e0dc00df603850227d131c899e14bd0bb6427221ae519b61a4611f48c8f4307235f90cd40cf7036481b38120ea4260c99060e520604aec6bf423ed123e0a17023e225ed0dca86d21bdd04f8027d08c8d203e3dfa0c908724039d0434c5bfc7e7d008439185bfc100111b6042404d30519820022e190c90847c447ba22e81176045e040da1709205888db0723236a80da406e40733039b8443086e9037e0383c0c8ca42d45e789054193414660800a4540816236a81b8c0dce1226211f1481004090fb808c7847da247ca204909c1b9c0e660737011f147b0191608008b86432421b501b9c0e660737088611036847c4322a2e6c195e8b1e46488af71daf08fb521b236a81b9c08f7424d024d9218c23ed0e140724052f224e85bfc29791c2e8daf03930b7f85c3290a10c8a8b9b189d15ca08f9221846d522d6851324178735a39b91cde86d206d5036bc0da206e9039001c900dd0047c447ba8a24a56c2dbc65d430dcd544100108f888f7514488b15481c0422134d0400421204718307232e9290035fa0b60195a11f6847c4272819151cd686d2036881ba42ba4243a189e223a0b2583d5d1e6c23ed11ee86e5436901ba40e34071e0487216000b742cbe0da40da7072301c84a56c100111f687084384a1c290da40da706d501b440dd2073206e7039b808f888f74322a8b1c103688d70487222ec08bc313a1b9c0e660737040a9459011f211ee86e54369037f81c0e4afa466c8528052b03d691e3c11f1470423de20d807a9020022e191ffe23b642550255c1e768668080423cf90e72a24606d381e490e08279e11f68c8f51c008b410cd01008439c21ce91cee86d206d5036bc0dca06f9036a01bb008f888f7422c08a244704238507f7a1f2944bc2290062f019311fbc8b9a46b5219a81a3c0d7e060f22fd80ca4065502ff03da9471407c44ae9022ec487427b809c884ac0264a21e876bc891840208c561f1f08fb5148902a87ff88db00f548668080422d5c0b540b7b03ad03f590fe8a01042f208580155e84084537020b81dae94191fbd0c8f431c88918402085e4062b018a00c1ca1600326235f90cd406a211a4a402116ae0b4e02d502dec0e708739439d21f951d4c0f8f47efa1b481b4e0daa10dea56f51b7c0704036a017f91a143ffc0eaa0feb45a7816901f9ca3310fe31590519da100111b6046c040da560879fc100113d695f244230114875dc3d68465a87a907ff88cc03d5486cc55b42d5c0b5822e10f4d07a903c723278483a287c810c23dd285427aa45c022d0518fa01091708fd690fe87c6832423268a56c42582e0c178846388c571eb722e107ada1001191e8648462b018a00c9886511179a8c01460408f74372a1b480da2071a038f01ce00ca087a8517a816e410368b2f445f858083d4223783d14192108f886e546e721b481b5407380392019410f5085b916ff05b902a605998200219210f8c87e5446f023dd0dca86d2070381c380e3c07380328216e40a2c059944f5a10982a742a7d0fec8af1459e22c950082178818bc22981150023dd45121ea20c90870a039201ce814bc90d716ff0fff0f550dd646d508af510c422f83d0c11f1451223de457c11f20c8a88bf045f0c4e8200223ed121c8471445d0371d3b00206e454085e24021201042f1088611b5406e006eb01c90453022a0023e223dd080088fb47ff88aa0103688ba113a8243908d81f22080088fb42110235c11b6090e475fa247844fc2e190dca86e84369036bc1c9c0e6f442b05ba16ff0b864368a36b90da40daf073581ca910ac11b1124c323d44bc0c5e032622e6917f6142e1ad50400447da11b9125c100111f68648513a8206d11ae046e04872247c16fe8a5e43300b7a8374289bd1b5e0be707378646847da11f111ee88ba0487224d85bfc2e190dca86e84369036bc1c9c0e6f05d3a17d032342e190da28dae4369036bc1cd6072a0a798646862da010857b902c82bd15d387370886117ce191a080088fb439c21ce91cee86d206d5036bc0dca06d40376011f111ee881b446d022e8487411a8143e543a18ae804211f686d1436a21b481b5406e506eb011f111ee845e046d090e827b027f809f809fb1008218391afc86c04335033680d920d8e07ada323d18ae06280320a48b87bd431580c5287be08dc206e11f6864846eb01bc80e140724039d01941145e05b9083b829792c1a243a170c8728073702e9d0c8c85dc0c8b0ba743690e4e853b817091c8c9ad91c8f062202300191508f88e6f46d786e88278a28d84efc1b48372c196832643079251e86c04214a336833943d1d0fa430793b2e06c0466d036380c8085e41038141b83a401e950f642fec326419a80d442afe403c809e42c0106c43bd0c8f50ee22fb817de0ffa460d219901afc86c04335033680cd206a010ee851c855b480acff9c86a41eb6866410dea8719439c854610b001839155e8d7e433507fcd0d4441d242c0106c0307235f90cd40d6a05cd22eb9016485b843862160156d21c142a4954885cd235bd19bc066e28e521af060f235f90d80866a066d01a880d40217947a7a80ac155e8a6e055f9ff38334a19b10cd40cda06bf0552c60f4160842b4217310bc83cf81ff60ffe076ba864843341482060f2506d1afc854622b906c946cb219a819b40d3e035b02ad90a8c2e6a430c94824364a36590cd40cda069f019b0156e8ab64537885f87ef430792836928f46bf229bc0cd40fde433482bd80810882e02a40498c7f7c1990183c941b46bf219a80cd251ca17ec216210b62199040208bae10b00ab787fd83b5d42cc0b9a46b52551c35b417f0347a0fde457b1b0590b00151855b434f90d40866a066d01b240d80550e402c2070079f03fec1ffc0ed7509d252090d9286ca46cb219a819ae0cda069f035f81a9c066c035b045f81e3485aa0f4fa2bd81fbca13b05cd2151818348aaf45631fee82fe0c1a8647a840842380c1e46bf21b010cd40cda033481a981ad406ba036481a8022fc064c478d216a83d3e8af607ef2848c41da2e6a191e85460204220bc08320aea465b0bce9086218391afc86c04335033680cd206a008bf03c690b541e9f457b03f790a8c1ff4155f210907ef217f100842bd82c94066906b5045f817348bfa3e4b0c8f4324883b041f88bf70a702073860f235f90d80866a066d019a41ad406a008bf02e691e3485aa0f4fa2bd81fbc8a6f405908fa45c3818391afc8d7f436021b050cd40cd7066d0336c0cd20cf706878345c1a340d26069781a980d500d5a06b381ae81b0e0cee067f81a141a2c0d1f06c30366c0d400d3708bf02bf81e3485aa103987a7d15ec0fde42a3010210830082f020c82ba9179ca0b5428d0283c0a0a09074a87016d8318482350a8c08fa4557a10210830082f020c82f3941380630458f27fcd0b6c0ac702b10241d202e8986432b2257912f484e004cda14702474824c1336152744eda25e83b1a898644dd82b3832b423e9143e0a1e0483a25e810dc261a1ffe1f25457b03f790a8c0aaf4204212b83fe6882f020c8158815d48bce432b230e940f28c5e101d2287c2dc423e909b4203f0270a1495091022de0bfc0bfb10071f258647a1990406a8b87090a07e7d0c9216620b31a19a819ee0d0f068b834bc0d4c0d67047d2323d0c1c8d7f436021b0519ae0cda066d81a141a2c0d3a0350036381a6e06404320a179018ac05e5062b81948185e0aaf453b2102112bc082f101d280fd202e9d8d44371316847d212f009980a2744978aea847d23ffc0a4a8aea449385b89008249c8406285d63b130c1e48f881b0119b406a00557a1068204423e91ffe091b16cf0c8f43262598d0cd40d6a0cf502e690c829159209306c946cb219a819b40d7e036281ad82396307a0a420522051d88031006c4095221e23de1734964a1ad50af61fbd126a4017200022fd1fc0079f03fec1ffc0ed7478d216a83ffe0aaf420d010212c9419a60aa21fc70ff627fd014ec8fde434e22bd824c4866a041711618563018391afc866a033481a980810882f15cf0c1e46bf235fd0cd40cd70334833dc0d4c0d6a035d0361c0d920cff069d036181b36040845cd229d9105e041905e7223e9191e8ae7457522b1c0ac40cb6032621959187489ee04df018c1091c05b6120f0b870537856cc1fbc8408457b020b8931459910cd40669035101a981ad406ba0364810210834082f020c82abd0c1c8d7f466b834e81b361fab45379443824c09078647a2e6914ec8bce463b818a00c988bfb032b21588573c3c1d13ec3d6e2408183a1036846e295b06c946cb219a819b40d7e035b10f285bfa23ed170c860805bb012702cde097b2cb715ce11f704f80c8109a7426922118447c1001170c8608040da2e9d136c05f60fbf81465097427aa0972084e42680bdb820022e190b14858942f007dcc0922882602b60a868324232bc0a14189611f69f623ae906a806ad1a29847da39ad3eb843ba170c86484647219150bd00c27032f0638820021b501b9c08f7423e2235c821c23ed1cdc8e6f46d5036bc0e4806e802e0a24d847bc100111f68b864324240b11b540dc606e701bd81ccc0e6e0ad0823dd08f888d7049b011b0093208c742e0a209c1c8c8e4743690369c1bdc06fc039c01be80ca0898f425f27cbc0c8a864642ee0c4e8324218c81976097709a906380c8b08fb448f011f10b8490d41b9d1f2147ada27f8783c29b8f5a42e190c909f140f7ea3098184e078c47ff219a00b5810254322a36a8737423ed170c85d205d303fed1e2e866802d6040951b5406d406e7023dd08f895dc4f52836f90dc286d2036b01ba40e4a158a121d08fb4f6387b5c3de88f0e47e321f710cd01ed93da31ee54334040211e3487f4439c21ce90b5406d206d5051011b7c06e5036a0577047bc7b801e3487f442d51e9f86e71df88f6c840b11b5406d406e7077e0783c369cb09c16a40b581e2611f68f3e43cd23c190cd005aa0816251011b54045e06e70453421fe08f7422921264487410010b041e250f5aa1028102e0f3e4783219a00b58102c4a20236a83d4a0dc60463a567428b855063d663c1e0a8a78f211f69ea347e3219a00b58102c487c851011b540a5e46e7023dd09341d74447da2478d2147a681ed4866802d6040b128808daa036a03738efbc100111f69e89480421ce10e748e774369036a81b5e0dbe036a01bb008a488a64aba821dc80ac23ed0c909e764242021dc114c8dbe4370a1b480dac0720039c038580e4a0a5e4f3c23268afc419212aee1942080088fb4324278c50b580b4e07d701ff81ff40fef4577879183ca004524aba879700ca09e62052f27770384423ed0c90893703300243934761ba611f68738473ba1b481b5e0708037602979126e243a0c909d38086d9d88847da19211b7c86e1436901b580dd20738070b059a04874192119341e3b07ef229b80a8a1d7f03de2135822ca1ddd2b53087a0603022991b7c8dbf4ebf81b481b4e0dee037d105b847da40b12880959d06d5024392ad20dce0374a23dd0da40dbe2bb90a5607ada77d50b4c102c4eac044381b540dc606e7038d81c7e1e0d0f0a83c380b00781a080088fb4a20277e1123e081603d821424463c100108140f1f47832285c0a1208c7288104004324277e00f08850c050b8194121d00c6602dc811492aea0b2f4211081b8a20223dd229a5772080088fb4783a16b0205890f90eac051011b54091f06e301b901b9c0e6e047ba453408a488a6424c81088082204714a2908c7881d94558a5e0aaf836901b440dd2405622fc119d02ac229b815fc0408423402c7d11dc89ef18bf0bfe0537051fd183c86c0466d019c80d400aaf420d04298b25864c8647a35f90d80866a066d01b241b1c064c4320a1901185e1db5428483d7c3b661eca0f7c07c1462b19ea8ed701fb81fb615bd0c1d0a6e05ff076743b2e8c1e43fb21b010a8a50c21f5c87d043e72199015de0545053702ff8251c2abe191e8c1f030801ff918fe866424df06640ade8c1e82530253c0f3c8f2f478f22bbc0cc805f22c9f08fa44c3a1309086225ea2cb819062c660a5e4a6923859088c06d634870e4648119bea86d38da68286058cc2ad21bea0b1ba36f90da4072028dd102c46d501b50eb9c43fc48741e38ea2423ed0b848e464392a1b480dac06e9037081149114c888e2387040045c3218200a500666080421ce53a708da70255025580ba20dfa072f947188398e7a887f07388787a16a03c4c16d824c411a4278430bc0c828c7e42f8018b009b404ae2bad1d3e0320a19010c3245623a741f9620588daa036a06fa82e1418a808cc0c7e4475a13784ef417c017bc2e6a20105b3a34061db22dd205a81fbf0738439d239dd0da40daa06d7836f80da806ec2bc50c8f4d65871f90c9206510282830bc0c8286c54363236390d90866a066b8336819bc0669067b8343c1a5e0d6a033a034581a3e0d3a06ab8366c1a6c06c0067b069203a1a8bfb05770c1e847d223ed39cc0785474b03dbd12f4119d0df6a149522fc050e07b7273a40f5c887a0453236f90dc286d2036b01ba40e700e16080402979142e090e4874212480b4a09074513a1ee508b2046911d705fe04c3242ac21c42e19191e860e430622bbc17ec05fe032a02fdc173485e20e48873501e1c0f060787a1e1139161e22233a052542870729839801cb9480421ce10e748e774369036a81b5e0dbe036a01bb0114c9bd14af1221e878fc1001170c8a67029a01f650fb885a828d90b864304072ad35aa9ca446d502e781e5c879a438881cb017d40a7702d40abe83cc03f1d0f628fd742d416ce845b014e82c346b551b5406d40b28236f91b7e86e143690369c0dac0e26070701c581c2c0560052f215c110f4043c14370b86474701d381d3e875143a526b5510f40daa045321ca01b7c8dbf45d3a1b481b4e053c071301c58877c67ac31a21bcf4df20402011f48c8f4de9a2bb815de1c224335019a419ee0680036481b383496864c4363236391b1e86c8466b8336819b60cde067f8355c0d6406be069b01b0019cc0cf6030622fd838461c3d474701d3811fc0744474fa1d4534501ad546d501b502ca08dbe46dfa1b850da40da7036b038980e2c072502b0017090adc85a8029b045543a9423e93630919d0e1882ffd0c321b1d0292a1410120e8b6f0b4f8cba847d23ffc140e0525428806c75144c04da030d0241d0b640459024721300270c704c47d423e90ce20678034c835ec1afc06c50306219050c80861905ffa281c0e901c0e4453811500804076c42150476847d2323d36309bf4032621b291b2c8d9743662631c19ae0cda066d833781a9c06b606a3819f817348abf08ce817900a4a9640449781258575c323d2d288cb7035b2149519b40cfa233b08ee48d7164586d38e7a872321c950da406d6037481b84af1423ed0e70873a473ba1b481b540daf06df01b500dd80452445322238121c843c0de8a2bb82c94165c3497079807db15e283c2a3a580ee007b603c806ee9199e10084dcb21ce11cec861a030c81b480dac07b8438a81c500ac01b390da3860c8dbf06e590c2a061a030c81ee1374a866a06bf0183915de0aee07b723dbd0b500a7708162498928d88daa02a612b58647a19211ad406c905cd219312408065a03072194115de073847b721b480b5043f6191e86484320a1b151b1c866a066d033dc0d920d360360046740c98865a0d8e819410c1c8525439c22bb8140e06d207b7a47143d74323d36808e464723a1c950da40da7036b038980e2c0e7a037081580114c9b5d0320a1b151b1c866a066d033dc0d920d360360046740c989b1d03072149515dc0a0707b7a21e83d74323d0c34061903dc26d2417348d6a435b219a819b406990362833e81b2c064048ce81931196e1679450305258902048190c1c8bf6057782bb81edc8f6f453b856e8d9ba18680c3207b842e1216a035a23dba1afc920422b908fa4647a19050d8a8d8e43350336819ee06c90367034d80d80119d032626c740c1c85254577814101edc890745b781709197485a5031487b9847d214680a200a26353b0a1a0cb30f0e078301e1535a40f0f4d7f219a834969aec46c7233680d80060c45fb02fe80bf8078443c4221e8114c8dbe46dfa1b481b4e0e26038b15a286bf01b140c1c8641430a818680f1285a80577040b10f108daa053b849891c6c0e3b02c426b18a3642e191ad40b9a42f104810240c860e45fb02bb80f109ad546d501b500e50165045d3a36f91b7e853c03690369c1c4c0716245b06e00afaa10f045346b302376866a06b502e69240846de0c32470a235015830d5c06b10358a3c1e0a9816060edc6a6a11f48c8f421902198354e866a0362819050c32122005cd24758943c1414185e06414362a1b191b1c866a066b8336819ee0d1a068f834d8349007480d510f0785af06568647a345c0d92064c4289099a847d246740a4a8a1e028881368120e8459138d0c8f4a0826a0d170e061908db01905233a06c546c7219a819b406c9069b01b000c98860c428904a4c0a4a91d342820221c948c697c0c809a4b4335019c40d320d7b06bf018390c188c8f457702ffd140e1a63032621b291b2c86cc466b8336819bc0d4e035b019f81734919d02f204c75322e8459020c08eb8289018a00a4a91b6233b0c8f4362a1b191b1c866a066b8336819ee06c9035f034d80d80119d0326218390c188512057701495140e2ffe191e8d6a03649880847d2229c08aa271a0c8295e7138d06e108a5114d114d0d8e466d0341c1a6c68d217f405fc21db06d2072305c0872721b4872bc5230647c10210978508e11f48c8f47ff8140011fe0481049f955e847d2323d0a02136a185e139215fc2c7e1ffe05650b6918c943d21a2388a696508cf7819050d8a86c646c721b210cd40cd7066d033780cd20cf7068d0347c0d800cf60d0621d581df60b8f0a112467409ac653e33f01a000d018681c0e90681a09ac63ce31e693c5420c8408847d2229c08a823ae147c19fb4cbb83b9913ee1dc609b4119d427119ed83b7067d512d44afe33e484d60523194f83a40467433aa653e0c2a195533cf074c44fb8e978c448c8f8647a35a80d925b02337607480bb921db81eac19da48cea33dd0cd406c50320217940c545b1e339485e504ed018a833a8896625f10c8f4c9da18580bac064c48f7a1b2908320cd70687096e8647a19010d8a8d8e4335033680cd20d1a069301b240d8004d90c8c214402f0a1932191e8c2f030c83d5831a219760cc80665d0bca120409032469c0c1c86404362a1b191b1c8d8f4c79a19a819ae0cda066d812d00d9206be069b033980c9885120292a281c137e0bff4477a15e021542e691ad68cd70687012d912de8419268f051c051f065dc32fe866a0362819010bca0b9a46b5a1ad919ae0cda0687033e812de8401233b08fa467b81a18233a8432043301004250c25ae32ba23ea11f48c8f4c63819310a20062a032021b150d8c8d8e43350335c19b40cf706b5034580d7c0d36036002e69240c860e4cab0149532b688a7022a84e1847d24675086208660260983585039835826b02918146e051e03b703d58ca441b150d90866a066f01a1819ec18ec12dd19324617818580e9017724c9d819010d8a866a0334835a81734896a081105e504ed02e691ad48d6b43350335c0cf00d0e3245191103a405dc9191e9920032621b250d94866a066b819e00d8a0d0e03202179413b4096e420c88ee8315019010d8a866a0334834681a4c04d90bd389de847d2102108548432043382bbc573c323d0c3418d10c808193131f2862a032021b2119bc0cf60c81a275809bc23ae09c2845831f506ca4c638335c31e60d0e03202179425b463a831e606404b4a217941ad69549096d06c54364219a819bc0686067b025ad0832041c11dd08fa4315019010d8a96bf4335025a80bcc0669069301a98081089de42190219c0ea484690573a3a9915de0aee02bb02d1c1d3e92e40ea30c8f468f2347d0cd40cd706b501b240d8c62020edc0748317f06c946cb219a819b406c5035b019052cfc19021eac180d4c1001e90191e98ad48cea33dd19f4867e4b6f019a819b40cde0af681b140d6c06cc310108fa4647a62400c8286c5436321b210cd40cd7066f019a419ee0680068d01b241a3e0cf6026d057b409c4864c428d01410120e84084232823b9105e0b6f09310c8f430a81868185e06190c3fa13691a348d1b4347219a819b40cdb0362836581adc16940c9908fa4647a61ac0c8086c54364219a819bc0cf7036481b3819ec064c4b5ba14680a0809bf065d2241d092a23ae30a28629031402e691ad486b646b7a19a819b40cde033c034781af60d7e067d019b80f4a078e07a7a1ea1168e18340270a1478140e18360c190c8f432621b251b2c86cc43350336819bc0678068f035ec1afc066c035b019f8173487a503c703d3d18ac07a845a3860d009c2851e08f52281c0c1c8aee17ff0400447d2116008b204084483a20b808ca08ee48bf03aed0f4c8af708870409510368daa029f038ec58bc4258374c323d09d207a40bb7857b42d20160a032621b250d98866a066f01b140cfc06414320246740c2a0c572f8317840bb921e902fd806414362a1b210cd40cde0334833dc1a4c0d6a0364859cd19ec119d0bfca1468141e584a11f48c8f4bf2a315c0c540b9a432622fdc2d1a9328451b8245c2a4e23be0c2a17e4032021b150cd40669069305e9c4efc323d0c580c57031505b1c233a17c1032621948185c061605cd235a91ade866a066f019e01afc066e020425421105c08cf051b823b9183c884f03d421e940f1c0f4f42bb03aed15dc12631e9d08fa4364a1b291b2c8d9743350335c19b40cdb033c01a641afc068c0693819b00d6c06890aa782e69120e85d6030c05e642f4c8a3704eda233c204430790a4a87a847a7a15d809d80b4708fd023ad0f4c8aee022c04b907a7423e90a3c051a048b01418183c88ef425e01ea11e7e87a503c7015d8109e117e0b7484534132e0ebb4b6807a08329060c8647a13651a348d1b4347219a819b40cdb0362836581adc0641432025dd00c98862a2ee506160bb801e8913ee1e8618ae4fba11f496de08ce85d79137404dc028201905120e86c54364219a819bc0d1a067b0136908cc23ae11f497264b97218a82dc885100320219a80d8c8d8e46c7a19a41a4c0cd7066d0336c09e08d1f069b033980d4204660467811a40a4a89074b22a1358135c04590427813910c340408452f814c00a62079507dba3ee90ec48f6b47afa10a9168e0aaf42bb16ce88a6963783e2813691a34868e43350336c0d8a0d6e2d290c8f4b8e013691a348d1b4335033680d8a0d9609170641847d2323d2dc8866a0693035a80d92064c4617819050d8c8d8e46c7a1b2119ae0cda066d8337819dc0d1f03590366c1a6c06c0067301a8419ec04e4422c822d8120e8a1f02330408509e088ee462b85bbd0a6005310403810a9155e8578060b128c85cd22fdc2556932849462159060bc2d1c0b4a1f920c908738073f9625833c01b140c828640426f0275c475c323d19ee8cfa433f219a819b40cde03628346c0d980641432021369185e583a204a922b2c6f102542e1236a80e4a86d4036b01b84b1bc323d19f4867e466d033780d6c06cc08b80b9a8362a1b190cd40cd706b50347c1734861909c508fa432021b150d8c86c843350335c19bc0669067b835a80d740d1f067b0138909c28619022c82e69120e8408423282f39083423ba11f48c8f465b832d80a4a85040483a102108ca08ee441784988320a19010c320628173505100315040d4b09423e90c2c0bf70320a4aad265086c64939215900b600917066b84a111a74117e0a730619062b8b9a8248a227d08c258d21afc06c50320a18540cb28bf60c1908fa467b834982a9e241e0c90870a039d0586052f437fc0e0a09b613cf0650428c0a5e887707088b250cf786bf060e8b0b8c8f8647a1954194e49c2191e8cb70320245643074269d09a28bd7181d0678093708ef833f0907847da43fc121c8a2e087e15968b27040085ff1647822922299088c50460d9292850c1d05e8174f15d70d930c1e49c884c2847d21b152508866a022c951e8647a19310d9286ca43350335c0d320698051385258200211492aea044610370a2e0447029792b24114a191e8cf7433f219a819bc06c50366019050c808c2e2c4906610ca106290c9906484372a37390da40daa037801ce00e14093b452f22dd80a1819421afc06c5060f21948320c376c248c323d1a4c06c90277218a8326419211434145d16ff0c8f4316056950d8a866a069301b242aa613ba08b008bb03c8a13e8af5428bc52f41001169c110e040da22e8a20417010b848b4e16f508fb437003758a38410010da80dce040da22f823cc30bc2bac95e70c83061a0320a271d0d8c8cd71a3f040042120108826a4100111f68452445321118111c50ea080084524453210880822206e0cd4347a09f40c2f028284e2843d08a68200223dd08f888d72033093a047da126811ee8dce46d501c905bfc570430741868138e89c645d78281c25741b012b7a8cda031494418647a35f90d80866a066d01b241b1c11570c9906d60dfd04ae09c906694337219a819bc0d3e06bf035bc155e8c1e45d70b9a82a28568c8dbc1b1522d6363a09f0062c0c8114300d8105600ae1108c062710c58763a2ce83b3423ed20588daa06e7023dd126c049a02e0a29790e4c8daf1c2f0e16436b06e187ada13e83d0c2e19157c958905db8ba7849b05c185c322ae90bd22afa2ad810020fc88b370fcb121422fb08fb439c239dd0da40daf06ed01bb0121c887b045d0491887f06d18324219802e0410e84534100116ae047c447ba17050828047142ca0aba82088209c4c74136079fc23ed0da286d44369036a81b7c0dd60453221dc487413642774136075dc23e9191e89ff07d721990292c11a40c5808ee4a0f0640866f06c8859b07a88288064c8388a36a80e4853d208cc0a1f13b704084467847486cb148285e3896e866b8d0e883604088335033681afc0d960a41060e891604748200223ed170c864842548255c1e0c85ac0a49824390dd286ea437621b481b4e0daf037281c041c8c0dc7073b823dd139c85c14238a30fca2ec19a42a1c8418081104084215219a50cd419c60a4a8506120f0cf7120f05ac1e0f09af026c07ae846781198081090754334a24f8a7c419a50cd8866a066d019e019f448261a340d26026c89db8a6f0ebb83b4226bc7bb435ad1adc8d6f466b8336c19bc0d270347019b8081084d9046789db8a74224f81ad494e8433501168a0d42cec167e3f7e16ac170a17ce05f4174f0621174f05ac045f047c83690dda8334850a020442bbc3d3423b9119c51ce11f48d6a435b219a819b40678067d14cb86b78b9a85cd240dc8bf426bc3d04323d1ad486b64335033681afc0d96082384e9c853c323d17dc306e14bc8708470b21b480dac143e037088a68483a4674119c23ba125c2c7a156c94c442a41038855ba2ad90a700a8f173505f105ef8b9a8340049882b005718a412481469f42e9d2218191a250a33de0922843929490b8643242319c18d4065045d3a1ce91b541ca216f42dfe0c9086d1436a21b481b54073c039d131e82c00596830401245087c2bea28d440b20884107a08ca23ba15dc1d921b541cea0c90902c42e1236a81c8c90c54369030fc0e7019421e0c88bb023e2521d20e41b9a0b580b561e1f0d17036484060326436a80e74194208008b8642548255c27342ee820b4323d198c41b60cd41b3a0af00bfe0537128f89f18650847da24390dd48da7036f0449822d08ef855ba4590477c11a083ac2a382044303826942439111c114a16f4170208782b7a20588aba46d50711870b0a5e832421ba50dd886d206d781c201c8c0e77052f21705142c05b90ca108fb42d6043fc287e047c447ba22eca18c2bbc0a8a14470c1d144d052f24fad09e40c3f0c8b0648450b013940ca08c670c8b065e0ca10d7e433501a880d4c0abf15cf0cda06c70640823e2443c8164100111f686d103748206d0872243a08008da603810206d0824041109cd06181735046c121d0cda03500aaf89428c1e842f07a685ab816a83f241b950da4381e191e8d1706b502e690bf0124213350c8f45f7060c84772492c20441b2119bc33da0cd434fa21ea307a0cf023be08008738439d21b481b540dbe036a0229910ec206e11f493dd428e04f88280484060219021980eac1286433501b1494441709212e1942233a8cf7467d219f90cd40cda066f035f80d8a06b60366019010c8291740647a183117dc06520326218a00f482e6a0b8285ba121d08fb4324214540a2c090e432821bb11b5e39de0da41ce2129c094f03a304675214619f227b2880605c70172498fc4f20279613d309e2a1710171e4d6611f48432043301d58080212e0098fa45689104323d17dc0748278b080702e301720988423e9235008ee4477a4e7508b2048a048b04b8026b29214020421070107408360933a18a0274c93af43350345c27561332191e86c50320a1948974c323d1a1e06c9025e217f8326447a90c18866a06bfa345c19ae04cc4342825789cac323d26d2938909c804c742482064c498a93528687812f1130e860c481e8d16891c0481823e212bd08110b9a430624a146b54323d2526137d432a825fc235a8d0f433501a580d8a050844df8641847d2323d263a13684335033dc1a1e0d1706b501b38120e84bc45cd214440928049502ff0266d0c9885e51975136226b10c8f434c81b140a4a86414289118e89aba19a80d8a064142eb04d6524281220441b040889a392f888f8023e919ee0d170483a14448fdc19050d8a86c646c7219a819ae0cda067b8366c1a6c12250a4b0c8f44030201c266e8bee064b018311afc86c04335033681b0e067906c7023b924961902173491a806b5235ad11dc866a066b8107008d008cf041b01b140d1806c4080c124a8647a19050d8a86c643350335c0d920d9b032b064c878d9310832c8650847d21b250d98866a066f01a640cfc4bae0a22241e191e8c2e0653830bc25e4117211f48c8f497ca10180864086603ab023f8173491a808eb035a90d6c88ef4335033680cec06c506cb019050c988c2e0617845c83d20323d0810866948bea19a817dc47aa11f486764677219a819ae0cf7034d0241d0a2214960cf006c20477a116808b230ee14ee4aca212810220fb08af70ec50b8702e2017140b8c0b8e093f0463422fa08ee4477a4afd11f4840102340233c257a89160962019050d8a86c646c7219a819ae0cda03648366c1a6c461a0c2c05d6095704904257419020e901022136c13d208020465252312050c990c8f4326218c50d948cd70d890e36071d915d82c08589858ba493d0e38903a20b10d8e466d01b008ba41905176c86c6466b86b885c3229dc213405be472321c910da40daa038f039380e22059945d3a17a02ae423e9191e848102888221c23aa19320bac0bfa246b08fa48db0907855ba43d060f4335c352c3ffc08b88b6602828656891011d38850864c868b899a83350d7e8362a1b210cd40cde067b833d8939c23e9101c08a7022a012081df60eff2419066a067b919d88cd0469c233a23be0bb00bae0320a456460f41a700d8a0a76458386418350233680d80183a0c808bce4362a19a835d42d1c0800902c46d501b50103688760453236f90dc286d2036b01ce00e4a431a1b4c8da71b8f06d206d3838980e2c455a20588b1746d50e3b836a081b84679249831886408234063182a4820e8173488ee46b5219a833c420dc4cbc14480c188d7e4360a19a819b60cf7069b84674292c323d194e0a0e0320a12f10d8a866a1a1f090e452f24358374c30bc326415802b741198483c36a836a423e90cf806850483a11644af423e90a22051a0483a245c32b4323d0c80864142f2818a009988d174346219a819ae11ea4365118e8647a19a50cd8866a066d01b1423d48d96232311a808ed119a08d384674477419310c5032ea240818320cd41b26191e8d7e4360219a819b406c906c7019310c5019020928266a0bac05d808f8845f823de8408441d0156922e41a820cd2866a23d511ea4335033dc233a117311dd0d7e0c190cd70d9508fa45cd235a90d6c8d6f43350336819bc0678034e034f819f4066e08ce845f811dc88ef48d611af828911d384cda18a84b7c26691a2e868c43350335c1afc06c506b591768320a17585cd4323d0bac061608e0064c843d036f8453410f0487446e8320c18a465d414480c18899a46bf219a868bc35f88dbc363919b406c00577860e867ba33e90cd40cda06bf01b140d6c45da120e84650811097f0979045a0204229d81074156a231a8c8f433c219e519ec866a066d033780d9206c003641192847d224f8093c241e191e8cf7433f219a819bc0d7e036281b300c1886404320a18a00ca419320cf0915c467b245cd19bc05d603640641847d2323d122c09170292a14480c98861621d30428081106694337219a819bc0d7e0362835bc0c828b9a42eb060c833ca33680d8018320c2c193219b41ada0a4a8679466d0d368335033680d9206c020f10b8645df116288b007a6833d2336c350c178032cc19a4204417c87adc1448292c35a85cd416042c442e690cd435aa0c1890f01b1d0c5617350c2e0c83056015bd061a045b058688a806c68362a19a86934335c6abc19210c1042560dc286d6039285c28200244dd205885c246d50391d0e4a86d406e70369c0dac0ddb0370812451174081b442b01141084423de080090d844d7844c110ac085a0887081b847da448c20a805c1447ba39190e4a86d2036b01ba40dc2090e424c84508200223ed222a090e4374a1ba90da40da706df01b940dbc0450447ba1088224c23ed093809360228223dd0dc08daa1b9d06d446d5102c85c3217a0179e1986080085c1472321c950da406d6037801b841276883f08a506e94369039182e1423ed12740a5e470ba17091b5e1c9a0cd03d6e156c86c0466d06a085cd217f060f433683604158056fc40e848743f7910f43daa1b54070a14bd0bf70cad08fb4324236f90dc286d2036b01ba40e70072504872194116ec17060978266a145e19420b8490a415bd10d50b8506600ca106d20e1110d211f70daa0e490b760ca10e464392a1c990da406d606d781ba40dc20e17048721145126e297a2010170a170c8728073702e9d0c8a85e8191d0668020022e190b848e464723a1c910da40da706d5039381c740e6e0647219150bd00ba74533829ac2c442be82e1423e90918091a0cad0a6f0ad50c8f4823841b460f441cc38b4335c0d18265e0d6c8cda1b2d0a17022f0124516fe90731bb7052e080422df90e7086d21c8d0cae0c090c8f4334a42388364323d19ee9065433502fb881142e19176e05de191d0512132f10470307241c5147406ca46cba335c19b6068c0344903c869da1a790cd40cd706bf01b28208e41c611b405181277100511f50ac6157f0da71c8f0da70e050c8f460d2183917dc0cc70c990c8f4334a19b10cd40cda06bf0365882f4323d19ee867e4335033781afc06cc082381931198e183a097c132211f48f46120f08fb42508251848741ba448741b951b9c86d206d501ce00e4810080b830620174f08fa4647a12083264331c17ee307a198c183a11ee847c4237022fc40dc35f90cd4356a0a900b1e420c0ab6866b8d7f825e099784430408836906e985cd210211ade8cde0cdd066a036286408369036a80da20dce040da11b847bc17f05cd41ce820104096080086d406e70206d11b623de0e48170a0cd41a920da41b461afc306a0a0a09ee0a4b0400436a0373811ee847c446d822f840dc14484cdc17f8141c261e121c8445103708fb46eb01bb80e14073a080402979145c090e443b822ec248c40043244227d099c263a0810890743362336867d41998199e1942

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18042 22137 == neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18042 22137 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b1 : f 1 = true) (b2 : f 2 = false) (b8 : f 8 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 16, 40, 65, 79, 90, 99, 110, 113, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b2 b8 b20 b32 b39 b45 b49 b55 b56 b84 b96 b103 b110
