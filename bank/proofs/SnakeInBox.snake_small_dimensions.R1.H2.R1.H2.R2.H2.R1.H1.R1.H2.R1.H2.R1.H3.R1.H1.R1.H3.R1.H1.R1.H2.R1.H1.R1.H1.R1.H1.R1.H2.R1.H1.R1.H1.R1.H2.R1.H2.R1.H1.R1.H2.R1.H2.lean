import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 25840603750407) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 114908697043081)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 26940786663461))) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131404458746023))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 135802102669463) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (leaf 127007486173319)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 44535120453701)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 44535120437257))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 58829174317131) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))))) (.fork (.fork (.fork (leaf 51132727140365) (leaf 59928820162573)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61029271330891)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353681))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 65427317907539)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 142662397308512430458568904) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928797)))) (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364353055)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538582686) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 123709890961617)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 148706731317236538923385004)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 136905641074869) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114816755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 70926889607261))) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4210951))) (.fork (leaf 4276487) (.fork (leaf 4227337) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4227377)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839))) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4489663) (leaf 4555199)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4538847) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4522487))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12214255627) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32e984498228c19461fc31a74c790c143924e98fa2823da71d329490f4185a0c2afa38310b7e824ac3dd6177b0f43829246a9239c913344b5a6180615e29ab4c594412d60cab05ed875ec3ada0ac91734c578c6cd30d13048a499a642520af505268c6a4117a30690ba785b146b92224118408556260d3388105ed875ec3ada0ac90af18300c1a2609150b62879dc149e0ccf05c78ddc42b221e7498d4c20043fe21f6d0ed185f543de609f30ef98564c17260c530b0585c2c3d160bcb05158572c3cea087504e487c542c6a178d0ec68760c2f860bf50471820b4128608930651879942fc5212984768767c3bee083f0b1f8777c42e2099d05ae823f4459215e30ee787f0c1806092f0ac8832942cf235c90f27854f4143215dd04dc85d2c3f2616729ae4c5b1461021d589ce4c20043eda08ed0b8a859542eaa1df7041f858fc3bbe31711164c7db43b46159d047e828742bc61dcf06258592c3fc615930fc9830ac3f9608e304168250c112609250bf14d52611da3d310eae8c5c2529308ed0a9a878f45f123d310ba68797416da1e7b04bd875ec12560b2b065587bac1076096b0524831547f1309110f284be266712177b0495879ec7e421d6c99c4c96245c1239890fa2859543add25899d38823b273132e09062287d143ade0af5052685f543de61df30ac98314c179615cb0b28825ac19561d7b0eb687f346c42163515848224c194609430bb74ac263eda1da312848238c5a1315830ec187c8a4a131f130be18228a521315930f454c42610021f6d058a8a1c25c1326090b284d8263e560aea9304c300411da15350535859ac3cd6096b049582cac3e560cab0bb587bac15360c5b0f438246c2b36155b0afd8241c15d60bdb0ebd829243ada0cc9056487d24122a09f10af18344c174a15a505418236418e209f9052e82604133a0afd04e182af4167209050bf44ddc63eda160b0f058564c17261ef3052585f546ae3093d12b8c2cf4143939718aae82bf252e33e7118b8c267442e30bfd0af14f9c611da155d0b518584c2bc53a718f5e832f4133932718b7885d2412293c718595859ac2ca134718eae879743d0538719f8882db250e31fff0b4a8aec449620b0f1e988303c3d2a0bf695d8c300411da1fff054a8757c173e1e95062f85d3416da1e7b04bd875ec12560b2b065587bac2b76096b05248794416923a309258c7ffc546216550fef8f4c43bee083f0b1f8777c172a1d951cf04ccc62fe2233185a4879427a63174d05b6879ec12f6092b059587bac157615bb052485fd412623a318f1687c32546338d11be04c8c617260c5304c58322c17ea1d8c9218c564c176538318a9a829ac3f761e7b0f28875b416da0cc91de8c5d3416592bd1847d8cf463e56212091e8c20043eda08ed0fff826743fbe08dd055e82bd4132a1595050e82d3c1896094b0ac98594c3de60a53061a8934617421e809c68c200418021f6d047687ffc2a6a3b11104885dfc19fe0d0f14488ee4415061683052e87f7c132a15951fc8824ac14d609fb0f2882bf416220d110524857ac3e56172b047d82504133a0c21046e8fb827f2308ed0fff85dec2f0e2be09dc8c7ffc2dfa0c030b978564451821e0b048582e4c3f261d930f858292c2b160bf51548829343fbd2a91840087db42b1a1d8d0fe1826c4143a17950f404a2463ffe1e950fef482463ada3f119c40875ea5e230a830b418297415f93b118a9a8844412560a6b0fdd879ec7e421e510664834b42e9a0b6c9088c7ffc3dd6177b0bc38292419920ac90f28825ac19560bdb0ebd8b7847fc20d13048a87d1411dd3fe1847687ffc15061683052e8af86133a0bdd0b898f7862b4a08ee96f0c78b441c238e11d704e78610021f6d0faa85d547dc31e811770c28746dc30a530b298252a75c308ed054185a0c14ba099d05ee85c4c2b4a1d6e9c70c344c122a30e18fa2875ba41c31e9506078317c4ac227618ffd8581c125616ab0f1587bac2ad6392113304958653422a6104ed82f6c12560cab0f75825ac4cc30a4906648794254c334611e304c98657820a489130c5d642bb13c6192608fc8258c3092b0f434d18611da3f21049587bac2ef61787052482b246b420a830b4182974133a0bdd0b89856942edd35a18689824543e8a176e94d0ce4843c56092b053587eec6d431d6d05b685d345543153505968332414a13ca18a9a82cb2594316190f404d2863fe2171f043f82a22514308ed0b3e879f415053f218a9a829ac3f761e51066482cb256431ff10bff8327c2cfe0a889690c78b42ed935218ffd8948612561eea9c90c30042cc2156104a0484862b0e15e29f10c5a0c5c4309130af14d8863de609f30ac982e4c2c160c0b043a85ad42dfa31c09210c292c17261e0a9410c2c4c1229302186348776240431f2b044d4ff062c162fc18ac987bca6f8315e313e0c594469021e8695e0ccb043dd533c18b2a831d247830a530f404f7063d02165305294d7063dd61e871ce0c2924538309ad0af14c7062afa0a8290e0c581c2d56156b0b284db063fe2176704f382a225583177b1960c24ac45830a6b0b284f30619920a489660c26543caa20c09260c24ac71831e870af14a3063cea1d3504ba483063fe21f6d15a082a243f7e097f050e4ad063eda0b1f0b4f828727a8308ed14a085b542ffa17dd0b414a5062a6a3141849a82dd47c8316ad0af14b9063fe21e9f0abf82a2274831ff1040f854fc151122418600823b43c56177b15c082504178209e90f28826742ad60a3d0b558581c2d052b818476822642ca2099d0ab582d742d5616070f414a606180208ed0b8c87c641282099d1340c2aac2d560afa9540c3004163209411e40c59443c5634818495829aa49030bdb1c40c32ac5103096b0b284c206113620818f95879ac2ca12f018688825026e0308010ff885ffc193e08df0b3f8f4063d020a891a80c5e4c4a031f9305194e4063fe21fff048f82efc15113e018bff87ffc58021f7f047f82bfc1a3e17bf06498578a580317ff054987a4c17fe0a9f0f3f87bfc2bc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15e30b568244c4d1a36d89ac6c5a24531a0bb10fc74a63617e2174d1e62830a45d1b3ca10eb64da362d06268d852e82a0a751b0c01047687ffc2a6a367504c18210c14861e9f0f0e8347419c60aff17ba878f471ea0941190685a24541a09f10598834c43b7e0b2d053787a543ada1e450f568b1e4157e0af50bea4a83617621eee9906c768c2a6a0a490b18824442fe209f10ba6832c418e208550edf820843d2a17a9052c833a42dd21d850b17829bc2dca0c250f2285d0c2d923ff90fe685f0c3f86201504718224c2efa0ca30bf18272c17260a2a9c7ac7bbc51eb17b10b8c85e1241eb15930f6587c8a5eeb0c010a9a855643ab21e830b4182bf419d2093904a0824542e3216a1058c87e9412060c2905ba4d9d64a32155911208756254eb0801060085ffc3ffe1dff05ff87a9c134e17d70feb82a3c193e0a9f066f859fc3cfe1eff047f8233c57aa09950aca87a542b7e2d350f4083084616a0c770b6285d342ca20a6b0f35824ac3e561e2b057582504166217f0945acd8242af530b58fb6875143d623ff90fe182874149632310f254ccd63a8a1da11e9acb1e418692d358fb68764c10a60a5305c98314c2ca6098b06458252c17ea0a1d151ac7f0c2b1932358535879ac786b092b0f95878ac2ef6089b141ac300411da15590eac87c642e32099d04f48250257ab08010fb685ffc7f2a0c770ea28f954167a093d050e8312c1496164b0f258252c2b260b930fc98314c2ca615d304c5828cc19160a5311aa8ac843c522b550f4087e8476ab0ad10bb84ad563b4233558f5882dc246ab08010b58858a43b1a157105b882fd42ba21da10f404f95610021f6d163c820d43b421fa10f408264c2f260a530ac987e4c2ca61ecb0fe58252c55d13f958600823b42ffe16c51ce282bd4117e3825113282bbc4a0a17b11f0a829243dd615eb05f5824ac3e5616ab053585c6c12b608db04ed85cac11f60b870f28825047c021dc1068882f043cb216850f4287f74122a099d0b2e834143e4935158be187f0c11c60a1d0fe5884563f26164a9f0ac30047bca092b05358276c3ca208c90488825042e561f2b0ac38f804502b0915180ac56942bc520158fb682f2c3f9615930fc98552c2c960a1d11f2c2df418b93de58600823b42a6a1e2b062d8756c3c760b3b0bbd825042ca209350488858c42cd61e6b059587cac13561feb05758226c2fe23b650f2c8b59412ba0bdd04ce4ed9611da0a590fee820843cba099c96b2c23b43cb2095d0b74826743df21ddd0bee876143aea16e51d32c31b42d912a658aac8328418e122658b28829ac3cd6096b1652824ac3e560cab128287bac15b61e8705758226c17b61d7b05248f80417e209f10aac858c464e21f491540875b42d5a1fa49b52c300412220b4904a0827c43c56092b04754b29618020a6b0f35825ac12561f2b0655878ac2b561eeb056d85dec3d0e0aeb044d82f6c3af60a491f0082fc413e21f490b188c9c43ada09410589888942e320b190fd24889611da1e590f50825742fba099c9c12c54d42d121ead1012c594414d6166b04b5824ac16560cab0f43821ec3af63e011ae2c2db477a21d6c9ce2c5ffc7f0a168917628fb1617620aee9762c5ffc15de09a51d62c594414d632c584958206c798b35c105144b316180215351aa2824ac10d60a6b0eb5823ac2e361e5105f8827c43ab21dc1054885d3411d208b09aa2c300411da1e2b0bbd859442cd61e6b059587cac16d60aeb044d82fc413e21d590aac85d343f8209410458822643dd2099c9fc2c5ffc770a1e3d128282bba770b1f6d0ed185ffc2faa1ef304f98b1e42b260b930bb2879943c8a170b0f458312c17960a2b04378dc141962178d0ec685f0c3f861e2305fa8238c143a082d0ebe85f8a6e0b22c1049587bac14921e3104f88f41641020aea9682c24546a0b0b13043649416520a32c117fc4a416180208ed0bd888b0412561e2b0f7585dec12820a490488879443cd61f2b044d875642ab209e90f8c826727ff335f90bc64bfe63dd62cf90524858c4122209f111fcc79447bf30aeb0f95879aa6bf31f6d04c58b9e417260b3d049e8292c14392ef99fc4829226df317ff197c823e415f208ce997cc5ffc3fce0cf90f334b3e618021e2b0f7582504149217190aac8226c19361f2b0655879ac2dd63e7899bcc7fec180e1607049587cac2d561eeb0575855ac14923e799198827c25cf31e8b04c58564c17261ecb0be58ac24112608a2963cc7db43b461ef30ef98564c18a60c4b05e58572c561217a319744eee62d06091304368cb0418f53db99f5c87e3a5b7308010fb685f543faa1f3d043082e847dc13eb9845e89ae43d2a176e935cc7db43b4635e90bea8560c3b061df31a5cc7c8c49730c530ae54e2e63ca20a6b0b35824ac16561eeb0ff585b2414913b3985c98272a56730b43050e4cce6176a17d5060582e4c13e535398600823b42a6a0a6b0b35879ac12d6092b059587cac1956176b0f7582a6c3b360c7b048d8566c2bf60aeb0ebd8292410da176d0489833243e920a830b41857c414ba0c71057e87e0413020ca10bf48876618f208d9059c4bb662ca236d98a9a829ac2cd6096b049582cac19561eeb063d857ec17b60a4904368244c16260a83048a85c9415f93b59860087ffc62122699068a827dc3abe1f5f0f6f82104173e0af50b2a889642d8a164f05268d7a254b31e7b12908292244b322c1049585dac3dd61e870524859443cd6096b0f95832ac15d60bdb0ebd875b43e920ac904f88578c122a15a506384e66616da157b0ebd87cac19560aeb04b58ccc24d331fff108c85dfc19fe0d0f05878557c3fbe0af50b2a829346bd2377105a788b041256177b0f43894642d0616fd0f3a856445ad2172e928cc23b4157a09bd04ce4c46652e208ec908cc300411da38e90554856a43b5215f704478263c17ee0af50b2a893a4149a22c1049587bac149235e904bb8796411361f2b0f35855ec3ca20cc90eb64d7a63eda08bd0aa285f543de61df30ac98314c18960bcb0ae58aba65612) (ReplayFast.packedGroup 6 0x245384498250c19452853840085d0c77260ca304498a78c57c62fe29dc9c272c7b260b9304a98df8a7b2708010f658572c2b260c5304c9877cc652521938400832cc136615930b298264c17e6329392f187a02452716c5138e4f24e2d121e89137187d142ca20b669449cb1e45b7930938fff8213c2a9e1e77052785d3c169e094f0ba68793c15ea16551edc4d44e5b720a1d0f798a44e2b260c4a9889c7e4c42270a3305444f84e3ffe174d0fef4d84e11da153504368244c5e2132138ac9820ca442709b30b2982fca58272c791ede4d04e2b2a24d09209c22d43c1938138fff823ba502716831809c200c2bc52013841c8ff8e7b460ab297f1c7a046fc70861053485f4415812be38f298254c2b260b9305e58272c561125e385d087554106929e384c985e4c2b261f930f6587f2c561126e39f7e85d343e9a1e9316718f38e2ca20c169671c54d459861651057387b9c46c639fd04958bd8e3c760b3b0f43824d42bc63363840187dd246c716ad15e88858a5ac715550fe1857743e460b4b18b1c564c3d95216390e18898c498208eb04ed827c42e9237a319384898e11da25190f4185a0c2ffa099d05ae8578c3ab21e8717d1c24ac2e3537a38f33822f42a8a36a316d18578a4747093511264f68e172617b296d1c30043d0e1587049587cac11d6172b04f8858c4128136a384768e304125608eb04cd827c419a20b490f188759c2e863a230b4182a0c14ba099d0fee85f743d4215350ed582eac2f560b2b0f95832ac14b6093b0b6d87cec3eb61f070f7c824d45d853a2384768280c2ffa15750ab3826743cf230230f41823f46f85302384768340c12ba0cb91be1c259c2bc60c250fd48261c180a0b2b0bb9876ac17261ea10559820642f3121c3926087fea7d870b9305594bb0e4d861ea505b349b0e3f4a17750600833542d420c230bc24b30e5a863a430ffd8301c140e092b0f95832ac18f60aeb05ed875ec13e21f4919388d4143ad92d438bbd87dec12560b2b04758276c73fa0a7b04f8821b4162632709d21cbc0c530627830f288e0b4169208c90495827c418f60aeb043687cac16261ddb048a49e0e14ce1767047382b9c13ce0be7040b87b9c2dce373d0f334a60e4a3216830489821b418f60a7b0b3d824ac165616ab047585c6c13b60d2b0f6d827c42ab228351938876e43f492f038b288299c2ece08e705738279c17ce08170f7385b9c15ea16550f4a8d7a43cce25190b418e7f412561e2b056d8800c13e20aeb0f958776c2af61d6d109082b246cd120038fa4875b42af60b7b0f9585aac113617db0aac8a0d464e21db9068987e9273fb08eb0f3d827c43e921d6c9f7ec7ffc2ca21de69b7ec96243d0631190b414abf657820a490fff859443cd62b7d0f9582bac3fbe0bf10bf88c5f412620b3f0f5f829346e792b7d8600829ac3cd6092b0f95878ac15d609410b1885fc262fb0c010a9a82a842ca20a6b133ec24ac74fb1e3b059d8c9f6126a0b74913ec7ffc2d123ebd041482ec42ca20a6b0b35825ac12560b2b065587a1c10f61d7b1f00886f411dd3dbd8f4a8b6f615ea16550bea496f611da1e8315ae85a0a637b17fd0b6a486f62a6a35c49f5ec5ffc3ffe2b3d0eff8323c193e08df0b3f85bfc11fe08cf1c12822fc7f9a1f8d0ba6856fc147e373d8b2a87a5415ea35e8959ec90f43d2622c11fe685d341256081b1c0e884f2527b21c11f104c4f619560bda909ecb8f418523cc4971ecf0f42ca1363d867582bac16561f2b043d855ec5d193c3d8a9a859ac503a096a921ec7ffc2efe1f7f067f85c9c2dae0d0f048f8557c177e0b4f1960854d43c5615ab040d8346c18b61d5b0f1d82cec18f6177b058387a1c126a3e010b28879ac2ad61f2b0b5582bac17761efb0b03827c417e21f8d16ae85a0c5c422a5c95aec578c3e4a0bfd047e826725abb1fff0f1e8962462ba1fde94aec2ee41205315d8600823341662173104a087be464ba2a5d994e828a264bb1fff06148e1742b5a2b9d0b2a82cfa70bb08ed0ed6889343bba157505018308c3d420b850b4c4ae7611da1fff0489856b415060b3f052e82bd447a235e898cec54d41522329d0514824543a7215e3048982a0a653b17a50af148a763d2a1ebe9e4ec252c14392c9d840087bcc17e615930b298264c13661e8105d08dc7618320858938ec5ffc3ffe159914b687b242d12211d0fbf823fc723b1651148ec29ac605a24ac908ec54d46c3a082910124d8764582092b0bbd87a1c7c023fcd0fc685d344fda37ed1c0ec87045141281d8595832ac10f61d7b0596875b26fdb2519166249fb63b4617ff0eff87a9c2fae0c8f064f8237c2cfe16ff0f7f856fc147e3825166287a54117e1e3d0b2a82bd454ea17d50f9687bcc13e61df3163c8564c17260c530bb2820cc1796168b0ae58ac8411c60c2d04a1830343d1a0b229cb6c561c7c01296d90e0885b262db174d0458485b62ffe1fff13e08f80464da1f7f1a56823fa64db17ff0a9a8cab4191e08df0f7f8af04149216510535879ac12d6092b0f95832ac3c760b3b0575875ec126a3e2d0bff87e34147e3cad052a85954117e36ad8bba8b88416e93aad85f582922555b27c11f004cab63d2628a11a564f2b65e5a1e931a56c5944495b0a6b0f358a2b612561f2b0bbd8226c6ce92f2d8bff85bfc57820a4913e08f8042ca21e6b04b587cac19560aeb05ed875ec6c5a3e2d8bf887d242ed9362d8bff85d3454ea172d0eb682b2478c209150ad282bba485b2c790bea4e0b614d608eb1f3c4c0b658c23e009016c224c11c53fcd9e8282fc25f9b15350535859ac3cd6096b0ab5824ac16561f2b065585aac3c56176b0f758206c3ab60adb0f1d82cec2ef60bfb0f43826ac3fd6083b043d857ec15d6089b05ed875ec2c0e3e011450824d4469a157f1b3a8553a469b0c010fff8ea34169e0acf1ac682924609a09411426827c417e232710fa4875b4649b0b130af14893611da16830bba82a0c14ba17dd05de4a1362f621f8e9826c58c42fe2174d1dc685a0c5c4235689dc6c23b44c12))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15e30fe787f8c12f21fa9062c832cc15661eb30ac982e4c18a60bcb0f6985ecc2ee615cb04718224c2a86177d0651830141072094d0ba0820c2410f1f451c094fc1e3e8a356a9783c9c1c15ae267a9383cb81c60f63a7b1c90878ac2e56092b0f95879ec3ff60b6d145085a0c122621209703ce36c117a09569303c30045bf617510fa8823441712178905eb8565c3e8a1df1047582bac12561f2b0ead87a1c2af60b6d192682e143c2615e296fdc300460f6267b17bd85f143f8a1e6f0fa28245413b61ddb05ed824ac3e560cab0f1582bac12d639210f2885fc417e21dc11fbdc5ec412812f7b9d3d85d8472421e2b0b95824ac3e560a6b0fdd879ec2bd60b6d0bb68c76c14922b3b061487d145535267b85e68d16a74f72293123d8c66c4db6176d0fa28d1ee19923b3a923dcacec3dca1f451b354c1ee2a6a0ac518cd82db42eda17cd135d87a2443b609db0aed8776c12560b2b0f95878ac10f60aeb1c9082cb42e6217f0935dcacec63360b2505b685db419923b3b1c90878ac2e56092b0f958276c3ff61587048a8a28464993b3b91fc8f8b25677319b05b68d4ec72422d3b95e08bb6a6a771e2b0b95824ac3e561ffb0af58561c514239c09b1dc30042ea21f5105c485e2417ae15890f4b82b143be208eb067582bac12560b2b0f95831ec3d0e15fb0eed855ec180e0b6d0af182c4c2d5a091506928d84a63b71e2d15504876e2f8a1fc5048a4bb6e4526227d052449b6e2d12319b05b685db43c5a0cc905648916c7b3524db8bb08dbca71b70c010ba887c5c2d8a176117adcf4142fe1375b847582bac12561f2b0f43855ec180e2d5b9f1082db26ab709db1f4d82f6a72b708ed0a9a8d1c418a9215b8476854d42eda097b0595820ec2b76088d0f8685d7418a92c5b982d8768a68b7319b0bb64916e43820b1314508f18260b70cb30f598564c18a60bcb0ae58ee6e11c62b9b8f898328a6737092b0f158e4827b3721c10f288a28478c216ad1a9c4a66e2ffe0aee98cdc79ec3af63e9b8495832ac3c56096b1d4dce4842ca12a9b8bff8d5ac13421ef1067882bbc11da1fff0a9a8846c3f060c430f0e82bfc182e15611c90878ac12561fdb04dd87eec3cf60c550bb6832341659211b9b0d8598416cd2e1b9290879ea6c370b671c90878ac1a56172b049582cac3e561e7b0ffd828ec2e7615eb0a9d8561c51421f8f0fff823bc16da39eb0f1e85a0c122615e3045e87fba73d72ceb06778fbac15ee39c09f75c75bc2cde1f6f0f378f50416de0af505268f3ae2caa3d349675c77bc738134eb8612825e43f520c59065982acc2b260b930ad985ecc2eb21dd895b5c28d46a5615950f404f5ae146a2d6b84ca828726ad71e6f1b35495ae11da08fd0f41825742e71216b85908beac19652e6b99e5878aa6cd717ff193587bfc703a17e69935c7bbc58d5226b92808592a78d72c7911154b1ae48d60b669a35c20a41491246b9515823c43ffe37ab0477481ae2ad616ab0b034beae2b261d529bd5ca6ac64c127ab9bb8879d277570b55050e4aeae2ea633ab8ac98264a47570cb305598564c172615b30bd988982535708291c384c6ae3fe20a691e558218418221f991d55c2a2464260cb29955c5d0c3d2a34ca9e55c29a42b2a08610fcc8bb2c158128ab85c98254a61570993129989caa7e571e811795c565410c20a349395c768c132617930ac987e4c3d961fcb13154d4ae1742252b84aa830d272571da30f79877cc2b260c5305e58572c4c5708e30f898228a54571fff11e5823ba44570801057a859545b7a3413061a4e0ae3e5608fa9415c5a0c60571e831015c23f462e13fcb85b6879ec125627cb8f758206c14520a4899e5c24ac3cf523cb9d628c9827b97159504308b6f445960d2f0534879e443970ac1062c8bb2e7d8609529b65c7ab42ca20a290535824ac103522cb8f578a24c3b5d2ccb8b0882a22699708010ff88bf4c4e96374b05448554416a2160c9ba5c30b47de5274b854585a2c2b260b9305e58272c47a52d4b95998dbcc49e61e3d059e824f44c961f450b6287e3a6c971f1310164992e71e63ce319254a92e12561e2a9925c30043fe21f6d0a9a89c743f4e176704738279c17ce0817042387b9c143a1e9506258292c2c96094b0ac982e4c3f26165305458274c14661fcb05298e42c12561e2b0f75878ec16761e870524824d43d920a8906168fbcc3ace24b304a08942c2dce28130f568301c16ea1f2b0b508226c2ab1250b8b2a8f02a72170c010476823ac2e361ffb04f8855643ab21e830fe082d7453020b669e05c200418021ff10ed1878ac3dd60a490f6482a24185a3ef30eb3892cc12820c210f40877443c1a162304a18348c11c61f2d0ad88ffe27de7174305e8878326de717c50fe28567c3ece0c4f0b628f3ce122a2cf384ed8a2b43bb524f394798e3ce2ca21e669479c5b1479c620f3914987e9c2ece08e704f382f9c108e1ee70f4a8a9cc58f22dbd0b73899cc16cd29738b6a85a8442e70c071010855625ce70ce504514d9ce4a3228129339c9acc42a60a489539c7fc416ca1e650f2282d9c3ace26b3052487b24134a21530b738b6f43de609f30ac982e4c10661e330544830b4658a08eb04ed827c4122a0cd10692875242c2209669359c7bac2bd6092b0f9585c6c2e5608fb1a59c9464506924b3869885ba413e208eb0b75824ac1956177b064d894643ab12b338acc822f42a8a31330f4a859443dcd25338ac98224c3d9608a29899c59443f4e17670fb38239c13ce0be7060b8211c4f061ee7163c8978c44a60861041a829544ea60b669fe9c7bac14912fd38419858cc2b2616530f65820ac47a7245315844f74e3eda36d30f658272c2b260b9306258254c143a1e6905604db4e3eda1da312848914c11c62be30fe582b043f261e690b258287251a7099314f18564c112609431ba9c7b2c194527538a9a8854c149209eb0ef582fac16560cab0b5585cec3a760b8718a04854e134a1ead05148206c12563a538fdd879ec4379325384d28f31244a708011ec987a0453c6) (ReplayFast.packedGroup 6 0x1fa9196f823ec15f61f2b0b55857ac2b0e0aab05248f8047242365f113e4cb7e3fe21f6d047687ffc5abe0a1d0ace82df4133a1dd9041c85ff42eb21611059f83064132209b9065282a225abf08dd0b0c8a57c673e392094afccb0462bf1eeb0f438bb6c7c02365f8f7287d1464d53a5f860087db411da0cd91d0f82d64613e099d0ace823f4143a161919cf825047242261f0688857a465dd339f8fff834ac2e5608ab059587cac19560b1b05ad857ac3cb60a490f7c87f7c16aa2e670aee82cfc3b860a03047787a643e8a09a50ec24c27e3ffe1ffd0bfe85cbc167e1e79060c826442d71331f8fb687ffc755e1fcf180f8e87c466e0a1d06258564c3de63faf1b0fc79e46e39261f920f83002743f0c010bbd82bec125616ab053582aac483f09411c90834443ca1301f8fff823747dae16190b9787e64180617a914f785dec15f6092b0b55829ac15563a9a94f7c300411da099d047e8c3bc1282392106888794465df0a6b0b35824ac16561eeb0acd8bb6c3bca0cb89877ccf442e5520ef85e18238a7edf08010fb687ffc71ee32af051285b443c5217710ae98774c2fa6159305c98314c13260973062585dcc3d661df31d5787f3c775e35af16bb87a04184226af119b828747dae3faf8b978280c167e27af973387f7a775f08010fff833d42bea0b3f15b587f7a6b5f080114d78b5dc3d0129af8fb6830844d5e374f050e859a4694d26af999783002755f09790fd483162655f0801060087db43ffe3ce716ab8a9dc3f9e27f71e878813c18420a011317828746e9e332f8bbd823ec15f6092b0f9585aac14d615eb055582924128209291b17c344414a1262f840087db43b4617ff0fff859a418b21f990fb28299412ca16210f108348416e215d30ee982f4c2fa6159305c987e4c18a608330499825cc179608d30bb98302c17160b0b0ef98e4042f9216f90f0885fe419861d9d0bce8230c106a08e30b16832b42dea0bb49ba7c300411da08dd0b0c826743f3208fd0bd48e93c12561e2b0f7587a1c12820a491f008344412522b969d27c300413361ffb054185f947c020cb90ac3834443e56172b04a04813e10021f6d04768b23c143a08dd16bb87a042f261f9305198e4043d920a490f75857ac17d6092b0f9585aac3ff608fb05c3826747c0208fd05414b23e2cd20c5904728259410020b43065187b2c1396159305c98264c2ee61e8104e8830127a1f0c010fb687ffc4dee33f7050e859a4466e0c590bbd823ec3cf2092b0f9585cbc14d615eb050182924167e09290528834443fbe0941057a830846fcd27f78ff88592c5b6e247699fbc7fc43eda172b055587cac2d5615eb057d82924466e1ec9050e889ac151126f78fff8fb5c2e5e0a03059f8d3dc666e1fde9a7bc7ffc746e1fde9c7bc7ffc2c920b291e7387f3c16222d57172b8895c696e1fde99bbc58a42d620b709ebbc7b7411452d7785348274418b21f6504b285dc42ba61dd30ac982e4c12e617731a534a9de19661eb311738564c18a609d112d3491de10020c4b0b258252c2b261f930b298574c14660a531c8087a042c5209d10bb84b6de7e2e1f930b148844a736f08ed0fff823742c323ed704ce87e642e5e08fd0bd48a19c1336092b0f438b5a2696f08010fff884dc140222e7119b8e79c10b21e790b978280c167e3337857a8815a466f08ed0fff856742cd2099d062c87ff43cf2172e909bc23b476ae3a3704ce856746dad3a37840087ffc47ae159304c9820cc3d02390104e88ee9c2c520af50bb882cfc2fa60a03062985cbc3d663ed691ebc7ffc19661ef31f6b85cbc14060b3f057a8795418693ed78f3c8286410b136d7840087db43ffe37e7050e82bd41896094b059f8564c2ca60a0306598294c2e5e1e810f3c829a418b13b578fff823742ffa37e7057a82cfa5aaf08010fff833d42bea0b3f0fef8815c774e3456972bce95c7c0226579e2b87a1a74af22571bcb8ce5c2d0522578bbd8f15e12562c5785358294268af37e70f408795413262fc1061a4815e6a561ef31873877ca6f2f1fff0fef8b65c572f0a8319cbc581c2d56156b05284b65e10021f6d0476855f414ba099d046e85f74442e0a0111738f45c3eca08e51f8b828741686166904ca8328c512f0c5d04e582e4c3a953f1786258592c2b261f930ae9828cc16e20ab11c804f45e10021f6d1b33821642cd21e21050e8312c2c9615930fc98574c14660b710b148e402442f1fff1bf382bd4167e24178a9a8294414d6092b0f1d82cec126a17749bf3c20043eda3ba70f408264c14a615930b2987bcc12963d6a9cf3c7db43ffe1619060c828742e5e0c4b05018564c167e1ef3173348b9e714e08009e73c25e43f523067062c832cc3d6630e78ac98314c106617d31d134dd9e12821e2b049587eac19c1336786128f99a46cf159104dc4f59e3ffe0811058887f3c184a09790fd48804c18b13e678fd4820e25ccf0af51a954d99e18b21f6d065982acc2b260b9306258752c143a0b4304ca8317250cf1725065c4c19e184a09790fd48869a5f4f08010ed087e843d013ba784e885654146a1ef30ef98564c18a625a7841985f4c720231a78b1485dc2434f0801062c832cc1566159305c98264c12e617730f4082744694f16f905fc4929e2d820a509c53c32cc3d66159306298264c106617d3131349c9e3b460c2504bc87ea418b20cb305598564c1726097305e585dcc2df208e30aa185fe26c4f08c905284989e3d023a279c808a89e1562162905b84889e18021e610eb082502684f0a7119e34909e3ff6339b10e04a09e3c56172b0555824ac3e5616ab04438561c15f636fc99e3c288c3ffe15351063824ac3c561e3b059d831ec72420935114982d3c43822087157e8bd6c16921e510f3587cac175a17ad0f7d8c31e1006224c9063c29ac3c36099b04ed827ec3ff616510fff826842ec215611c9082d3c3fbe172b0f9585a6c2b0e3f8710438991e122a15e31523c23b42a6a0d1305d285a0c150608d9052e85fa415fa0b11059c4fe1e10021da30fff820942e4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e93328824ac14d65f10b328c30043c561eeb040d825048fc20ca106418244c14520a49046485d2410a23df904f8551468dc20ae9047e87564b742171b044d8245412561f2b0b92878ac3dd6081b0f358301c14920c833e108244c14515b91847687ffc852209a1111387584a7821e2b0555824ac2d56171b046d8276c3ff60afb048a9da44dd22099d05fe8320c1272095914c0823badd230ae9047e94782ed2308010fb69ed843e4a159d0b2496784774e0a1d0f4087954666942918fff9f844de2208ef191a9e244122a09db1e1a8776af1230c012ef0875642ab209e90b8c825043c56092b2f88c236c8bc16f11860087ffc15d208fd0eac96e842e361f1b044d8245412560b2b0f9585c943c561eeb040d82a6c2b360c0705248320c18060913046c87ce41a220941051487ec411dd7e1184769ed84d8220915390882ff4133a177b0495829ac2e3662e10eac5c846c42250e0a908c595466696211bbb0824e412561ffb06415b04613b61ddb2dd0824acf1c16411862985f4a882370110495829ac11b609db3ef05c0463ffe1e2b0bbd9df84122a1ddb0f958226ccfc177e1aef087ffccfc32835047751f86100e0a070b0382cac195616ab066d82f6c2ad67de1a2f082452bbc31f1b044d82cac3e560cdb0f35917863e4a08c9042856786129627f70b298294c5f4d51e18fc88889c3c56172b049587cac13361ffb0b4d928843e7146e1be70824ac14d6171b04ed87564122a62e18f1c8214285c30b2b058d5f38611da177b04ce82ff4e1c209150eed96e84f1c31f2b06748226ce8c21558b870ddd84a1c31d59044d87cac3cd60c070641874e410a17761849c833a41906746110b95ed86180208ed0a9a9a1849cc222270eac85564c2c2092b0bbd9d184133a0bc105fe821442cd6156b059585aac2bf6160737905858618020a6b0f0d87fa4dcc30bc104285398611da153534d0559863b460c4b0b258564c3f260d3305d9828cc3b661fcb0bb48e40411c616110bbe93282e8c30c010476878ac2ef60941044c82672d0c308ed0a9a85c6c3e36089b049582cac3e56177b0afd8301cbd4157a18692823a4b7420914bdd0c54d4fa415ba184ed8776c12561f2b0f158226c444e1d58bed0c28b42c2217e305da8250c2b2a0c310bb487524b3431f65041c5a6863c560aab049585aac13f61ffb057d97a8615fa099d05fe8320aed43080106258592c129615930fc98594c17661ef30ed98294c3faa09550f4082844994308390fec859e42eb164a18fe18287289430979063483162b14308010ff8875f43e863339062e878343e8209490fe85bc8615fa0c82a790c7ffc2f5e0a452e9059c861002086112685ec866a261f6cad90c5b442ee16b2185fa82e32964317f105f8824c416624c2105245f48615220850ae90c7ffcc04217aea690ce484158a1e51113e8af043cd60a490f95878c415d617f0a890cc1ec74f561218f08876d282430a99063c5f88614925e218f95857aadc4317a50589829245c360b6cb310c5aac197608f4bd10c7e6c1956161ab510c7e4c2f254a2186418300c11b15221847d82a1c4b1209a2be10c30043b622f010428530863b620940ba10c29a42b2a0ac0b210c27ac17d60b2b0b5582e6c170e087905d28578ac0431fff1fb785edc3e5271c1067a857d4167e1fdf29e08b1e4775d5bc184498550c19454bc18595859ac10a153c18fb68264c14a615930b2987bcc129675c1851a830d4132a1e55050e5e70618020b4904888fdec13e171c1ab8099a042d12164933608f8042b0e1f2b0b958e4844f8166c19a139b904cc822427047687ffcc70216830541855f414ba1fdf04ce823743fba4f010fe785c94ce8239210ab087bc43c56172b049587cac3c36099b04ed827ec2d361587132359d063ca20a6b0b35824ac16560a9b0ecd87a1c1236159b0afd8578caa8217e9152388762aa8308010aa0858c43d0238b904c987f342b260c2b14f185894112615430bf15b9062ef6293f04958598445816641b4c088704b4817a418ab58f24ab48308ed0fff98e043ca20a6b0b35824ac16561e870acd921043f9e302b3220c23b43bba0d0304ce8257450cd484184008768c184a09790fd48eabc19660ab30ac982e4c13260bcb0bd987a04142208390bbe8238ca7031fe30af158e063ffe3d67058887f3c755e177d065987acc2b260c5305e58572c561169818fff8e4843de21e2b0b9587f7c12561f2b04ed8561c7f0e2e68ab40c344c2bc5668194af8e4842ac21e2b069585cac12560b2b0f95821ac14d609db0ffd8306c2bd6158705248f804d1017881854882942b1031595051a5a206e1020a50a440c58e4fe0170818fff823bc3e8a0bb118ce5fc0611da25bd12b58c5c29e0309790fd48d99aae03080106108280464fe6c0114af8e4844d0208ed0fff854d4724215610f15834ac2e561fdf049582cac3e56086b053585bec3ff60b9b0b9d854ec2b0e09351f0085a0c15062589052e826743fba0a510548889342c720b3f0fdc8b99c2e5e1e79164e5b0063ffe16890b248a4fc3fbe2dff1c90855843c56172b049587cac3c36099b04ed827ec3ff6169b0ac38f804684e1ef11fc38991a5bff0c01047687ffc2a6a277f0495878ac3c760b3b0f438c5fc128209351f00824442c623f871c5c89d8415060a5d04ce85f7458f22e670bba82cfa4eff0c01053587fec3ca209111eb3825042afa172b054187cac72d9317f8600878ac3d0e09411f00824442d06206b0f284c9fe3eda1fff0b7e8c8fc2c92293f1adf8eabc6c3e23370fe785cbc16220a03059f8e6dc143a0c4b0ac987bcc4f5d35bf8ff887db411da1fff06598564c3aa6083306398312c15123b3f04ce85674143a1619179f82cfc1406172f0f3c832942d2209b8979fc7a4411aa09b105904ecfe3ffe1ffd0bfe85cbc167e1e79060c82644194a09b8949fc30042ef60afb049585aac14d60aab04a08e4847f11323f8fff8cc7c19660ab304d98564c172616530419856cc18e60c4b05a585ecc17e63a5f0fe78309412f2) (ReplayFast.packedGroup 6 0x1f2b0f3592ea286d308ed0b8d85bec3cb21fdd0ede5d5a62bc635c10b89595a619420940a2b4d65a4df51796984498dd4ab2d308ed0fff859f43efe1df50f498ab04ae917e698a9a82bf2bcd317030f818300410a242690fac9ee841302626904cc82694122a74690f92589a63b4a0878a134c30041a2257a904a082c6411b17469ab188578aa8d315f50b28591a63a8a44698b2a8b1e4c4120c350fe18c2ac5f4d50698fb6828742ed20c4b0ac9834cadf532ac1128c53ea653820a28bbd4c2cb42ad957a98fff85ce41a4a16e50bd799b442bc54ba9b1d483002e75317ff29d4c269415dd63a9842882444c7920940aed4cbe9c4a566130a6d4c7db43b462d090ff887db43b461fff050e8265418ba1e430ea1876d411c6162d055287c4c3c920ae4ab54cbe9c186966a985a587f0c2bb97aa98fe18228ab55308ed1560826743fba52a9984087962c5532ac13e5450aa63c860ca2be54c5ffc4a320a3eb654c2f342f9a1d6cba54c5ffc3bea0a3eb254c23b42f520a5922e4859f48c521f031c8e542a617661ecb041c8759411455f2984008264c18961e8105ca938a2ce5308b305398786413715b298ff88768c3d9a1dcd0fab876dc2b6a080b38948302ada531ff10ed187714178a1d970f67822dc3fb20bb30bd99c4a62b260b9304c9827ccc2617e2984058762cdc53162d05da538a63eda0a1d21a48750c512d46298600823b42ffe1fff0a9a877fc3d4e17d706478327c11be167f0f3f85bfc11fe0a3f36e4824ac3c5615ab0f1d82cec2ef6093504ce823743bba17dd2024822fc15ea5bc904a09f724c7915bc98600854d419d20bc13718833f2c7930c2137a487a82fb9317ff0526828fadb9315350535827ec10a21539067e51726180208ed0bff854d48912092b0f15856ac3dd60c5b0ead878ec1676177b0f438f804ba925b493aa485ba412820c212ba4877fc3d4e17d706478327c11be167f0b7f87bfc133a0935046e877742fba0a3f202487a84117e0af505269bd262ffe53493058831daae9308ed128c877d43cfa6488ada4c5ffc3ffe1f7f128c823faa6931d453fd858d2613f20904a1a4c7db484e20a1caea4c5ffc14fe25190f3f5d52611da17ff0a9a972244a32099d0eff87a9c2fae0c8f064f82a7c11be167f0f3f85bfc10de08dd0b5e8777417ba17dd0f7c824d4147e1e450526830042ffe6d890b2490124117e7f89063b9fcc490920941147a82bba90930c0104c082f0456fa0850a024c27d42ee97f898fb68768c15ea41b12c38971c4143a0b43065187c4c112608e305e587f2c2b261f930f7985e4cc2616d89860082924c51209410fe082f042ffe08510f3587cac15d61efb2b44831dc4e3a17f1067a827d4f41208beab44c5ffcd5121775045f82bd4c4116a898bff833d413ea6209045f58a262ffe1ea10fd882bbab91308ed0bff879f43dfe1df53244c8704150544898bff87ffc10d60a6b04758256c13b61e7b0b7d87fec3c0e47090f7f87dfc3d261df5145051c26180217ff0fff9cfc43b12168933049082411fe0abd128c87dec11f60afb059587cac2d561dab051d8561c15563e012b0487f242ca208510afa82f0412820ad50f50558268fe20914b304c23a42dd27ba0bd04c5ffc3b7a1e453f988237418ee6209a9089fec2841317ff23f891024122a09a50b28877d415dd64098f5082502881308ed0bff857947c021e9304c38561c16561f2b05ad8596c11f61ef904ce82f743b0a0aeea3f8c2144f7e30c010a9a82f043c720a90b9f8c5ffc3ffe4f310eff87a9c2fae0c8f064f82a7c11be167f0f3f85bfc11fe5ab10b24828fcade21f8d0bff87534129a0c772698856faede31e310bf855bc611da17ff0511876f411ba1ddd0bee9c3c43c8a1d45043782bbc18ee1e3105928a5b413e217f104b685d34122a0a8504e182412e1e317ff3bb8831dc52da09f5045f9fcc49ee34e310bf85ddc6cf624771067a859428ee30c010bff854d4a2e20c2120d882504117e0d2b0b95827d416561f2b0f2885cec2a7615870464824d47c021d7538b8cc934122951718fb685ffcb0e25c71050e826548ce21e5104fa9fec4117d46718bff82c44185e52710f218b1e4a161527186518224c88e1427192298750c88e15c7186258252c2b2616530f798294cc26144718ed188054773558718f658572c2b260c5304c9877ccc261407185958261aff631f6d163c8b6f4c2620995177055ec62fea170cb3d8c200418021f6d0bff855042dd20ce905e0821bc185e1e51067a827d4117e41b10f408264c14a615930b298552c12960a1d04ca82d0c47c941b184aa87684186a1ef30ef98564c18a608330be98a89c56415ab18600829242bd60beb0f9585aac2e560b871f00952c4dcc20940ba58c7f2c11c554b18600826042a6a08510548878e4122a301514cd542c653c66130b058c5ec415dd40b18b02827c2fe6317ff0ba68b04c2b7d4f318fff8946411f61f2b0af58561c7c0221db2e9882924179a17cd0bdf877d43ad95d3184c4994c410a14d31849885fc2ea6330ab1c95984c2ca6308c9048a9a4c42e061650b498c2a0c3bea15e30fff8f782c26308010f408be9cb1015e318588822e2dc634bc10afd538c616920850bb18c2ec4496556318600854d42e0625190ade82af42ef61f7b047d833ec15f6092b059587cac195616ab0435829ac2e3609db04dd876ec3f760c1b058d82e6c16b61f870af585a6c3d760aab048a8889c1a4a0b250fac834b414927ba104c085ba43cb20c010fff8214410f217c104cc9a744496617b70ea29c742d3a308290ac285c4ae3a31fff05148784c170a17f50566828142caa3e550b8688a72cda30c010fff857e4a1a225190bbd82bec125616ab053585c6c11b609db055582454444e45e10428834443c7209410f2c85c6411dd50d18f22830043ffe15352dc885edc2ec254513db094544122a09db0aed8776c17b65ba1049582cac3e560cab04f4878ac18d60aeb044d825ac1282155906508214413e20b4905485454611da5de10eac8556416ba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1541164e92d1418ee174d0adf96d163d2a6b4592f18894a968b17ff053883184199a0d0d0b82821bc755e27270f59892e44a1165458600823b42a6a081b061d878ec16760a29049a87dd416ea0c3d055085b529c8b08ed0a9a859446d960a6b18be95a12b48b15350b49931142ca2166b04b582cac1956087b0ebd9fe12988b08ed0bff854d413ca1779057793e1414521fb12b42854d43f761e7b3fc2c2db43ada0b4d059653e16180208ed0a9a8206c18360a1b0b0d824ac16561f2b0655821ac14d6093b0b1d822ec18a209350548996163eea0b7504c09ca12b30b081b38c2926163f620a28b8c2c23b42a6a0c3b0f1d82cec126a1f7505ba877742da956858495830ec3c760b3b2d42c24d416ea1f753942c30f42da952858aa2875146df26c850f4999962d90b17ff045f831dc13ea3824b242c5ffc15ea7bb90b3f87f9cea0a16151f0087a1c2b0e092b0f95823ac2e36172b047d9cc14960a6df90ea29e1e418ed4b058bff98c12e60b17ff3e8298c16c8f27f313c3c5f4162ffe1545046793416506a0aeeba82c7fc43b4617ff2e7c94fe4c7f217650f32855146df208cf0f228751415de086f063b82694cff2174d2bd0856fc185e1e950b2a8b6f43de609f30af18564c17261fe3041982f2c3da61e33059985ecc1816168b0ea5828ac11c60a89041685df4b1427da0b7fcc75642ab21ee90b748a602cff31e870ac3824ac3e56171b0b95823ec506953f9b6fc98fe62ffe7f3134bc5f7e6122a092b04ed5b7e63eda1da30bff85d9418ca15451b7c8233c8af2159d0ea2831dc2e9a15bf0f4a8b6f43de61df30ac98314c18960bcb0b158572c143a1fc305918250c11c61efd0f968284ab9f36e792abc85cb410520c290b2a939e411da17ff2ebc8233c8af2165d0f2e8a9d414da4f790ea2935e29ef317ff22348b1e418ee2dbd05f887a5411d60ceb0adf824ac16560abb0add95ec2baf317ff2ddc935e618ee5b9905f8555e62ffe53a93cbc515e6c95279e8bcbcc5ffc92f26979b234831da92f317ff20bc824ac11d65878a0bcc5ffc10363ec505145b9e6ecf24e79b43c8dbe2ecf317ff3d3c855143a8a4a78bd3cc5ffc88d24879253cc31dc119e78790577823ac2dd6092b0655878ace8f3177b064d8a0d2c8f34469063b511e615d2099cbc3cc5ffcb0f33ec505f85a1e62a8a48798fb68595458f235e9111582654bf730a5318558594c3f863c9cabdcc5ba419d21f24a3dcd58243ab17bb98f499b0e2b77308010ff883184128a53c139ac87bcc13e61df305f98564c17260c530b29820cc16660c0b0be9826ccfa720a88a8dcc2a243c521ed10bb85fae6180208ed0b0e827a416ba0941064182c64194209030bd2828a295730c010a9a82fc42fe21db104a082cc43f821d590f8d8226c16561f2b043d855ecef5168b98ec98214c17260c5304c58322cd6417f39a02c82ec417e16f39840087a0457560a60ab9cc24ac6b8167398f3d855ec3af65b39849587cac1956177b0f4382a1c140e36fcbe9cc78a416e21771056885b442a9209490f4087884bc715939840087db46c3e3ed70f3c903643d0141398abd82db2fc731eb10f40578e63eda08590fcc825e43ed2099505ce82ed2f4730a6b0f35855ac12561f2b0b5585dec3d0e0a870b038dbf2d87308010ff88768ccdb21ecd04e68773413ce1df5057c9fb643b6e1d452f6c87bcc13e61df305f98564c17260c530b298264c2c160c0b0be9826cc5f4e1651148e8553cb3b21e810aca87ad4abb31f410ba083164f3b31f650bb85676610020955063a85884144208590fb282dc2fdb3271d113e57b66eeb2475929e083184695a154eb36cd4d64f9b272d9284c56b66122a155b05958576ae5b30b6704d282ec4b7325998be6cc20043eda1df5057c9ad6444fa6f59163c8d4ac5e564be90f408c2ac5b7a1fc316b55036618b27f598f3482872beb309790fb45bd6688d21536a7acc3494122977598aca87e84146967598aa185da28eb3080117d3894ac3d016b598acc911a4ccb173599a95984c2a6b317650632855143a8a36f92b2c9996416ce1e6706339016417620bf104f885d34cf320cd10f73827cc3d2a082d04a182e4c2d161e0cab2cda964ccb31df52d2c8d2b42a6d5a59908e889f2d4b31da305b38799c18ce09a505d89016417e267990ba687bcc41e61593304c82f2c2c561567047185f0c3e5a09fd05095016611d616eb2fccc24ac19561e2b0bbd8326c6965679985f885d347b7a1ee6adccccb1411d56b99a9cc825543b420c34a9ccc7db43b465871309885e4ca7821f930fd087f2ce53208e30ece8ae6ab3330bf10ba68b04c3dcd7199847585bac12560cab0bbd8326c4a321d590aac833a4cd330ae93a3051a663de61593062582f2c953320ef050e5ca6610021f6d0ed187a04b8e275310bc9828743f260bc33a585926611d60aeb049587cac2ef60c07128c8320aa13344690633582663c8a1d450eb382d9c18ce0d1905d89d8c4e63217030aac85c6c1256081b2b0c5cc6618026d1904a0834ac18f25d19859582e6ada330c790ecd82e6c2f36092b059587cac2e360d2b0fbd82eac444a2834b08cc23b42c26083d0481578661802094104cc90b841a5556198ea282d9c18ce0bb11e625686611366a19941a82d9a943308010500821a4c2622213062c5f06610022c9d1a9587a0298330c010476829ac2cd6092b0595878ac1536177b0acd8250411b2099d0688857a43e716fe98b28829ac2ad6092b0b5587a1c2c0e2d6905415afa6627a0914a5f4c20041896094b0ac98594c3de60a530f408d4ac12aa56a90a9b597a643821e82a2f4c2b0c194579e98bff87ffc3bfe1ea70beb8323c193e0a9f046f859fc3cfe1eff047f9a3a4117e54e90b44923a4e75208ed051190da41256177b0f4385e1c133a1ddd05ee9d5a2a9d344e905119e3a289d374a931545e3a615ea40e8ac74d71c4143968e984fa96aa291d33e010b4987a1c12564368a074c23b486d2092b0f15856ac3dd6177b05248267411ba17dd0fee879641136) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46991c95537d62ffe69f50f7f85f9c3d261df5057c8e072d3eb7a35062287f94182a1ee5387a963d485ea7af538da993d42e8a299b0efa82d9af5eb17ff297a877d418ee1f45057754bd618ce62f58fa282d9a85eb17ff267a87f9c3dea16e6a67ac5ffc3bea09f5045f593d62ffe1e670efa8233ab1eb17ff0b3f877d413cd70f5a3ba85cb43d5a09ad37ba9d5d484e96f75abba90ed46f8216e6abbac7fc4e6ea1da2a3bac7fc43b4651b5293a82734e6eb1dcd0b31854fc15ea6d750ba287dbadaeb154f2aba9d5d67e0e1db6aabac5ffc18c253c139ac87bcc3be60bf30ac98314c2ca60cd30b058312c199617d304d9964e4b3b21d91063a859d43caa1dfca53ac564c3c867968a93acb1e488ea4275ba3a931d42d8a17450f9b531d67e0e1536ba3acfc1c136e6475857a921e288eb17ff21da85b9c117e63b504a78318416de0b450ed790a9465566b6506978594414d6092b040d8766c3d0e0a290f8294ed65ad20c78b1dac5d1416dd43b5857a911a2fb6b1ff104c985e4c2b261f930ae9828cc15121e290b68855c2d36b1ec504e2854dae36b0af52ddc546d62ffe17b527228279c3fce6e350acc9fcd418c246b4b35ac54d4e26946b585118b1e4956a0b66b55acc58c10654ab58a9a82d143ace42a519559ad942ace0a03219a87c1418f21d9b05cd8216c12560b2b0b5585bec3ff6093b065d88e8afe6b3f07063357cd63fe20c251d5789c9c196616b30f8982a942b261f930419833cc15121e29057250cd62a6a0a0305148206c1836161b049582cac195616fb0ffd824ec117623a2b89ac78ec167609353332504d61a660cb30fb487e62dc6b1e67271ac5d1416cd763584198c58c1145663585608a2ac3ba57a358bff992148cca09e70ff385b9c3d261ead0f7a920d42a8a36f90f33910d4bf2a0c66a21ac591416ce1d6704d29f452906b1535292a829e413ca0be51b7c82de43ef2156704b3927541256081b061d878ec167609352aea5cf563eda099305298564c2ca60cb304a58fb5cebab44a1050e5575616ce498522eac2dd4637a1f74aceac578c10067568a4eac256c3f761e7b05b699b543ad97ed5840087db413260c4b1dd587a02adab1e990fc259b5610021da30a9a82cb43fea174d068682c3418ce0c61163c9ba9491aa0ba312848a78c2b961e810629821a43d660c58a46ac20043fe21da313938759c2e0a17a9062c832cc156616b30f598564c17261f9306298264c106617f3062582f2c18160b8b0ea5833cc2b961e813e2a82a243c6a08e30508855543c4a177d26d4585562a6a09870ec382cac19560a3b0b9d874ec2daa327ca32ac7a54e4aa5a558ae88284410d221cab92acb274c4495255baca8319cab2a7454be2ac2004ce421e810aca820d2e8ab15351d29824ac10360c3b0f1d82cec126a1f750bfe828a416ea1db10b6a57e562a6a3a530495878ec16767b95049a8cd8af72b0c010a9a830ec3c760b3b0bbd824d43eea2519113182dd42ffa2972bacad9654ab2b09a505b359656180208ed0a9a9d854812a092b0f55821ac13b61fbb0f3d827ec3ff6091505b6875b41a4a0b2d064882434161a48950bfe8200c2bc609870ac382d9c16561f2b060d85cac11f6099d24c2825043bd20820a44ac23b42d060a83052e9f9a2812b0c010a9a878ac10360c3b0f1d82cec3d0e1787049a82d9cecca09810af18200ce44a16d50eba5f456b22a091504ed82f6c12560cab0bbd87a1c140e3672ac8ac34949c2a092b04fd87fecf3ca08030b4182a0c137a7e68a70ac54d45ec576158eb392b943cce4815049585dec3d0e251914098201c180e0a07059587cac19560cdb044d82f6c2ab21d59048a960563e4a57b9334c52056180215350f5585c6c11b609db0fdd879ec3ff6091505b6875b4165a1f25048682c34edca79e5040185a0c150649e5128c824e43ef61e59059585a842e7608f4bcf2c578c44c669e59c158561a93cb1683054182af4137a1d39049c820843cb229812f0c5db961406168305418946414721f7b2e8c989a295cb08ed0a9a8566418c2596504958236c13b61fbb0f3d85bec3ff609150eb682cb43e4a1ff52e128b1e4854a6b650ab38280c2d060a83051c823f4c4d20bbd042d85f74cc416b658400879e4dd4a1e8130988274414d231ab062c828641566366705c9832d412a67420acb2c300411da15350f158206c18761e3b059d824d416ce65853b32c3004930a0940b332c280c3ee94665a9429b7143d261df5057c9fb64a8ca08290614859444f820a6b04958206c9f515465b1e2826dc2a7e68651a568253ad0cb0c61261287fd480ca09a505b750196e94a1daf3ad2834bc2ca20a6b0b35825ac12560b2b06558766c3d0e0cdb05ed824543e4a15e337f48300c14720878bad2c2ae43cf20801163c90a94dd4a1e813098827447b960a6918d5832d414323666b752c7ffc3aaa361f12f1832cc3d6609950ac98314c616a1f8b0ae589424155942a584c98a78c2b2608930aa18dd4ae94b32c10f158206c15361d9b0bbd87a1c2f0e16510514825ac19560bdb048a8b1e41a4a15e305e787d643fc64b2506978300cc4d14b258600823b43ffe0b6f0fd89c8941282099d0aa085674dc4a51250eaa8d87c616a0cb305568564c3f155125840087a0417221d9305c982b4adc4b08010fb698894132a7a252fdc87a02f44b1d551b0f830643d62216ab912c208c17fa7568b112c20043eda21932a1257096169a6c25b39c82db2984b093f0f4a9e092a84b25e31f6b912847dc178259e1e8794410224fc4a412c30042a6a09410f15824ac10d609db27ac82a429f8b08010ff88b1e47caa2fd314698978c2aaa0a890f4087b447ba563c58b289391414d617a512605b7162ffe167f045f827d43d5a5a4534e285854555969c58476854d4958a36f90b289391414d61da50bd2824ac3c760b3b05fd824d43eea0b75061e8780a958b0c010bff854d4e7524e45053c82f942ef21d790617822bcca8a092b0435829ac12b61dbb0f3d8314416da1d6d054882f043b82) (ReplayFast.packedGroup 6 0x1e7b047082db42e9a5bed13c15f4f6180215410f608b274d7ba174d0f7387a54c449793d8476854d472e1693d857c8e4843c560d2b049582cac3cf60c1b2b1e82db43ee20a28ab1ec5ffc3d5a6475045f5e8f62ffe53dd0bf387f9cc87a6c3d04d68c3bce7ba15450f335b0f62a8a1e6739ee8a92c74a5643d8600947743d5a3a530495878accd6a156739ee8799c3cf26fcd0aa087b04593a0b6705d89af742e9a5b450f735af7616da4bdd945a877c2e7bb46dd060054f762a6a3921356e878ac1852092b0fdd879ec6b8955dd8bff8f8043d2615870ff3831dc3e56172b1c9054776b1ba56dd061499b7472421e2b0495879ec534156ddb56e99b76d1ba16e6a36ec258416c20940ad6ec7d34d8496add8bff8e4843c560d2b0b95824ac16561f2b0ffd8e94c18361587041493ea451421efeac6ec26dcd1bb0af51e755237614a270dd8b6082a42a1bb1f450b628aa6a81bb0801060085ffc14e27c0d22f69dbb4188a1fe50f72998743e7e16e7045f976742e5a09ad041493974863a092b0f1582504444e154104a782dbc168a1daf21528b1e465561e810eaa8978c132a30b4a72ec300418421e610f908253c80ba08110528829ac12561d9b062d8756c160e0b6f047682314168a1daf0f7c90a9458f232ab04229ad9418460d2f041e9048280bb080105b782d143b5e42a5163c8caac3d027c5535b2827442aaa31ab3a10824643ca615930f995f67617261dd2aecec3004b13a0c2104c0879843e42172133868253c1452092b060d8286c14d60b2b0f958294414b6175b040882dbc10021ff105a2876bc3df208450ee18c2ac3d0209d13a108794c12a6159305c9820cc3ba60a890f1485dc2b13b431d0495878ac2ed6081b0f4385e1c444e0a2904a7832c410e20b450442876bcfb6a32ab163c9ad942bc675690601834ba863b0c010a9a87eac10d60a6b04cd8236c3ff60a510b6082a4412820ce10b9582aac2cb20cc50f9585aac2d061e830ac382bec9101661d8bff87ab4d43a582d0f7f5a87618025bed240e9d0742d826fed0fd5829ac14a24e3505705d076839a6fcd049587eac3ff60ce10b2c8a04a903b0c010bff87f9ccfda16c10528829acdfdb092b0bb58206c8b1a742cb3f6dbf34ebda092b0fd556fb6180215350b908228414520c1b0b0d82cac1956093b045d8c9f2ebdb17ff0670997b62e8a0aeea2f6c30042ffe16151f0087a4c3d0e1eff0ff3822fc12561ead05358929c839976eda1669e5b43d5a09ad0414830a43e7e16e7057c953b4444e0d2b0b9582cac3e560c1b0ac393ea2a9db0c012fb69c3b412561fab05358929c19c170ed840d87a1c9f5160ed86008276c961a0bdaafb6c300413021f212b9c823b42a6a086b05358276c3ff60a51048a82a443a720c390f4182a0c2bc61ddd04c382cac173617fb14ae5e5b61802416d04f282be419f217e72e5685b9a82db542d2c169b9b2bcdb5fb90fb65b9b6180208ed315685b9c3a8a43ad0495878ac2ed6081b0bbd87a1c2f0e670d1113828a4130216c104a7829442cd6156b1e1e82cac2d561ff50afd8581c10e22c790af187f8ce44a099d35d6823f4912a0bcf16b492c941a5d6bad85418300c1a5e4c19259282f3a875b0c010a9a87eac10d60a6b04ed879ec3ff60a51048a875b42d820a910e9c958341a4a0c39054187a0c3fea1daf29668253ceb4a0ce1069787c8418060bb90af1901c4173562ad860092cb4895a5cadb256824ac3f560ae104c085b82c95b458d05b3512b6180270ad34669a2b6180215353f965c2b61802153522c6824acfe5b086b05358276c3ff60a51048a85b0415221d3920e68c04c15054b2da6968889c3ac252cd0f159f4b6839a092b0ffd8a04a9a5b0c010476968b4130209c105b3916341256171b0ffd938b412b21683051e8200cc2aa15e2a716c2af44a321f7b241682cac147616d4ad16c3004ce1a092b0fd587fec3ec261cd04508200c905a25190b415d0b610e20a28aa16c5e94134a582d341682d9ab05b47cd0f9f5a0b6c79a0b6ea416c54d43ef608fb059587cac2e76153b193e5bf36180215350f15878ec16766acca3e6c23b43cfa097d145087dd43ff6092b059d58f361802153534e6824ac18761e3b059d824d4cb9b1f7505ba85ff4114216d4b4e6c300414d60a510b60987362bc641cd8600854d4130e15870ec382cac3e560cab0b9d85cac3a766acd84a0824d411420b74a966c889c4d022518a166c5ffc3dfe1fe7045f87ab4c31a1d45312694ea42ffe7f4d05775a3361256176b040d99c341452098104385fd36180217ff0a9a91634921a092b0ffa87eac10d60a6b04ed82944122a2c790b6082a441a4a0c39043790a94ac9a08cf0f308889c1a56172b059587cac1476173b0a9d8561c126a15e30fba82dd42c0616d4ab26c30042ffe159935b283384115e1f2124c29e8841771624d8bff829e413ca0be51b7c85de411f21d790617822bce7aa5f350577821bc8b1a092b0f0d8256c3b761e7b05b6875b4199a0c010fb687fd4161a0d0d0b828b1e4dd4a17a904e09f15418b20be90aaa832cc2b3a159332c6c312c1439458d8476854d410360c3b0f1d82cec930a5a84b0c6c30042ffe770d053c827946df217790ebc82514185e08af0577919542b7e0b4d230682db47f96086f0f3d855ec2e420c251d5787ea412561f2b065982acce30a0a870ac982e4c2b4609730bb98590c2df217f8bb86c5ffcfa1a0aeeb386c30043c56081b04a085c8414514b0d8495832ac3c56096b2186c929c12817d0d860082694921a0b4d05b6879ec3af6092b06559383412d624a6a486c3004787a0a510b609383412561e7b2b06875b29c1b1e2b040d9d992ac1b15350fdd82cb28c1b0b4d0b6182db43cf6157b049587cacb30a0a870ad15f0363fe20af529e0976a43de61df30ac98314c106617d30544878a43a8a5ff4a806c78ac12561ffb14508a09abfeb08010bb882b44efeb2b550f4055fd62e8a0cc5055751fd6100215cb2c388314c14021df323ac54fd63eda1da305be85df4d732))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba1065982ecc15961ecb0ed98eabc894208591b0f834842eb20835061a87a542e6a1f350bec87594124a45e8a4c9c7fc43b4617ff380987b34139a15cd0f078797c2cfe160904318279cbe261db706309ca4a9527429304005ca4e100274930ac990a4e13261e8b0f409b24e3d621d550ec65d24e3eda0cb3056587b2c755e44a1042c8287413ba1edd041a87c8c3d2a0ac2af89c29c44c0e174d0b5f87a54a426672104c98564c2da60a8b0606828342e861fd0a189d79b45612099505be831a43c860c5caa89c264c2f2615930fc987b2c18561fcb3889d79b456120b7d04928790c112617e2b709c7a1c2ca228131f2089822cc271f6d0ed18c2ac48a608e3040982f0cc84552138fb6820d4432615553aea5704e81ba4df4b609c20043eda1ef305f98564c2ca609930625826ccce426a82b809d2d8cbd455013842c87884ffc5401399bb82a22ffc70b712ff1c58a4fbc56fe385188c69a9fc708010ff89778c19661eb30ac98314c132608330be987a0466ee2b553ef1c78a415115de3840087fc43eda44a1042c828742c3215550f6e8fb5c3d02083504c985e4c3d2a17350f9a8564c3f2668b905d9828cc3b6616b10bac82a2495c71e250bec5cb8e3eda08610508821a4106a0c590aaa832cc15660a1d0ac982e4c16fa17f304a98302c3a960c5d0f1a82b04101a1db4afb1c20041896094b0ac98594c19660a53339087a0410d20c58a5b1c2004ecc60c4b0b258252c2b261f930b29832cc17661ecb0ed987f2c14a62b093390824942efa0c59043487a044bc6361f0f9a85d642fb176638fb69a18c2b2a08610508821a4106a0c590aaa832cc15661eb3050e8564c17260c5305be82f2c2f6615cb041c8249456116863840087db4b7461ecb0ae58f64c2b260c5304ca8775413261eb3050e87a042c320858add1c20043eda59a3339087a044bc60995050e858643f8608590451832cc1126159305e58ac22b3471f6d3061979b453c61dd50676831a43c865270af51c7db45e5652a304c9979b453c6159306768265418d21e430f65949c2a5470801339087a043aaa0c34ae51c20043eda0c61051a830d4132a7ed50ac9832cc10b209dd0690963a2a1470af520c18268418c2672104c98764c10a6159305c98314c3de6098b06459748cc6461db7243c58c8e2e9a48791ede85afaba470c012d119708c162e1ef70f078243c2b021667049b893a47f9a6a2306588a6ac12561eeb0b2a8b6f414921e951ccc82fd42e5a1d8cad11c797c90f16a238a9a821ac14d608eb0f3d879447c5a0a90ae11c5ffc90f2167f04f38981c3b6d6423850e8750c19457823b9a19208cd1ba0bcea411c5ffc3ffe097920c18589c3aae1ff70fcf82afc3a7e0c1f059f87cfc2dce08bf065482be43d2665430412877948f0676c304db8981c2e9a093f2e8187a54b68659c3963c9ad12d3871eeb0af582fac12561f2b0b5587fec110e08fb05c38dbf2ed8760c32a61876bc164a50030f7582fac125616ab04fd87fec170e40030af18300c1a5e51bd2bc15530ef1061da2b261c30043dd615eb049587cac14d6172b218685942c1871f6d04c98294c615615930b29832cc129644a1042c9ed0e3dba0a1cada1c284410d223ab062c5cd0e3ffe5d4304bc9060c85ea0b3eaea1c5ffc3ffe1fcf04b3877d4185d6543bca19150ec8ea0bcebca1c5ffc3ffe097920c18589c3aae1ff70fcf82afc3a7e0c1f059f87cfc2dce08bf3a21826dc16de74832e8191e0c1a5e1ea5048a82f6cb9060cab0b308a202e8870b6f3a4193e0c1a5e1ea5048a8276c17b6092b065582a6c3b36096b0fac98ff42ca14f83a8de9cf54af0745bd38419560a8f071ec90b4492af48cc96b838600879ec3af6092b0655878ac3dd6096b04a08292412220a50aac1c7fc458f2337725819ba9415127d0328925c60e13b61ddb2d9c82f6a830708010fb682bd4a78242830f7982fcc2b2616530625826ccd50744a1042c83164143a0869165050a0e10022e671f955720e13b6339b2f015320e17c60ca2ba41c768c16de0b450ed79e20e4e4e0ba33ffe5a20e3d92168926fa5c20e10021e952d2a87a04593a361f041a832cc3d660b550ac98314cfdaa15cb0634909c296071ff1163c9b894c607337705449f40e3c523b54ae81cb7ec2e9a093f163c87a54106a62250aaa821a418b20cb30f598564c18a60c4b0ae590d22bc070801060087db413b60bdb0495832ac3c561eeb04b5825043ca2154104889400c15ea53c10f408b99c3de60bf30ac98594c189609b32250821642c320a1ca801c74fc183e0a48a001ca28491297ffd8fb68eabc4e4e0cb30f598b16c3e261593062982d0c189615cb050e82f0c114563fd8f528245417720c9930765b7f63d8216c8a6fec2c4414a175fd84368578c80e20a7aa2fed0ed416dd79fd8b569fbf42bc61e8705c3824ac2d567abd1d565fbf6180208ed0a9a85b94eefa0a490f75827ac2bd61deb05f5824ac16561f2b065585aac10d60a6b04cd85bec3ff608870b9d823ec3d361d3b05c3824d46dfa224d050185ff411b2099d0528895ace1b9777d8b248e30412561fab05358256c3fb609bb0edd879ec13f61ffb0600823b42a6a0a510b6082d2419920b1106708e56c2eda0c210450905f414062f10a0bec23b42a6a15e304c38561c3b0e0b2b0f95832ac2e7616bb047d874ec2fea09350bba85ff4133a159d383e9e1f43d06157d0aae82d74a779787d8476896242cba0a8d06665c1f610021f6d059b874dc3cf273d50f40821a418b20cb304d98564c2ca60c4b05f9828742aaa7c54a9dec5c14bb7a16cf1a75878babb7b1ff128de8cddc15120a333510916f610660a330ac987e4c1966164b2c9c546f62ba617d30ac98314c13260c4b0f59964e2ed7b16c90ff582cac2cd60a50bd5ec29ac13b66abd9b1382452957b40dd28ee5caf62ffe7a3d053c827946df215990aa29a4f42fce1fe705bc87de42ace096739ea95cf43d5a16e7057a888acf8320bf304348594c13660c58ab9ec2d9c17627d3d3386824ac3f56) (ReplayFast.packedGroup 6 0x17930b258216489424d2ab0f5c20043fe216110f12878a416e217710aa487b44aad644eb06598564c13267e38b975c300411a215970f4b82d14a9d60d0504958256ae9d70b2b0aad553ae1a361d5b2b6a513ae10021f6d0ed1821643c421e8104c98764c2f26085339ea8564c17261f93062982ecc1166098b0ed987f2c191609190bac82fd42eaa1edd0bec856342efa1f2d0471555ae1002696b042c87884c1861e80b4b5c5ffc3ffe0cb3055985acc2b260b930fc985fcc2de60c0b0585878d42dea15b505be93caad4d708010ff885ffc3ffe17b53dd599aac19660ab30b598564c17261f9304c9820cc2fe617b30b798302c16161e810f1a85bd4544e0a890b08878949e560b7d0634820e2f75717ff0fff8284410d20c59065982acc2d66159305c987e4c106617f3060582e2c16161e350b7a9f40c935708010ff887ffc151216290bb8833042ba209b50f5a85df42c5966ab840087fc43eda085922509d2ac3d0216190f108a89c143a0b710b25878a4622574ab8ff885ffc3ffe09930bc98564c3f260af304058342c14661ff30b7a878d480264f2b8ff8858443c5217710aa487b443f2a1eb4b595c20043eda15d30be98564c18a60993062587accd5054d2b965082872ea5708010ff887db49be617b52e1582a042d0215510ea882c242e1209d7041b875c42ba617d30fe98564c18a61653062587acc3be61dcb042c91284143a1edd2be9570ae10021ff10fb69ed2c162a17150f8a8307413de0a5f05af82b7c2e021eed0ef6820d43de609f30af9877cc17e6159305c987e4c18a61653041987ccc18e60ccb05e585ecc181616cb067985f4c2b9609b3042c83164755e5ecb056c85b643b6a33770544878a4a8e55ecb8ff885ffcc5966f4b0b0887b64151216292c6582dc42bfa09c90ae497d2ac5971ff10ed185df413b208e32c6582a243c5217710f6882b0c573558cb8ff88768c2c5216a505b882b9413920c132fa5c7ae412316f4b8ff885f642aca1e2505b885ac415117b4b840087fc43eda620b30a585aa413520cf705078316419660ab30f598564c17260c53041985ecc2fa640130b08878942bb1614b8ff887db43b464d0b31259712c14220869062c82acc172617b305ec857643f7a1dc53aa95892e3b461f630fdf9d54ab89708010ff88768ceb161dc5058f8282412126c132e519ae2c106a09950f4a85cd43e6a6b0b37198564c10b2099304198312c3d02161910605ae2ea716085922509e42aa7170cb305598564c17267ed50bd982df46041758b840087db43b4675530fde82bb43f464e8b3c85821641966159304c9820cc8fe61e80a745c2004d616159304c9820cc3d02508b0ee985f4c3fa60b9306298594c2f6616cb0f59877cc3b963aaf061a820d43e6a1e950bec82b0c3aca0ca2a845c20043fe22a270544858443c4a1e290bec82dc42f661e2105c982acc10b16b0b8b698574c17661ef3061a820d43e6a1e9521b985f629a171ff10fb68768c178a0a7d3aa95e42e10021ff10fb68768c13ba0d212fb187a04143a2b4104c985e4c3f7a0a7d0ac987e4c2ba60bb305198cddc1512161125715882e3eda1da3040e8560c3b0615ff3ef9883d48815640b99bb8f4028817080104c987a04dbe608591b0f82064195e16ef050187a9418f21d9b0495827ec3ff64894a3f9c20043fe209210690821643d660c530be98a89cf9e57df3843483164dbe734b90f59537ce3eda1da3367987fb4103a15630eb1820dc197e0af52f798bcac943233ab0f7957bce10021ff10b2a830d43de61df305f98564c18a6165304c9820cc2fa609b3280987a02f9e70a890f1482dc2d9e708010fb69e2cc92e64d73065982acc3d6609b30ac982e4c18a6165304c987b4c2f6617d305f99b5cc15ea4283051a8bcac2d5209a90f4a90dcc3bb20ab50aec50dce2aca0c250f129df4adae717f73359535ce10021f6d042c83164755e44a10f54821a490e54973840087fc43eda0b150b8a87c5413de0a5f0bcf820d415ea1ef304f9877cc2b260b930629820cc2c160c0b0be9991cc151216110f1487ad4a8e715490bb8591ce3fe2162905b8827243b920c74a439c20043eda1da3335982bd483064be90fde821f418fa0a7d05b187e8cc3660d210f408264c2f2615930fc985b4c2ba60bb30f798762c14660a350f4a9a6cc2c226fe316605a6ce3ffe5ab30bec878942c5961b38400830d43de6159304c98582c3d021621053a59ace103e173f0a9f9208ab56708010fb68768c13ba0d210f4097d8c13260a1d0ac987ef418fa173f040582bd42b6978b3840087fc43eda0a810b40855443aa209d70aab875c415ea15d30be98564c18a60c4b0f59877cc10b244a1061a8277414396333840087fc42ffe755304f087784111208470ea382f1c194e1ea70b008340418121e093ce983184d7a67232af19c595418696e33855987acc17260c530f6985ecc2fa617d90ab283094efa572338fb68b1e4c7a60a1d0aaa87f0c106a0c350f4a85cd4afa609cb0ae58772c17260c530b2987b4c2f661eb30fe985f64755e15653be9c28c42ee157d3a6298228c179608930ac99d24ad7a70b7d0634912847fc60bd8b1e9c312c2c9615930fc982ecc3d961fcb1584824942efa17d8bce9c791c4c0e174d0f1387a5458f22dbd05139eb4cfaa60c4b0b258564c3f261ecb0fe588f4af5a708ed046e855543f8608351afc826845582099d23a987b2c139615cb0ac982e4c18a60b4b0bd987accdea6179905ec828642afa0ac7050199222dea708ed05cc857742dfa21c11b4651d4e3ffe2509262985f2c172609d3042582ab42b62178cbea9c7db4143a0b7d0634938a2eaa750a3360997e4c9326159504308284410d20835062c832cc1566159305c985fcc12a60c0b05c58752cb4a60ac0bd29c5b7498a55a538ff887db43b466c530f66877343b6a0b7d2e29c555414396c538f1a9514a98a71da31b258228aa8a71ff10fb68768c3ffe155539718287416fa0c5d0eda8552417c6162cafc9c20041896164b2fb18564c3f26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6d0ed193c9cb44e1ecd0ee687ad410160c0b0ac982e4c189609f3050e824f4eeb14f278fb68768c2ffe1fff04c18560c3b06178305d3828dc131e1edf0aff877fc19fe0817251d87a4c3bea1e3d0f4187fec180e092b0f95878ac2ef6089b11138d9d4198a0c6f0612827442ff20ac10fb98314c2aa55a278fb68768c984e1593062582f2c143a08e3049e82f0cea614c278ff887db42ba61ef33bac824f4143a5a3b0b255209e2ffe0c470efa8269ac04f08010ff887db43b4617ff0fff87714178a09c70bcb85bdc2bde091f0b8f8327c2d3e1e9f0bb38207c3bea1e93057a9ac6c3d0215952563878f4127a1e83050e87fec180e0c4b049587cac2b261e2b0bbd8226c3ca6222705608d9d413a20cc50b5752b1e146a587104f982e4c12a617b30b6582b042bb215d104e8823948bd144c78ff887db43b4678fb3da387714178a0b1f0b4f8207c3fb20af505d99b4a42b260b3d049e99632f68f08010fb68768cfdf65647063e829f416c6173f057a9791c176617b30fd9821cc2b260b9306298594c132608330ee985e2c141649ab0f405791e3fb2096505ec5391e2b261ef338bd5591e3fe21f6d0ed19bfec2b2a5d07362387b343b9a097f260d876d4167a6f3ab623c768c9b0e5d870bd1832fc15ea578735c38574c3ba61fd30ac982e4c2ca615b30bd98772c99421d6538fd55e1e2c520ce50fb29c7ec7672711ab5c3c7fc42ee215d13ec38564c10664012bec3c7ffcfc515d878fb6895c4cd0d4d878ff887ffc1896164b0ac987e4c3ca60bb304058762c14661db30ff982b0415124ca10ae899c1c124a6e28b343de21c2b2615d305d987bcc3d960835051a82bd4b90e15652cd05721e16e233771d20858cc2ca6082b04c69314af10f1ff104c9820cc2b6617f32f9482a24ce0e6131334d827cc3c6a0b930605826d2ce0f1fff057a8cddc3c6a1dd305c985ecc18160b8b26509c81c3b695d078ff887db43ffe15ed049e9306c900e15930419856cc2fe60bcb05449481c15ea1e3519bb8774c172609530bd98302c17160ac12650876d42ba272078492858b2a40f1da3386d961c413e64c5305c982f0c2f6608e3049293282880f15eb15e09601e3e56172b11135201e3eda1ef30f65820d42dba50a904728228adff708010fb687a041326179305298564c3f2616530b698574c1766154b0f65876cc3f96094b26508759486e61e9538fd9706c143a093d260d9984ae3f71f6d0ed18560c3b061722bf7dc20043eda1da30f129f3ec10721fd90b3c829f42eb215b30ed98564c3f2615d30bc9913eaf9f7080105d985ecc2b260b9304c98774c89f77d030f405e3ee10021ff10fb68768ccf760a090b04878a4a4f6537b063e82bb42e7e5fbb057a8564c13261e810aca9f40ca97609b4a9bdc20043eda517b0b76832fcbf760af50ac98264c3d0215953e8185f4c18a61df338bdc59543fa9517b840087fc491361e8104c985e4c2b261f930ae987b2c18565fbb0fe585dc4167a15493889549ee10021f6d04f6857b419da093d2fdd8564c13260bcb0f4085654fa0617d30fe98314c2ca61df30ee59e94c10695fbb8ae9834ccfa0617710b6885da2cf7777db040087fc43b4669bb0ee282f14163e169f040f82bd4d6361e810460875a456820c4b0ac98574c17666d5ab4ddc7db43b461fff325d831f416c61fa30b9f82bd4d576159304058762c136a15b50f4a858b2d57708010ff88264c10661e810544856541182162904da85dc4a9777d9d0605592ee3fe21f6d0ed19dcec3d9a1dcd04bf854fc98360af5059e856d4de770a1d14898202aee7708010ff887db43b461fff391d8560c3b060b830bd1832fc15ea5e3b0ac98264c10661e81054485654118216290bb88774c17260c0b0b4582e2c176a160d0b16578ee10021ff10ae987b2c2e460ce50bb882304c8155a3b8fc9828cc80254a3bac3887c8ae47708010ff887db491361e8104c985e4c14a615930fc98594c2da615d30f65828cc3f96094b0544828742c520b3d0ab485dc4cc260a30bbedc20043eda09ed0af6833b4feb6081f0a9f9356c127a70db376d87a042b2a08c1041a85b7483b61593041982f2c74824c530b148772c2ee216530fe95076e2ba61ecb173985dc2ddb71f6d0ed18264c2f260a5318558564c3f26165305e185b742da615d3069987b2c18561fcb04a5820d4cc2608e30aca82cd486e6089333ac85f8ae1b71f6d3098830d42dba30aabfadc20043fe21da3057a9056c3b8a0bc5049e9ac6cc2621e8104f9877cc11820b93062985ecc2fa66d5bbcec85f629ab708010ff887bcc3be6159306298264c106617d30f4082a24118231a6a0adc20043fe2093d358d9306cc2621e810f79877cc118215930629820cc2fa67b1aa92dc20043b4617ff0fff82d3c159e1f4f04678313c3a9e64f504a78553c3b1e084f0b8b85d3c199e1e93057a9ac6c3d020a110aca9366c127a1e5523fa984c4a7ea33390f798564c17964c5305e18238c3bc64c82a6cdc7db43b46489b234d99a6c2afa177d05be94fd4143a1e3d0b2587a0c3f261ffb0fe5824ac11c61e8729c059a6ea8365a9aa34dc2b44cc6a7d02ad4dc7db43ffe649b050e82cf48fea61312938827cc3c860b93060582e2cdc51649b8fff8312ced42159304929f8a2913708010ff887db411821d69050e8312c2c9615930fc98574c14667d033d8dc5dc42c520a88b58dc7db414a653c10b29824f4167a3c9cbe8dc22dc3f6e0a77050b826dc166e15370e9b822f42cf2154528515246e12f2752ab88dc20043fe21da30ec9830cc2f660c0b0f4082f642b2a0bc505da87b3415115a1b8fb6830cc14963a41050e82bd412aa099513d55706e167a1d43062e5306e2a7e0af52d945506e10021f6d3bf582cf4143a0c4b04a59da842b2616530ab28574c14a66feb8bb893fae2ba21e80bbf5d71c49c5157eb8af182ff4800547eb844885b22f7d708ed0fee828f42d054beb8ff8987ac9bd64012b1f5c2a6c3b361e870fac8b5a42f714deb840087db410660a330ac987e4c1966) (ReplayFast.packedGroup 6 0x15930fc987b2c18561fcb3b4785c8c2f8608e304169243add1f1f4729fb8791aed1f364b0ed155a3e2a9e53f70edb51a3e180209110664825045cd61d6cb947c5bf42d05528f8fb68768c3fda096338875723e14a66c8f8b298252cbfcd748faff38db845f4d648f85a287e3a891f157d32f45e23e11da0a6b0ab5824ac2d564b0ea847ddc3c2ca1608f84b9855cc2b261f930ae9828ccc61d770f8476829ac2ad6291d049585aac3b1e4b0f8bbd87a1c2c0e282ab187de7dc2ee1430f8f0c856e2fa1f17450b375743e198a34acb687c5c2cca1e088aba87c312c2c96650f8ac987e4c2ba60a333cfb82dc2921f177d0bf15c43e3eda1da30bff87ffc103a09830ac18760c170617830ab18758c2b4e0ba7051b8263c133e1edf0ebf857fc2dda1dff067f8205c3d260ca9057c877d4b7ee163eac07c20043fe21eb10b5882a2410660a330ac987e4c2ba6179337f55dfde4f82293cabfbc5bbc168a0c6ea3fbc5e842b421e80adfbd8fdc14ee53f7045e8333aa7ef1761114958fde14e21d452cfb5f7de695a22270b95937de3e5675f78ac38a04aabef08bd066785d142ddd79f7aff187fc2b3ef0801045e8333cab6e5377063783314954e5ea70b41855f4c5ee0a010fd096bdcf5ef22271a5656bde2e561f2b0ac392ddc50265bd6b17bdcddca9ee15d30ac98264c695a44f71113553de100270f73bfa513de2e561f2b0ac38a04cf16e0cbeb87bc7fc42f261f9305198d2b4444e172b0f958561c50264b77051796f5c996e2a27166552ddead0257a0b9bbc268469595377bcdb9c5dce76e09d517d38264c3b26159305c982dccd56e098b061287fe43ce20b8cb8bbc200418021ff10ae98774c3fa6159305c98594c2dde09930419831cc2ee61dcb0ba287a042e464aa70610859943aca08e50b4187fe42ff216fd0b6885ea415121ec93fdb8889c1282323513598bbe2ff6f1e2b0b95824ac3e56171b0ac3825645ad22813040c832bc46ce0cbeb9dbc20043fe217710b688ad54c8155db784008264c106642b70f40556de3fe216290f1491adaf36f1fa104e893adc3ba61fd305c98594c2ee61dcb0ffc875942e454eb78ff885dc4fa061629235bc339415126ab538fd5aade1a660b730f6582da4df4e1722a15bc7fc4544e17710b6882a22996f0993205b8564c3aca1ecb38fd5e2de10021e8104aa8ad543d6215d3148482e32816f09930bc98564c3f260d3305d9876cc2ed24ca0a39bd2cdc866e094f0aa798cda966f1fff05df82cfcc66f5fe7223450cdebfce79373a9b82c9c926e09e6ba9bd94dc88d21626b29bd24dc88d216e6bc9bc5ffc2cfe4469045f524de3d261df53f1b855fc88d20abebf1bd38dc19ae44690eab538decfae5a37311b8783c3cbe5ed90a9f568de11da089d064e859f48ad25ea6b11bdf0dc88d21f9ebe1bd984cbfae7437223487fdae86f1ff115e08b3cc43b644690e9f9a20c14921649051882a242d6216290ab857f5e3b465bc104719ca6416862b9ab3ebc5d143ede45fcbdebcd84c3ad95bd78fb68768c2ffe1fff3e0b9535c10fa0c7d05b185d8c154e16ff04ff85dfc17ce173f041787a4c3bea0af9057a9bb5c962e174f2f6bc22f492356ed7840087fc42c220a110f408264c3b2617930ac982e4c3f2615d30f05828cc1512162905b88772413921674aa6bc20043fe21f6d0ed185ffc3ffe6f9704c18558c3ac60ba7051b8263c133e1edf0ebf857fc2dda15ed0bd1877fc19fe0817065f828bc3d261df5057c82bd4a34e1e3d045e9085c9bce1611050887a0413261d930bc98294c2b260b930fc98594c2ba60bb30f65828cc3b66094b38fd82a242cca1d6504728339416e209c90b7785d149f4e4aa70abe85a0c2dfa67290bac832bc3bb20d190f5285ea412b22fa331f55fe5e3d02159538bd5be5e2ffe1fff3f4b833d415ea1627055f82cfc103e153f05e785b9c117e0af90f499665cab2e4b17248d9085aab2f0801045a82844aa261e80accbc2004117a5fe7210b9379c12960a111ee05fa5e10021ff1224b822f4bfce36f9210b8312c2c96094b37f38564c3f2616532f0b8574c14660a530f4083044142217410f679ec6a892f08010bff87ffcb8e2731704e38247c193e1e9f0bb387b3c103e1df50f4982be4d6361e81050892c5c9236084ea58bc5664dfcd7317840087fc4cc2e15991b7c9bf9cbc2e61170f79877cc2b260c5304c9820cc2fa61e813e8185d04f63561178fb6828d4e1b62d6aaf0bc20042a7e17cf358d828443d0166178ff88768c842e782304e6877341a1216632aba854fa842f36f9292d5f05e10021ff10fb6855443aa209d7041b8555c3ae20af50ae985f4c2b260c530625877cceb825fe79ab887db2dfcf080126f3828bc3d9e082f0be782f3c15ea6b1b0f4085654876a1f6d059e824f4143a4e4706255379e3eda1da3226387ef42afa177d05be9699c2ffe1fff257382e9c146e098f0f6f877fc19fe0817065f87a4c3bea0af528d3878f4bd4d4ae7840085ffc3ffe466727b38271c2f2e16f70af78247c2e3e0c9f0f4f85d9c103e1df50f499ac6c3d0209690b5783314bd4e52cd1a5653d9e9cce159535b39dd64127a656704f39226ad6cf1ff10ed1827cc3be60b9306298302c2fa67d0326ad87b343b9a1eb4b2b3c5ffc3ffe1e3d049e9226c164e0cd70f078797c177e167f2c7a87a4cbd4d4e67840087db43d0267a717705199e2ffe1fff29335699e2ffe1fff30139219ca4cf0cf5057a8589c157e0b3f0eab87cfc2dce1ff70fcf822fc3d265ea73433d4b34df514867840096a9c3d020a530b298252c9f4e7da6b7d3c75942ff14fa78fb691e9c143a67a7849e9a69a8f4f17ff0fff82e9c146e098f0f6f877fc19fe1e9336d35f69e102e6b1b0b735b69e3eda17ff34d3878f4127a0a1d0eff877d4bd4d69a7a8d39ac6c2a7e7298a8d3c7db43b4615830ec1928eabd4f1e833753c7fec2c0e092b0b55878ac2ad67aa7911385942b54f1595234d9329a954f1ffb060394a9e12561f2b0f1585dec113622271b3a5329e3fe2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcb3b47820d4194608a304ca85ccc136641dea2bfc32cc826a0979042c5a5fef3ee226b33af5c5fe1896164b04a58564c3f2616530ae9828cc14a6567fbcfb999feb0fe0800a33fc7db43b46687f0ac18760c2ac655b73e3f878f4e21d7c7f840087c8c3d961dcb0ac98594c132608330fe9961feccbe77f4b43fd9efc2b8e1e1f0fb38876c13b6092b0f1595efc189e77bf845e9877aaf7f2227167959efe3fe21da3254f9477c3d9a09cd0ae6877342c120d0904318598c13ce56ef3cdf822f42a9e45bfa55398b7af37f1f6d25ef9f67c2a9e59ef066c9aafc2ba617d30ac98314c18964a930ef993f7c2aaa0a1d0f3499e7ad57f08010bff97cfc1896094b2e388564c2ca60cb30f798202c3e961ecb05299f1543d021ed5305f87df4abb21db4b05fc79a4cc7e1f65062c57cfe3eda423f0ac98264c3e661e8b254985654da7e7c550ac682fcc3f861653050e826cc3cd2623eb69fc20043eda1555050e879a4c47e0ab30f5982e4c18a60c0b0ae5998fc19ca08a30651826343b3a1d710ba0876d2cc7f08010fb685dc416e2174104c6876d43b3a1f22b11fd64e4a73d423f8fb6832cc3de6080b0f659a7bc165e0a0327ef829542aaa2417050e82044132a1db50ece82e74194608e5062c53f7e3eda7c55041a8764c132a0b93050e8262c54694bdf840087db414026c930eaa92a4c1316159305c98574c3de61ecb05258ad54106a0ce504ca99284114551dfaecf9877eddbe755ea0efc7db43b46711f050e5bb7e3eda1d550f588f954ea1e6d0f04ca87a54143a0bf50fe18d7e4171962dfb4339f7da85bf1ff10fb69747ccebe2b550ae985f4ca37a159306298754c19a61e8b0ef9820d4132a1e95050e82fd42c326c93059082f242f21675f8fb687d94f3ee08330ac9832cc3de60859041a858645ad57d5f8ac98314c106617d3332f5d57e10021f6d222f87a042b2a3e550aaa9197c2b260833062582f2c143a768f332f87f4c2ca61dcb322f5997ec6061ff0a32fc7fc43eda15d30f659f40c66ee0a890519858cc3f2616530b25820ac143a768f322fd0aa45611445f84c9979b494ea29e2b42fc7fc4cf3e7d0319bb82a2410660c3322de8564c17260cb3045994e7acf3f15d30be9946f42b260c530f9987acca73f09190fcc58e7e2ca6159511e05f67ed0ce5e9eaecfc20043fe25a9f2ff38312c2c96094b3a878564c3f2616530b588574c14660a53227d82a22bd3f08ed255397a9c2d067df737cb823f4ee3e34acad4fd7f9c3d62750ea54fc30042fc21fe1062382c9c17020a510535855ac125616ab061d82cec3d0e16072f8f878f4bfce4e1f3c479d43c3d625bd6af8fd0ed4de3f16271f2091752ee3f22270b9582aac3e5616ab0ac382bec62e14b1f8fb6874f43e7a0a1cb18fc79eca54e157abe8fc339416e15d1f857a94f048a3d4d1f8f1685c942e221f310b645147e15ea735938da877ccc8222a26b88fc2f0c3dba08e3042c87e642a865f58b70fc54d474f94e1f8f438a04aec3f08010fff8763c171e1679049e97f9c18960a4b0b258252cea1e159305c987e4c2ca615d305d98202c3b160a730519876cc3fe60a533cfb878d42ee27bef0f409f40c2ba20a11244d98fbce40e4ca0bdf7c2004a4de1e2105109d1bc10ca09b8b1f7c565414221db4bef7c22f43ccd5def847687a0c2d0608fd040185ff48bdf15e334f282672b3df491b0be75a7be3ea60cb3040587db47dae1e79050e8316410ba0b9d0f3498482addf08010a9f82bd4d6364b6f37cb87a0419b215953c77878f4117a5fe70aa78312cbd4e15930abe8202c2d6978ef840087db42ffe47f52ed4827cc3be60b9306298302c119617d30f5a85ad42e821f7d0bb88767419ca0ca2a5b7c20043eda0955273791fd4bb5255750f79877cc2a9e1593062992a9c2c160c4b0be98d88410ea0c7504ca82884143a0b71066e8b9ca9cdf1e3d045e97f9c2a9e0a4b255382e4c2d061e0b0b7e821d2a4df0c4b0b258564c3f2615d305199e7dc856d746f840087ffcb69e6ecf04d095b3ce65e1e610eb08889c954e1e2b069585cac15561683049582cac3e5616ab0b7e829ac11b609db04fd829ec2bd61587057d8a04c5ad272af0bbf85c9c2dae0bbf0bd785cbcbfce1d45059e8753496ee0a4b2a6b9d43c3f9e0b93050082ac43c420a210b3c9598414e60aa504dc5cabef65e16890af185e94122a25bd3657d209414a14caf8fb68768ca15e0c7d0b9f82bd42caa0a7505909813c121550afa39787fc43b4609cd0ae685824d926093d04c582e4cb435472fba8797f9af65f0a49052882c446c26468eb997c7fc42e2e174f0aa787d1c2f1e4c2f066c875143a9a5fe706258592c1296750f0ac987e4c2ca615d305198294cc45e562f0524859248025562f8f7582fac125616ab0ffd82e1c50266f9706109930ac45f08010ff887b2415127d033f1c530be3b1e788f3217550be9bfa0a48b217c75143a9a5fe706258592c1296750f0ac987e4c2ca615d30f39823cc14661fcb05299e7dced1e0a51040087fc416220d1132e782a24fa061f8f0f4083084904a64c32ae7c2694149165cf8ff885ffc3d9215c904e48292415ca1eeb0abc824ac8d9e1ffb39475bb3e809e734f284795b3eafea648f0bc751b3e10021ff10ea2824f43a9a5fe706258292c2c96094b0ac982e4c3f2616530ae9822cc14e60a330ed98294cf3ee0b5917d382dc4ee9e1e813e8182a242b92430ebba7c200418421e212412822942b715b4f8476859f4bd4e1f4eb9a7c20043fe2714f04f0877843e8e08a70b0097a9c2afa0b3d049e97f9ca0d20c4b121887f62e29f7e4f372785c5cba1e1696bf27c5d3cba1e1faeb727c20043fe2748f0ea282cf4127a5fe70ea68312c2c96094b0ac987e4c2ca615d3069982ecc14661db305299123ca09e4ca10b088284415122a270f405413e91361768b027c7e4c16a5404f8ff88768c3d9a1dcd0fdf821fc2a9e0baf066297a9c495a5fe70abe87944189608110ac98202c3b6a15d50ada5363e3b465fe70ba18312c2c96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79f7054485dc4544e4fead250c5ed50e02f7014f80a0e037143fb816c50d117d214198a18476825e43cf21dcf0497823f418061ffd22f7642863eda87213cfbb1c842ba617d30fe98564c18a6165305e587acc3b96768f042c9314c4a120ca30f6eb49038e43f781040061c863eda08330b198564c2ca60cb30f65820ac10b24c5315849da3c3dba34e9065168c879882f6016690bf48718420a530b298252c3c9a8501222f734863c9a8d21e360b5483ea4308012937b6103aa431dcf04bcbee053242850135958cddbf2430c015ca08260582819921c28087fc4d6564beb04349f40c75560c58e890c5ffc3ffe177f0fbf823fc19fe17270f9385b5c3dae0d0f048f8557c177e1de77210820543e520929059485edc14921eeb0af582fad3182092b0f9585aac3f9e171b0ffd85cac11f60b870ea287a0c2d06281316b485cbc2cf2942105a7ad0843fbd8c21a3fb82003e843445f0f406d086117a1d4d52a065086444ee840f210c7ffda58216890b24b208530421d450bdb660863ffe53f70aa282d3b90431fff4b6085edca7ee0b4f46e0b31043f9e1fdf10e087ffc2d06f60155e099c841326179305298564c3f2616530aa587b2c3f96094b258fbaf053782dbc19a1385ebb37830ac549e07af063f1a4312d5e0ef704164a0ac549e087e34117a6542c9e0ddbc455fa08eb0489824ac18f61facdee0c7ffc2f5ecdc10fc6822f4684dcdc1845e974831b831fff04d08598472421561149f878ac2e5608ab0fef824ac3e560cab05358786c12b609fb0ffd8561c3cb61e837060855f43f9e793d5700825e414a20811046482d252a8217af19b38f59ddc020bb2cb60e6b05cd83ecc15360c5934a3bdc6c1bc11a1b07f7024b1efd60c5dec3d0ee0c0ed60cdd9c18019ac1f6608be9c14a6165304a587534bfce445ee960c7ffd59820b4f29fb85edc3a8aecc10ea69477c1342e140f660c7ffc3fbdacc1860087ffd6e8209814060826842cc215450bdb87f7d0983164d3bdf7e3063dd698c10495b030331831eeb0af582fac12561f2b0b5587fec11f60b877060c7a0d30821682e060c54d5bc0180c18fffb05043d92f601059f8551586821fff0bdbbdd07f2827ed8dba0c55143ffef3410bdbbe505168209a11c90a7c043fbe0b3f75a0c293415ea08bd1e7562d06fdb2b940f9a0c7ffdfa82b9410f64bd804167ec341e6a0831843fbdfd418fff82685b2820b3f66a087b257281cd418fff87f7dea83164d38bf92c7ce36995418582aa5042e09a54186309b3cb8a830c457ca061506170e2812fca0c7b94a1b9b941b26182923b2830c014380a7c048619a94185a2827e3928308ed3c9e855743bf609c30f958341bc28334ad50a0c5d1411ddc1418a9a829243dd615eb05f5824ac3e5616ab0435829ac3ff608fb05c3879443d0616834c2082a430c8375fd0af1a1c054e021e87367f977bb5483171b0aac72907d0821e82c520c59c43ce21ed12c07749063eda1da3062582f2c143a1e4304717f10610021ff10b68827447a01ec418fb68d4543b45cc4190e087a0c2d0622c1049585dec3d0e9840d220c28cc422a0a1cc220c3394f3ee6ab506517610613a21e80cc20c80ac11d9e8418476855643ab27beb05ae82673608315350f1d82cec3d0e09350af18200c3ae9ff81a22fbbe037f03176d05b6878b46b81ef8184008bf4cf3eed7817bc0c2dc4ccbe7e38ebc0c574c3fa615930b2982f2c3b9623d2fdc0c20041896164b04a59d43c2b261f930b2987ac42ba60a3305299997c3d01a38185739f7bcc3bd8381d580a0c05290215414e4087a0c2d06157d0b7e8280cf54ef481040087fc42ffe1fff7e40ab2050d021dcf0f278795c2c7e0bdf041f825e51c02173d42808312c2c96094b3a878564c3f2616530ae982bcc10160d0b051987fcc14a616f50f1a87a049e56c681855882a230d03da810b8b97b5c112dda81c540822f4a51e174f0aa79d87b1503b2812cf78553b65031f6d0ed1b58042b061d830bc18258d6001fc818f6785fbdb9035ed7042767206180224a710e06b2063bee1e772f6b855dbe9030a4f0ecf97b5c139d9481852885944a9fe16ad10e1854d49c3e1e830495821ac3fb609bb0edd827ec1522395b3c9e833241692176d066682a342fea4df70b5d67c063c56172b049587cac3ff675f6fb80c79ec3af6092b06558281c9c3da7018a9a85ab5e20187018535855ac125616ab0b039387bd6035fe730ef6ac062a6a788f2ef787fec12561e3b059d87a1d9202093527ff60c061a2e179704a88295c19ae1dd7051bbd4039a0315e30b5682db3ea0351df04ab6d40616e617730ac982e4c10661dd33187614063eda153d0b9e82873b2030a4910e087ab46c5e6fcce480c30042fc20a50f880c578c3d0e092b04359e203c2031535408068406133a163d04ac60406100e0b2b06359e203bc03086b05359e203dc032913258f6b80611da0b5d05f463806d6566a6afb00c870499fe1650eb00d877c105e174f04bc970ab8c030c010a9ab6005b80225890bbd87dec11f62ac1049582cac3e560a6b051d85cec2a764dfd049a829243d5a65ccee00c30042a6a5def3c4787fec4382092b061d878ec1676093526fe829243d5a6e1f045091753b0031eeb0af5824ac3e561ffb047d89624bbddb001a33f956dc3e461ecb0ee58564c2ca61fd32bfb9e6dcbb6d4fff8af19dffe100657ff8b5687dd2cfff0c010b609b7f2f7ff30c70af156ffe1406099d046c895aae7ff15350535859ac3cd6156b049582cac3e5616ab0f75878ec1676177b0acd87bec2c0e0a49049a82c44c882224cbf7fcfc442ca20a6b0f35824ac3e561eeb1c6082eec149216ad257fc75b416da1e2d066658bfe494e1650a17fc294412560b111fe95b3fe12561ffaa67fc29ac12564e1eaa7fdf4b4df9964ff9e608294289ff1ec90b449704ab1ff097931995a3fe2ffe1fff047f82be43bcd60ff8bff8311c15f209a6afbfc24ac3c562226a7bfc5ffc3f2e467f054f59dfe2ba617d30fe98564c18a61653062582f2c3be6) (ReplayFast.packedGroup 6 0xf420d0e8c20041326170b0f4587a0417ea1e210690876335da30cb30f598564c18a60993041985f4d8e41e6d184008280505a2dad106599f57c3d65dad1862c87e6411cad2d1222f9997cd0be1fc33b1a74b463eda1fd30b2999e7c3b963d76c168c20042f52086904608325c2ee20d2528de8565c152e0b450f5296b643c09e4d18fb6833943eca79f74220820cc146615930fc9832cc3d96164b062c8216411461f9d3da17834610021f6d04c98312c9a55ff51dca8a5d4413a21e4d0400b754488befb81485087a043eca3354cba8c79356a02608f0b7cb75442ee215653cfba110417f208330519858cc16860a690ac987e4c2ca60d3306599076c2c96082b20ef775463eda1da30ae987f4c2b261653062582f2c3b96768f2de09314c19468551847182f0c5671b951840087fc50a020c4b0b258792c129615930fc98314c2ca615d305b9828cc3ae60a533cfb85be54ca2e6510bb88248c100a1ff90534828958d021e80f328c25c5ea41a6518f269d43b8ca317ff040587d2c3efa0bb4ed28c26842ca19a51fdc0a3c442caa4b1f061a629463f1ad2517a806c947f7028ce0e928c318412ad925184008585daf221f8d0ba6a5e442eae09570eab85514117a1e95222f8b1e44e96672112f1820d4146a1e81052aa3e443d2e0ac55428aa584192da8518476854d4bbde0d250ffd8201c12560b2b0f1d82cec2ef6155b049a824143c0a1f5d04ce85ff42ee98f918ba18a14c2fa22412ebc8f16446c7597918fc6af64412ada7918b238271c164e0aa76480829ac12d6156b4380824ac195616ab0b1387a1c3af616070b41a76443f1a0c275ec8c2bd4117a6878cec8cb88416d9ed91c2c887e356b2209450b26b90436b23959152c88285b2b23a5910aa2aaa434b231545130371646148a2606c2c8c7db43b46f491794885515c822aa914df0bff85d5221fbd043e831f42e7e082f130382bd412f2174d04df822f43d2a165516de87bcc13e60bf30ac982e4c2ca609930605826ccce4209b5042c82844c365ea91fc08b7f83552308b70fdb876dd1dc1f2918ff882c242e121e5704eb8285dffc21557057a855144c0e174d05ab822f43d2a165512167d24610021ff10fb6829c4128ae4110630b6a85812215510ea88275c2aae1d71057a8574c2fa6159306298312c3be64b1f3ae0702463b46871105b185d8c2e7e0af5045eabc462caa0c354788c7bcc3be6159306298264c106617d36388de7dd8e4187118ff88768dbfc20c8905048242418c61e63040f82bd528220cd93c47b310503c2b3e1045e94f0485061ef304f9877cc17e6159305c98314c2ca60cd30f998582c2e160c4b06658234c18160b8b046585f4c13665939040087db42ffe1fff0b2ab58442c5a0bf54108826542b2a0a1d0fbe87a043c224a930b0c856d43f6a66a8eb08c200418021f6d0bff87a5504221fcd0eb685cb414a216c104a0830843d021d910ae8879d42ee21dfd0fb282b7410b182118528830043eda17ff040885b04667209410fbe8308419da0b9d311f65047b9021ecef208c5fbc3cae0bdf041fa3b83f02308b74df087b3c12f2ffe1040f85fbdc0222f07183d9060c13423a7af008c5d34117a0a1f36098f6f3ffc39f011c90bd803bfc31ff10ed1a3b843d9a09cd0ee6858241a1208630b31b2f843b6e26070fc682f7c117aabe14df0f310503c23920d5f0ea5842f9dcbe18538b0f842c9a0bded9f0c79ec3af6092b06558281df581c3e18bffafb8419b2cc4104d082f7db542153f057a955d4963e1f3d06258564c3ea6080b0fa587df42d6a15b50aca8784333c30af52aba92c7c18960a4b04a58564c172616530f798262c14a6aee0c0f0c78acd9fe9860df70c5f3c12f20bdf045e9892b5dc3080136499fe5b1dc3c7610ffd8201c140e1607049582cac195616ab0f1587bac3d0e0c6b0ebd855ad61c20a715170887059a0209a10fc6b6a8345c3f4e10bb682db44382cce1327fa7386180215350b449237399c3e7612a17633870a02ff80fa70c30043f1a165104d0a3484a85e16897550bee050a02d8a10f3c824bc3b4a0a510b608d704ce19b0e190e083004134239210f5bbdd859a021f8d57b085a25b20224a770806bd86a85e1d3704bcaf683eec3a7610bb682db4c9fee7618b448d7034ec31f8d6c3071d863d06168344b08981c3f1a174d6eb08e4842ac21e2b0695a7c0530c2092b0595879ec13f60a7b48d08d84c5341dd618ff8b3105ec02c9617c908592532c215df0eefae58415120a3317e987e4c2c968500dcb0c22b477723b58ccb0c22f48a86a96184bc9d54b92c316897ba0625875342bfa10b44ac184136e9e616620874dc3d6e09790526b7986117a6332cf30c2685f0c2da615330879ec12561e8716b487adc149a7d1ad330c300416da35c10495829ad00c1da618600823b4f11efac1047ea618412561e7b0f5b82db415ea09130b2a8578c14a215870b6087cac128208fb06108267411ba0a4d040096374963e1f3d04a598e7cf641f8618fc687addb0c308bd2c6e661862e560aab0f9585aac2b0e0afb70606c186180287017b009387cbbde092b4030c29442d82c0c0dfd0e5e85ec020a032ef7a0684166e1d370fc687adc3cf2bda0cbd0c26ddbb429ba10f5bab2843a6e097975d0af683374385a106007ae861802a1a104bd875ec16560cab041d856ec2bf6096b04a69e4f56d4215b6ded0c22f4eaa5dda18fc6b66841342cc410e9b87adc12f20af53aa9874f43e7a09d505ea9ec830b43b941052482605f181d9a18f5bab284117a7822d4d0e8c841342e1a0c4d0e468414923613234782943234316896060786863c9a86a0d0d0c2db4122675fcc0d0c30050e02f701040185db416da1ead052885b0419928640db50c78b4d70609811cad829441692168cc350eaa85d5429aa16d50c288d49419aa1d650b1b03d54386c1227f6aa873142b8a14550fee050a01f2a18a9a85db416da0b2d1ae0824ac3f75c2a18ff88264c2f2615930fc98574c146651b8d650de23d3182542ec650c20043fe2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x337757c4828242c121e29333f6be2669422e417fe863e263fe21da36484832241412090906318798c2c9ae0895d4485655d7119b8984bc9b04bd71308016f448564c132608330f9985fcc1896b9893e2a877cc17e60c530b2985f4c2b9609b32c9cb96242ee208c1062c988fc11ca7aa8f2c4c33943eca08a3042c87f0c1231b9898b2a855543c6a20c10f3499e7c3ffe623f369f82acc3d660b93062982e2c2b96162d0ea1ac223bd1308010ae9832cc3de61ecb041aa9a2418b208c120ed826343ae1a6898fb28239416e2098d04516ea2610021fff0f408264c3b26179305298564c17261f930b2987d4c2ba61ef304058762c3d96084b051987fcc12968ff10f1a82ab589121e9504ca8b4d42aaa2b40e244c7db43ffe08352909855543c2220c15844876743a86162d0eda6c2263e460ca304c69f47bc1130801050087ac43aaafd090f4a826551612bb090ac985b4c2ba60cb30f658ad543ae20ce50fb2828c41946fb098efc8316376131fff0b8587a2c3f160bf505568763316130af525f48b99c56821ef30fe18564c2e161e8b35907f4263eda25e31ec98864c3de61df30ac98314c2fa62b55067287d9419460859062c87e75c1a1f9098f3d875ec12560cab0f75825aca85dc9098ff88768df0121ecd04e6857343b9a087f0abf858241a1208630b3185934b3de0cd95304a67849526153f0ac98574c97be6abed304c20043eda0a010acaa67842a7e6abf0ae98774c2fa61fd328de8564c17260c530b2982cbc13260c4b060587acc3be61dcb05019f15414aa1555120b8287410221e690eda831643b3a95d0c204c5c94bc61f8098b269877b70131ead05b6879ec3af63f110495832acdf9a096b480474026c5fe0c00c804c3004494e3f10d004c5ffc3bfe0bff0beb8327c11be167f0b7f87bfd8fe287f0c7f8c2bd4a781f7f18f7582fac125616ab0f3d82e1d9a01c7f18fc69477b0fe3b8f10b26a1b04100244ff60f887665b6e215930ae9834cc3de6080b54f89728c15eaddf106909a5fc56a9ddf1840087fc43eda1e810bc98294c3f261653051987fcc129679f70f1a82dc42ee216b17e2093f8d4ee23700d4f8c20043eda15950460879a4106a177104eea9104f3edc1f1840087db5ade20a010acaa3c44106a09dd33cf9a17c6a02665edb78c30448d35d6f18400bebc43c420d213a879b43c85bdfaf1840087db42ffe1e8104c98764c2f2608530ac982e4c3f260c530ae9832cc1166098b05198322c18b279f70f3c82dc42ee233774520bd50412320bf5045f87b7413ba158d0b96b65c371e3b1710b26b6dc42b2615d30699832cc101686c1040087fc43eda085904bc87d942ee208c115aa87a042f261f93051987fcc66eef5410544bf1043c6aa7718aa4825243ed2099505ce876d3b6e30993041985c2c3d160c4b3cfb92c7c89fe8d7105fa87db42ffe8f111115822fdb2e2172d364992a4cf8aa1e692e29635c610021f6d0f4aa97442fa60c530ef9820d43aaa15553fac87a03b2e30c0105b6879ec7e226b83049582604df99b1718b26bee04963e1f99065987acc2b260c5304c9820cc2fa6567ef738c20043edab8714ad885aa43d52154705a38345c14ce0ca90efb85515d4e21f8d0b26ab1c3d4e3ec714538a31c43c6d8a71cdf0bff842e9a15770bfb8203c12f20af50b2a822f43d2a1799110985f53d8e3cc715638e96443c6dcc718538a31c618c2daa10bfb82bd4117a1f9904d98594c2caa0bf3061a6e1c610021f6d058a85c543e2a1dc70be38215c14ae09ef052f82d7c11ce0ca90ecf85514117aafb16ad8875353761afb18fc6a6ec4156effe10ba685e7c10be2dbd0f79877cc2b260c5305e58572c47a59bb18ff8829c418c2daa1041a85e7c3de609f30ef982bd42b260b930629820cc2c160c0b0be99e7dcc8e617710544825242a921eb4ead8c981c156d95b1840087fc595621f010f7087c241112084705238229c2b4e0ca90413a06c42a8aa1b10b26a7ac5436326070f23706c615ea33c0c0d8c7e342a8a9ab10f23a7ac618c2f6b0f758c2bd4e2f5aeb18f5a85cb43f9a1d6cfb58c22f5b562788f4c60b1ac54d6368dd051371ac6bbde1ffb0495937f5b201dab1ac7f8331b35639be10663825e5bcc1cab18fb68768d216215830ec185e0c12c615630eb182e9c106e0a370bd18205c1952163f5c5887e34a51e15454258829ddffc20cbf14f18f1ab09630a710630ac0037163d0b105388251418c2164d2947b6a84197e0af55788742c74b220a76c858fff443f4e08670bb38279c17ce0c470aa2a58c412ce98c140f0acf852e62b731869485ca414919731e69887e3415ce8b3113c1977bc3ff6092b0f43b2cc418dab330e598cf9043ad98b318ba6ab4c418cdb3318a9a87b9c3d2a7def13c19117c58f25def3390820d43ff60a55133e6b4c618c277bee698cdd6c2eda0b6d62988319c3c9a0ae70630a8e038a630a714a18ac4c43c5a0ae70524be50410520bf13ef7bc4c61342f630d898c7b9c15ce1e955098784c62d128a30d098c3004fbde62f55b1882685ec621f490ef885c84128215412ce17d8c6f47a0a48db18da20c7c5a0a48cb18c336412f2d430d318c300411da15350eae8570418a9da31c6108294c88be165304a5a140314630c01052487d2415928c310ef8824559a02172104c38561c16561f2b0fb594884130a0c70c618c5a24159228213afe750c748629431852682b9bc8631d4d0573690c708627def0573610c720620ae731999208c1a521729052487bac17d6092b0b5587fed0a819031d01898ccc15cda03184548319c18c20ae6ffe8c30041952a79176c8825442ea208d10bcb8335c3bae925104a2a2945fa42ff510f4ba6f4577a385010f26bee0337a31f6d0f26b9345cda2e5d15768bd7442ba61dd30fe98564c17261653062582f2c16661dcb3b479314c19461f9d20ef7d74616e20801222f9f8e32ba308e506517974764a285d0d2e8c5dc43da28ca0c2e8c20055da20c590fcc825e4192eb3e105b685cb543a215930ae982dc43c42) (ReplayFast.packedGroup 6 0xc518da8cc54d42cd60b2b0ff5821ed8a33092d0b64614662ffe1fff05388251598321e15050aa58642efe08ff067f82bfc2e4e16d7068782c3c123e0d1f0aaf8757c177e17bf0ef3b5865a2421e3d6e0c87f7bac331fff79b4658662ffe0ca90fd38299c2cce17670fb38239c19ce09e70af382f9c2fce1fe7040b8305c108e821905738318588d18219f738878f415cedc198630be02338331fff0623832a43e4dcc19fc0c87b842c8e0b4704e385f1c164e0aa705d3a9ea4184df819840087fc42ffe1fff43b487c0411020c8104f08578417c21f0904448211c148e1d470f6382f1c1a4e172704538329c3d4e15a70ed382be43d261df54ad8878f5f7d20c6104137efa76bd208270ea6b97a42e4aa6b16300854d579d20a490f75827ac3bd60beb049582cac195616ab0b7d87fec2e761d3b05c3824d4f7fdf5e9fbf8829236bd3b8e90fc6a97a5cbd3dab10413697a703d20aa305a68209cce721e27630087a54144ee449057a87bcc13e6159305c98582c1816aeb160d8607a658f2082772248289d79d273ff507490bfd1dd3153504cd85bec3ff692e926fe8292413d61deb0595832ac2e761e9b0e9d82364126a256b05de8578c17fa57fec974c280c15060a510b1c82c44c8420a48de74c7ab5a9d2092b053585945a012dac17a74d0734653a5becea74c3004e30a098137e693914134a16c6fc74c7ab416e9b8e9ffb48209c3a9adab1163cb9124144eb8095874dcffd41d2cd01217f879eb41d30b870b5582faca85dff6992c48209c2ef608fb0b26824ac3e561e7b0ac382db59a02172d0513b06c47f82e448c3b4c7ffd86d2177f067f85b5c1a1e091f0aaf82efd46d1f369867a857d43fbe0b3f0630bfea346d3fd21736070da76ad216cd046b8583c2c3e165f063f875fdead20c610bef7d5a74d8217dedab4e65a41a2a0c5704fb857bc3cbe1f5f0f6fbf485b2d3a6c105cf665a742d215c505cb82bdc3bde1e1f0f8f8267dfa42a6c10ff7685a74cd20aa9048b85bdc2bee1e0f04478263dfa42d668e734c54d43f761e7b059685db3acd31e4d4b34fee05d6020bf6d334c5ffd38d20951068b85e5c14ae0cd70eeb82f5c3fae0a370b1b8219c3d261df5057cbb9c43c7a1e4d222fa3084c3be0956ce34ee1a43f4e0a670bb38239c13ce0be7040bbf48577a2f8090573711a619ea42f57fd482b9b70d317ff5fd4833d4e95258f5217a877d418c21dff0beb8323c193e08df0b7fbfea300d308d90f9c7fea62c9a9a50dfd4c5ffd8f521e930eff85f5c191e0c9f046f859fc2dfe17ff051fa9ea618c284c0e3d4f54a43bee1e4d4ad4b8ea413060c370f4f85b7c2afe09ff6d186cea63eda1da32de0a1543c7531e5705ef8767d184217ef0bff828fc107e163f6ad4878f488bd8da98bff877fc2dfe445eead4c2be5035195a98bffbbaa43c7ad9a9057c877fc2faec9a8ecd4c5ffdfd52528f68d4b26a6193e08df0b3f85bfd1541d1a9c0d487a7c2dbe157f04ffa2a8303530c3f77387faa62ffe15d70beb830dddce1eea9fa9482be43cae1d9f0b1f83005115217ef05ef820fc3c7e0c3f5654826056a5208017268aa2a42b5e1d6f05a2a4aa54952092ec954c7a941932bca904958766c3d0e53b4de54c276c122a0d250592b030359530c015a94855041282dac11e40752a614920b1106649ef5b49531e7928de85dc411820c5906598564c1066665ed454c2745baa21770c454c200414020bdf0bf7820fc1002e7290b0c87885c9a20b710ae987f4c2b26165305e58772ced1e4c53065185f0da481e729c394b93457652db28c394c25e4d6568d28dd94f754466a9db29fdc087ac5b1420b7104728574c3ba617d30fe98564c17260c530b2982f2c16661eb30ee58ac243f320ca30f2187da31a53097925f57d4a62ffe0a3eda94fd0841001d5298bff83185825217790ebc82be43bfe17d706478327c11be167f0b7f830bc115e164d4360946f4e7aa45bd6388704a610021f6d0bffb00a42d521ea904d48785c19ee0a0f0b8787c3c191e168f0f4782c0417daee710f1e87e6419661eb304d98564c18a616530669820cc18e60ccb05e585f4c2b960bf33cfb859343fe217ff0bb8b912466ee17f7054482e443eee16490b6885ddc98a6ac81128483494168a1dc30afea40a4122a09db049587a1c2f0e59d4c814c22943d4a15b905bb700a610021f6d5004b5724162a1715042b827bc14be0b5f0baf82b7c2dbe09010b8087bb43bdab8710f1e85934106a1ef304f9877cc17e6159305c98314c2ca608330f9982f2c166617d30ae5826ccf3ee17717a4083364ed1e0ca35064877e43ed1d5c98fb68768d639209830ac18760c2f0609630ab18758c106e15ff7738878f42c9ab000d8e4c7db43b46f2490bde87ef410fa0c7d053e82d8c2ec609d704ff82bb413da1fa30531bb9c43c7a08010ff887ffc2c9a8f11722485cfc1446d601066cbf5243aaae7490ae98774c2fa61fd30ac982e4c18a6165304c98334c10661f3306398302c171616cb0f598772c3d021595606487b241012a0c90fa0876d43f9a162d0ffa9cffdf2120a510bb682c44199a0a491290876eb4193f1490fcc703263fe20b910544adbc418220a690eda830b415860ca30b32823943d720919042c79d26100233774da487a042b2a665f1909b7a2336931ff104c985e4d854215930fc982b2c3d960a3358449e7dc15125b2105617f5263fe208350f4a856555c92337768a49f15413261d930bc98564c17261f930699832cc11660a333cfb82a242ee216d122bf87da5e29309190f3c83163a2931eb115aaaec243ae21f650f14a11042b2616d30659bec241461ae4984008574c2b2609930b8587a0417ea0c210f5892a4d7612172d0f649c614c9866b830495829243b764afef924c20043fe2d8490aa887544161217090aeb830dc3c02ee710f1e859343ae215d30fe98564c2ca60bcb0ee5a9123c8930af52f19691264a12677f3b4785555a4820ca2ec24e3e243c7a4b1f06258592c129615930fc98594c2ba60a330529859343fe2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e7057aacbe6850609930bc98294c2b261f930b2987b2c3f96094b3309673e64e96445f2ce18978d7632154147c88759c158af8f905f89dbc598f28b78fc7cc23ac15d6092b0f9587a1c2af6cd00e47cc9e0c4e96445f2ce18978cf8aabb190aa0a3e4414aa1d67056283495baf297797dbc85dec1256099b04ed85bed12f197798ffd8581c125616ab45bc9e903f6f393790b5688d8d16f2092b04cd85beda2f18b798600878ac128217b105b364de76082092b04cd8276c2df6091548bcb45e3baf394b905b3675e613420835051a8295415ea16e713a59670c4bc6c67947c887bc43ace0d257b3c824ac133609db0b7d87fed12f3091548bc8af45a2f3e1790af1645e62b4a0b66f0bcc23b42a6a09870ec382cac1956173b0f4d874ec126a224d0bfe96ffbecf315350f1d82cec3d0e0935180985dd38cf30c0113a59670c4bc6154147c88759c158aec790f18a09e412561e2b0f43825059a02172125ee609e618021fab0475823842e421df0f63cfd8c43dd6cc798495879ede541f4798fa6827144b12673934e196b74e306177b0bb6824ac11d6f3597098bc4c350f3096704bc85514eaa5f079d61cb2d650672af39505cbb9c55172d1b9289087e342e9a9bb90aa2b2585f282315f052488704125609eb0af5827ec16561f2b053d823ec6c262e08cddcc300411da16891f889b90534b21de50fa2823c42de23c930535859ac2ad6092b059585aac3c5615ab0f758346c18760c7b0f43826ac2bf616076a548e2e478c248952bf58300c133a0ad50b4c825743cba08213204746e70572a1b90ba68e9eb437308ed615c85a242e4a0b110f28829ac2cd6096b0ab5824ac16560cab0b5585dec3d0e17870ff58566c17b61607322082a0c14ba099d0af182f75a57236d9130474ae63dca512119388e9942e25c2b9e2a08b4eb05730ac5183d8349444fa21c10ba68c9843c620b1137208e2e418da2e08ca5cc30041492cb990f7582504125617b105358b52b317315350596b2cc3517315350b28829ac12561e3b059d8e304126a77fed05cc5ffc3d4e17d706478327c11be167f0b7fa3ce35e731f4d04e2a8d631e7317ff0a9a85514117a0a4d46d48b1e4ce42222b045f8fc442ca20a6b0495878ec16761e876680824d42e9a15bf0f4a820d414aa36acc19cc5ffc2a6a09a10b308e4843c560d2b0b95824ac16561f2b0bf58276c3cf609fb0ffd828ec2e760a7b0af5854ec2b0e0935591c877fc3d4e17d706478327c11be167f0b7f85514117a0a4d46d48b1e44456bb19045fbec659a020c2f0ba682bc43de215bf7b1887a542e4a0b11041a824542d920a550636884841a261d74d91ccf50453421545611c85a252cb1c23985248d84c10da17250589824543de22606d61cc300411da17ff04a885d443ea208d105238345c2f2e0a57066b8775c3fae0a370bc08562524a2d7910f1e87e342e9a1f4d4bc88255c2eae1d570f4a855156db2445f13a58978cb3862f2b3e2aa3e45f6320a550f4b8325c158a0d2565ec824ac12b61e070482859741385cbd98a9a8346c3ab60adb0f1d82cec2ef60b07049aac10411da16ad0bba85ff41406099d0f4c8308c12ba165d0bc287e94e5d5e5d98bff878dc18ee0bb7065b85adc2cee0ab7053b822dc142e1fb70edb8251c2c2e0c670f2387a4d96b21df57738878f51eb209a1646c82935b9b215454b6ca1d636db31f6d6d8c8768b2db32c797224826dde5b20a4939ffa83a43dd6092b4774877942dca79fd34567cb663d5a0c01616c824acdc3e08a138c270b663f560a6b6804bd3a419c1dcd992c485dec11f6092b0f95821ac14d609db0af582925d1b20c45052285cdc3e6e09a5048a8349539c1e8d9c3acb1804b1b9c8d98b4485514149a87590588a7d657eb22c797224826dce7fe0a50dfacc2a8cf4720a50cfacc288c58f2e4495874826db1eb32ac112c4855154eb216890526bed634eb30a4d34418c9830eb3a9610e9b7ed6688be2c7911159fbfc136deb598454832a418cdcb598f5bb4d6415cdf3599f168d1ac17e1d3598bff9d2a57ab20a3ed1accc66c57822edb7eaccd1ec2ed9bd598f49877dd5ab21e3f52c86b5667c261f4d0413858fc3b3e1e3f0aa2b90454cb239210b3082bc43c560d2b0b95824ac16561f2b053585fac3f761e7b04fd87fec1476173b053d857ac2a7615871ea08da8418da96590b44b52a46c2617250b646596614920c29356e6996792c2ba59193061966122a0a850f026e966dc8230e14d2cc23b4438222c10495831ecdc262e0904368244c15060a5d176c709662ffe1fff0bbf823fc19fe0aff0b9387c9c2dae1ed706878247c1a3e155f0eaf82efc2f7e1de70bdb87ca54f320c151f0087a1c2b0e0b87049587cac2d560a6b047585cac17d639212a3482cfc3fbe08bd47cc87e3415ea6878c7ccc5fc417e24e310fff82924176208eed3ccc7ffd7b320cf50afa87f7c167e08bd75ccc551557330a4d243c72e663c56172b049587cac13b615eb2ae782453473308bd243c70e66125683998535823ac9ee1bd99e890878f53042d99904d0b25850b32164952ccb0c64158a3d053b78696663ffe1f8d7ccc61667f2822d3afcccc7f7c88be6720ecccc7ffc3fbe1fff7a4c87e349e420ac5754c85a243c620b25222f8b1e57632fb191aad87f3c122a0b11418cada6472423de118776da663ca238b90535859ac1a1a092b05958316c3d0e155b180a98d23d5331fff454c9a374167d8a99969dbca662a6a39210ab0859843c560d2b0b95824ac16561f2b051d85cec2bd6153b0524824d57e31f4998fff854d53e32f941169d8e4842ac216610f15834ac2e56092b059587cac1476173b0af5854ec149a0a49049a93c8458f2e449059fafc6779520c2922ea67c663ffe16890b24b0c64149a445f163caec65f6321fcf0588934850e333c570f157ec6612f24b62dd8ccbcaca545db198f79877cc2b260c53062582f2c2b96768f26298328c48a61d43254c70c663ffedbc0c18cc54d43c620b115a8c8594472421e2b049585fac3f76) (ReplayFast.packedGroup 6 0x1da128d3878f4a51dfda5aafbac0037b4b1fff7cd2831242f8a1fc50ae387e5c3dee0bef068f8227c2b3e1f6727bf8268479e5f9a58fffa469410ce166706738579c3bce17e7040b8305da14a467ec8d2e86943dbeb0a4d0d2e5a943c7ad6a56f528263d2149dea5f752828dd2149eea5e7528260d2149cea5b4338a284b46e5f7f0ffd75a96174e90a4cb52c30043ffefca506208290410921f270b5385e9d9202467f0535879ac2ad609a1049587cac2d56177b044d8581d9481fca58fffbd29415ae090f0bdf829fc16fe631f36547d297e14a94a5051bac293294b0c010476a62942b521da904c79477c134252a8cc52c23b5a2425ea70b3e9cddc8cfdf0a584c1ac296a3bed0a5ba47a4296a3be445f17d36829643b609db152595efbfe4b1535052487bac1256086b053585c6c3ca21d590a9c82a43ae4bf2a10bb68b56c19922656e392d4b342ef61f7b047d9a20c12560b2b0f95829ac3cf609fb0ffd829ec2bd6d4a90f2868c965f4e1fa10ed08264c2f260a530ac987e4c2ca616d30ae987bcc3d960a330fe58252c8e6da525847685c6c13f61d59742082d7411f61f2b0ac39f9a412722e68f892faf142d45b125b433a1c053e027aa6f092c5ffc3bfe1ea704d385f5c3fae0c8f05478327c153e08df0b3f879fc2dfe1fe74ac285664a7ee0c77491287e35b449ba25856482453b44b1d457a949477c5f4e0a533647a36a3e44b1ee90b749d183a44b17ff7522648962ffe0a3f0ea287535184a0b6d0f3d875ec12560cab0f15825acf54d8c258b969477c13422fa7153a827551b51a4258bff997b3884b08ed5ae282a742d3a09830ed3830dc3d1e1e9f0b6f855fc13fe0c175c0482afd7f8ac0258567a00970a32c88572ec6ff17430a16770f26a37143c7dafc59160824ac3c560adb0f1d82cec17f6093510e0859442cd60b2b12408c2042bf62f74f5e2c221c190e0a870b43824ac16561f2b0655878ac15b61e3b059d82fec2bf61ddb06038326c444e093517ba637163a8af6c528ef6d7162ffec2c50fd38299c2cce176704738339c13ce0be70ff38205c108ee2c55b6282db46a761ead041485b9c15ce0a4d77629cf7417e264850f1e8dd6bdd8b0c670ea282b9ccf7ef6c5ba4790ed36d8b1e7b0abd875ec12561f2b0655878ac2ef6089b0503894643d06e84104d09cf7418ce0ae70ea287534cf7de2c58f33a14658b09c2c58a9aa191416da1e7b04bd855ec3af60b7b049582cac3e560cab0b55878ac18761e3b059d87a1c18d6089b04b585f6dba8aeb45049ab9d1414e2f985428c8751412ee1f47066785d3c2e2e084f0f3b8293d7012094f0f27875348cfe09a117d39723cc909e7458600823b5368a1f810b8e85b55f1d28444cda2cc66d8889eb458600823b41a2a0895064a82f1c18ae09f70af78797c3ebe1edf7c74ab6143f3ddd458600823b5430ac145068a82254192a0bc7062b827dc2bde1e5f0faf87b7c2d6ef8e90ea2b56143f3e091550a287944f7e20b9f0eac875343c7a43b4d0a2c2685b2d1c1458600823b4f54e0aa90ad4876a43a8e09170b7b857dc3c1e088f04c7824dc3cb21d4504d0b59a30c8b17ff0f56b2914151e0cdf5cc27a916134251df051f72917f70ae04542228aced888a85190ea28253c3e8e0ccf0ba785c5c109e1e7705278553c3c9ae44513e08a4f43c7a43b50f2779116134251df0f2771117cbb21536c222c2aa42dee15f70f078223c3fee0977428c85514126ec18504d0bad0417ede0458600823b5430a87850554856a43b521d47048b85bdc2bee1e0f04478263c126e1d450f2694aa413429668c3c2cd4ecf5edfb85868a82f1c18ae09f70af78797c3ebe1edf0fcfab615430a16b70ea2879353b0a27c1149e878f4876a0b9ecec2c2684a3be0b9ed6c2c593c2a8a0b9f7ac2c2bd56b0b0a4d51cc75616dc4215e2cac2c5ffc119ef98562c2ef015cbb18585bd53be6162ffee184dcc2c30a4135a15e30bff8561c4f821f2b356e85cac18ee222770c2e1464119da1858bb0b061653563fccc0c2c2db4117a9e855b7c87e7b3d0b1ead7af47ba162d129a84d742ce6654d0a0aeb7c7c87cac3bb6157b461885db34d0b3e2d0bf8875ec16920cab04b587943350b0b9f6542aaa163e8a156ee542ed2143cf6097b0ebd82dec12560b2b065585aac3d0e15fb04b58281c2fb6f9090af1922541a266abcfa42c24c43e19b4858bb6878b419920c5f0f4a8b15c12561e87668087e7c109a0af50b2a8d7a3910b08ed0bffaf01413061f8304218290c15c616e30ed385e9c186e16370f4787a7c2dbe157f04ff878741a3a0bff060bb2d643d26c1055282b6c1463362d20ed82cc66c16da15457ca0a541472421e2b0b95824ac3e56086b05358276c2df61ffb0443857ac3d460a4905dea738418521e83048a874e414a1950595e08d1ac7f99a5058a9aa24146336ce690bb6824ac165a1e2b043d8e48478e1890598cd85db41992a1051d9da1c647241a1058fa287bbb820b1f8d0ba6876fc3d2a1545045e9670d6db2274b16de8978c88bebb19055fa3e45f6320a6f0b1782b141a4a92050f188241412b6155b049582cac3c56166b1d4d64817e532165105358f0f412561ead1fe96f016180217ff63fc87b843fc21f8904248311c2c8e0b4704e385f1c164e0aa704d382e9c1702c9010f49a42c414d6096b0f1e824ac19560c3b059d87a1c3af60c270aa2a3fe43f1a174d049387a556db22dbd378f63fe616da15e3052685ab488be2c7911158589b8ff317ff55fc8f8043d261fd70ff3957744f81abf9d1fcbf7e43f2e1e890fb385515f282355b10ed68fe615ae15e718cd9b2a3fbf317ff783c87e9c10ce0a670bb38239c13ce0be70ff38205c108ecb597738878f5cdf2174d7b7ca3be4149a1545222f99c85efe291f90524b3be4d10591f98498878b42eda1e7b04bd824ac16560abb0ff585fd49a3e215ae77cfe505ec618ef98526aa1e3edf316e75b7cc2bd5d731d6f98a9a99ffc8fd5e6f98f7387a54109aa8797a3c855156db29d793441b23e539f2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa18518cd8af05fab20a48cfeafeb55ada9efd58fff82bfc3e4e1ed705878347c3abe17bf0ef394fdc2f6e164d76607ef563ffed1d555eabe395d7abc25905a76af57fbaa1e9351ea87f1c2cae0bef04afa775419cda3d5c0128799c118ef1d4feeac5ffc17fe0cdf4ac267757e3aa0d1505e38315c13ee15ef0f2f87d7c3dbe09df0b27a14642d6eee8505cfa06143cf6092b0f758292513abaa8563aa7c757004a0acf676a74756180217ff0fff879042e8e0b0f05478563c2cce1e937d6a82fdb5dabc7556d2a73b57004a1f1743ca879342a6dd6d58ff785f7c12ae0bf729fb879343d6dfad5d96a857142f2e16f70b0fa2b55004a084ec56aec494fa1ecbe4d96ae735414ae15f70ef78597db9aab12565f285d1412dddcd5c0128293b39ab0801546a82a0412a2091705cb8235dd1aa53f7050b875343a8ab1253e0b82684695a174504cb7a357004a1716d46ac300411dabc550554856a43b520ba90ea382c5c3dee1e0f04878223c131e1f81048e85c74149af754c7aac200c8005f755d12a825dd0a3209375d2a82685f6a9c7558f6485a258849fb55851185514117aab55346e87fdb56ab965551aa879ec2af6092b0f9587a1c3df6b554d1aad117c58f2bb197d8c875ddaaaa1eeb05f5824ac2d5616fb05c3ad556177a2812eaaac54d5d2aa0bbd0b7d824ac18761e3b059d87a1c2daa3140f4aac54d42d0608030af18261c3b0e0b2b0655823dc16b60a3b0b9d85c1c3a761f450b6a8308c126af8e90bc2829243ee291f96b92659563ff6092b061d87a1c2daa3e41370f6e95643829a54ed2aeba1464c19a55851185514117ae25505de85a0d24aa64750ffb64956100637c0f12ac82043df5a255fe2a85b142ec252a8fe2af2a54126dbc55840087fc53f2a08810af082f8411120a470f638349c114e15a76fca85664dd1e1d4d0ea2ba1542e8a16c6f42ad16fc954e8965051382bd42ca209a1296685a0c2dfa3ceb0b2a97f9c48420a74efcae00943e8d9f95c54aa00942e9e1e770aa78753c189e1f176dca87e350f2a164d622261e5660f626070f2285e3bb72baa950538b6a55272a0c450fa28981c3de2a8b9184964e570b2affe14aca8e4842cc21e2b069585cac12560b2b0f9587fec1476173b0a9d8561c7a819595bf6cb06545582174d4d2c61657032a7ed910e0b06542e9ae1954d2c8eee42d06f9211c18824ac3d0e3568f0cac23ecdc827e20e0caeba145a7581959c90878ac1a56172b049582cac3e5609db0f3d827ec3ff60a7b0af58a6852cb21689434acd84c10da1725141076a56d36a500d1c90abce3552bc445654ac7515d8c98a958acca32541a2e0af70b07ac494d0ceeee5564ab3254954e5ea72203a74542d05ac95c4b2b32562e8a1f76c64ac2935f12ab0950fcb8787c49b60cb7687283115a429f8958b6682b5c18fe6ca9318f831142d8a17455bd282edb612b1ff10ed1a4c54139a1dcd066b87efc12fe568f29fb87515624a153f057aacc55ddcaa715638a85bf4dd4e1682d38ac26854649c715b58d9be5c12aa08750b058782c2b260b930f798292cbfce5da8d98ac78f58e4a2518c98ae3854a7eebd15062285d1571ca1f36de8ad2a9d12caa214ce8ae4454695a08ed1113879843c560d2b0b95824ac16561f2b0b8d827ec163615873f348b5a42c3a0b5d04ac9ecbc133216896f0aa4f93222b0c7b053d824ac165609db5292834ac444dde15852482694695a1d610f309b2bb1c2b0c010ba887d443baef2150b0b85b142ec221c104f8823ac2dd6092b065585dec1936251965207c85614e21d4568b274856954e89655052a8856c5bef3e4e10aff05529ca0c3efe0ac7ffd582a94150f6bb6b9412adac158bff87ffc188e1f2704d3ae394184d94158bff87ffd402adae50bbf823fc161e0d1f0eaf85efc3bcee015680a857d51b8a0b3ee80af45943c2ad120f00ac78f52149a015f66085ffd6fca1e151f0087a4c3d0e16ff0ff3824ada44a74a911606df962ffee7e5066fafb93cfcb0b9f0ff785f7d77ca74a905736ef9617ee0ae70654ac49513cacbe5a553a2595e7cb165129669101d9dc993e584769101cbd4e16837d7285944444e1e610f15834ac1556092b059585aac11b609db04fd829ec2ff60afb3f348b5a42c3a09033d978344c2d1225bd048a627962e8a1d6ef8f2c312c2c9615930fc987b2c3f965bc115846079614925e21047d6fb963fce0ca93a54b8493ddcbcc4140f08889b9dcb22270eb0879843c560d2b40f0824ac165609fb053da2683f5cb15872c0399fe3b5cb17ff457285bfc3fce0ca97a7262b9771ca08670b3387d9c19ce15e705f38305d79ca4e356e726f3970a321e66ee72c33e5e9cab73128ef8268519cb26b305b37d397a1ca8dc5217a753970a3264f4ca72c5ffc3ffe1eff0fbfae3942fcdf8e58fffba99371cb0ca90efab439331cb092b06559d1e351cb1d5979128556311cb1fff0bbf877d417cdd0e58fb68768c2ffe1fff68b285fb42f7a087d05538775c111e1f1f0faf831fc2dfe09ff0bbf82f9c15f21e9358b287535624a173f75b285d1419ddeb65a553a2595b4a28f117224878f4bd4e44070b418594411da22270f30878ac1a56172b40f0824ac16561f2b2deb85c6c13f60a7b0ac387ac4fcd22d6905ae87cbc12b209913d97820643d924caec4b2c29acbefe291cd8b2e14642e9dd1658bff87ffda4ca16151f0087a1c2b0e092b0f95829ac2e56e6650eaf87a4c19bdf6658bff87ffc17fe1e93057f799963ffeaa650f4987c9c3dae0b0f0ef39ea9dd4cb851905a76a9962ffe09a70feb82a3d0b0a1fe6e932c5ffc3ffeec6505ff8337c3dfe08ff0ff3be61411f2e124f632c7ffddf4a85190ea78313c3e2e1f4f0b278dbe4169e0acf04bb8333c2c9ae865685299efbd0cb51df17d38264c2f260a530ac987e4c2ca656cf0f6587f2c1296768f2ff38228d67520ca2f7d2c33e43a9abda50ba2855bd6f4b1f6d0ed187ffc3cdeb0a504c18560c3b06178305d3828dc131e1d7f0aff833fc102eb125065f82bd5fb4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd4d0f7b82fbd004a0c4efea6fb5359a9a165772a68339bda9b0b1772a68599b9a9b8025716287c5dca99b54d84878257d004a1d4ef2a6f3e34180208ed6a4683454112a0c9505e38315c13ee15ef0f2f87d7c3dbe164f05cfae1341342ec4d6e2685d3415e20c5f0aa2822f56db21e95222f89d2c4456bb1912f19670c3f3efb1947c88573c135e0d25692682c4458ae092b059d82dd418da76bce926c29243dd60beb049585aac3f761e7b05c3a62e3b89bee85152ca0613d89b1ec944ea87fc42e9a0c5f0aa2822f458f21e9517e9820d4b3869f8d05446e1363fe2aa857bc6b1d543d92174d062f85514117a2c790f4a9117c5fa625e32ce199c8415127c554fc6c7744182215551ee973e37d71aa78cc7c6fe3952319f78d8fffa2e35d71aa78d7c7285edb4f1b8c8d5ec6b2e35888a1e93428c8593da919eb8d84bba1464126dcb8de1c683003171b0c010538a4635191abd8d0f49b7635871b0a410b20a0094118dbd8d8bffbfa33bb1bd18d068a82f1c18ae09f70af78797c3ebe164f05cfa8634135e0a451930aba142e9a0c5f0f4a822f458f259c313a58bcac4bc68f90e8c6f5235c249918d8fff82c3dd7a9a18d8bffa32357d1afe8d8547bf7537d1b0c010476b52341a2a0895064a82f1c18ae09f70af78797c3ebe1edf0b2782e7dd91a0d251930aba143c620b110ba68794471720c5f0535831b42a8a08bd0495adb6488be0b3b111582dd43f3dec8d8ae7825e42a8abda0c646c23b4153a169d601275237f5aa0bf740128793b491b0c01047685ffc3ffe159964fa834543d3a0bc70fe38315c2cae09f70af782fbc3cbe095f0eaf87d7c19be1edf04ef8760410820b1d067387a4d33ead9f50bb082e7d5c1a1e3d7e86855bd661a0b250b28829ac12d6092b065587a1c17b62814d986c594414d6092b0f758206c1492830d85d88c94bfa1b09af0f22af8342ade21c17c868594414d6096b0495832ac3dd61e8705ed829242e4a2814fc86c594414d6166b049582cac3dd61e870afd829255d0a174d062f87a556db22dbd0fcfa3d542bc5be0d8f64a86146556174d062f6b8374bea174d0fa68317c3d2a8c0d04d7879142e8621c10f4185a0c6102157d0b7e855643ab208190bd488b0412561e874e068573c2a7209390f288578c12d60d1335f467036184a4d8f16b1bc7949c518c0dfc06887042d0630810aac8cb041a361e8716b482663f01b8bf50f4185a0c610215590eac8346411d2c94167fabfc9445820bb104d2824ac6d961d5b05fd98464efee0b851b1e902c39feb0b250f18b6fd4122a15db0eed82cac3e56155b0575824142d0a09f0edfac7a14190a09f104829d3ac19d58bf58a9a8201c180e0a070b0382cac3e560cab0b55831ac11360bdb0ab5855643ab21e51047482a442d120b2519bc87a141229a5f5e3aaaba15fe4a0a491a9087a0bb3ebfe350b5b667d6188a16c5610a85adb93eb0c010bff87ffd25ea0a410f708311c2c8e0b4704e385f1c164e1f2705538269c2f4ec9010f49829ac3cd6156b049587cac2d56177b044d8581c4a321e830613bcbd4188a16c576328251be5ebe841505a85d84128d92f58bff854d53a6a9b3547da87e9c10ce0a670b3385d9c3ece08e704f38579c17ce1fe7040b8305c108e0ae777daa7ed558ea73dd61ba878f4157a2519344185dec3ef608fb5b62824ac16561f2b0535823ac13b609fb0ffd87dac1476173b053d857ac2a7615875b1882924126a26e355baa1a543ada2bd10564a45e41229ab75c9ba85ec42daa2121040185ab43ae993758600831c4154236ace1bafe5d55aea1ffb0603824ac3e56177b2d0c6b5d63d0616836aba824ac13b6a524eabac5dedf582e8410f8d82cac2bf67e68fcbac23b42c3afc75049585dec17f61e8758baadb154ce9b17586008201c180e1607059587cac2d560b6b05758226c2ad615590eac827a43dd20941065082fc413e23c9318b6699d62a6a1e830b419387c5ab6e84116b48240c2e9a1f1b044d8244c1a260b2b0f95875b410f61ddb5d1282cb3f8eb08ed0b8d87fec3ab20b5d0f416b1d611da1e2b069585cac1556092b059587cac2d5609db0f3d827ec3ff617fb0ac382bec4a329f0140f087a0c2d062d693f3485874120609130689875b4122a0ac91d2967ed7416a0c66f7dac31142d8aec65063363ed611da17ff779a85a7413061f8304218290c15c616e30ed3830dc2c6e1e8f0f4f85b7c2afe09ff0f0e8347419c60bff5f9ab02d43c7ea0b50b3b85b142ec2174d0edf87a55e16a1e3d1960854d43c56176b0f7582a6c3ab60adb0f1d82cec2ef60bfb049aa06d43c8a1eef0537ac2d41a6216e906828f1c42ab581b58600adb6488be2dbd055f88704f54e3f111aad859ac3cd60b2b0f95826ac3fd6091b0acd820ec10f615fb05758226df16ab0b504a0a4ad414921ead1e1e64ad618021689525a85cb45f9a0a550bba8340c140608d90fd2a1024122a32710592827c43fd20ca10f2c692d63ada317d0fa4827c3f16b08010600826042a821e810eaa8ea342e5a7184f85ac54d55f89b0b58600878ac3ab628f504a0682d614e2ca94e05ac54d43d8a15bd78926fcd7406a1677654a878fbde6be1257d6a82f7c104e1df70bf78795c2c7e1d9f04ab85f7c3fde0bf729fbbf8d43d6d9b358fff833fc15fe17270b6b87b5c1a1e0b0f048f8347c2abe0bbf0bdf8779ca7eefe350bdb674d63ffe3e017b3287a1c2b0e092b0f95829ac2e56f9350f6b82c3cf54e1de6fc9ac5ffc3d261dff0f5385f5c3fae0c8f05478327c153e08df0b3f879fc3fce53f7063bbf8d63a8a9414df1ac30042ffe1f8d7deabbf554c6a1e410ba382a3c2b1e16670f49a7f534c6b17ff791a82ffc134e1fd7054f8337c3cfe1fe729fb8793418edf2358f49ab0d43f8e165705f78257c13be0ce705cfa70d42c9a16b6ce1ac5b142ec2aed4d61af20d43f120849062385e9d92020a6b04b5855ac12560cab0b5585dec3d0e1d7b0b03894645ab5c835ca18a7f5415c616e30b1ba80d43c9a1676d01ac5b142ec2) (ReplayFast.packedGroup 6 0xb66cb4ec3005213aa49d764e824ac2ed60c7b0bbd89465a53a17f10b759016419560c9b153274a762e92976d044d8326c3e560cab0eed855ec2dd6cecd048a7b27611d6171b0bf89dbc52eda1d670f1e87915c93bb6d916de692763c56172b049587cac11d609db0f3d8561c2fe21f490ba49c5c42ad9b09ddb8eb8275213b09a14a8e78277ee3a0a490f75857ac12561f2b047585c6c2e5608fb0bf8894652ed9f71dbf9c82d9b6e3b831d05f8823ac19d60aeb0b759c66412560b2b0f95832ac3c561eeb040d85dec17f615fb06038326c4a321559605687563063b73dd0f1585cac12561f2b0fdd879ec2bd6158705248f2845382156cca8ec30042e42c61d067a90bd415ce094d0f4ab57b46df21e6739ee878ac2e56092b0f958276c3f761e7b0af58561d3c3a0a490414adb333c3bf61d0f2282d9c3ace8e1d85928a053ec3b961d2ff3adb641469961d86258564c3de6eeb0e30efa3346df20cf90aa2a48743c56172b049587cac3cf615870626b34044f05921d86008250415ce154104a687a54117a59c2ee0ec5ffd239a1dff0f5385f5c191e0c9f046f859fc3cfe16ff40b6856fd92da0a715ef68dbe42ef215450617a8fb5003a09a1051f825343d2a08bd4dc4bec641469801dfdf6a1fb42a6ac7ed052487bac1256086b0535823ac2fe2e7ed054883143cfdb0c010ee0831438fdb17ff1f6261fb73f9a0bf0fdf6e2fb415d61f2b0f35855ec2eda0cc9062862fb62fe23e2d05a4875ec1956096b062868fb619ea42f53a54825352bd9bded8bffaeb3419ea42f53a54825343d2ae5ed0467b57b62a8a95ed845eb5b33cbdb15990bb0be3b42d12d9ed61cc878abb3db0c016a76823ac19d60aeb0b75824ac16561f2b065582b6c2ef609ab0f358776c2af60c9b6976bdbb42ab21d596d76ad3b3eddb0c010476878f48af2095d0f2cb6bb4128236a50b188ed93b5db1719058c8214411920cc9048a855b416261fa4e976c300411daaced0f1e915e412ba1e590650825042c6209111db26b3b6180215590eac8328569db484904a0753b6180217ff0bf882fc42c6260b104a07e3b6180208ed0bffa55b5f6da0a490f75824ac11d6171b0bf882fc52eda1e3d22bc825743cb20ca104a0855041a62086f0f22adb642faa0a3504aa9bce32edb0c010aac8756419421fc104a07edb62ffe1ec93242878f4bfce0c4b0b258564c3f260a8b05198ac846e96086f5ab6833ac15d616eb059587cac19560c6b0f358326ccc121d58dab6c2fc410524ab8cab6c78ac2e56092b0f95823ac3cf615eb05f8829241052560d0ab6725b62ffe0c777cc2875142a9a08f94a0a785b62ffe1fd748e68219b02db17ff7d56a47343bfe1ea70beb8323c193e08df0b3f85bfdb4da0c777cc28751411f2c2155d6687534e951da6ddad68566411f2176129fb833d485ea09f53a54a1eb5d8da1e2b0b95824ac3e5608eb0af59e1e41491ec6d8600823b550dafecd0bf882fc4149a1eeb0598824ac1282171b0650855643cb21e3d04ae915e350db08eb067582bac2dd6092b059587cac19561eeb0f43831ac19b61e6b0eed8326c14921ec90af185e94122ae7ad0f1e82934ea09e7ad8aac87564cc125814c3d6c23b42d121e2d049885fc411d60ceb0575824ac16561f2b055d831ec2b7609070eed855ec2ada086d0589824542fea0b257a42822342eba15c2dad6c5ffc119e15454cd6823ac15d6092b0f95855ed6d5abf80ccd6c54d5bd5a39217f6685fc43dd609310598824ac10d60a6b5b56ba33418a21779054877ab63c56172b049587cac3cf615877356adab619ea42f55ac29d2a3cd5b17ff6680822fdeb0a0a3efd56c5ffc3f4e0a670bb38239c13ce0be70ff38205c108e94ad0538be2b5045ac2ad867c89465759a08fb057d85c0c3e061f2b0b55992642bd60aab39eebfb33295b0c675e728751419f2e431610a7e2b614e2822d067caeb343deaaf2d047585bac12560cab0f1585dec193673dd350c702b611da0a491ae09fae4133a7e69051e8320b5e5b0c017d969cf742fe20bf17f6682cc43dd609410495832855481fb2d8f15834ac2e5608ab0555824ac16561f2b065585aac10d6171b04cd8256c11b609db0fed826ec3cf61ffb053d87e1c2bd6169b0ac38796c3d760afb449685a243c5a09310ab685fc410da09130bfa8320d4c62f484c496c54d414929a2d05b087c44653a09157b168578c9cc21f250f6185cc43dd21df1068282ec413f1f62d84768578c135afa2d0b898320c11fa093950807e8b611da0bfd223cbbb33345b08ed0bf882fc43ab217310fe4824543e4a15e305748267417fa6210c116c799c2a8af7cd7466b9f3417ca0b790fbca37342ace09670f16a7f35505a1e2b0b95824ac3e561e7b0af582db4135a0a48d416c2b9cfbde9b89501682684e7aa902d8526bec657631a02dff66bdfc4149afb190b739117c85059fcd847582bac12561f2b1ae0904e3ef9b0cf5217a82b9cfbdeab98f3e6fa33414f20be50fbc8259d1b9a1e2d0af187a1c2b0e0b87049587cac2d5608eb0f3d85cac17d6fecd05b68292413421ead057385b9c149a7def20c1637362eda1e7b04bd855ec12560b2b0f95878ac3dd60c6b0ff582badfd9a09a105739f7bda39a0a4905269caf3a39b09316b7c6473615f21df55d6668736c1fe48275d66607362c9ac214ff66d2c841801becd8ee082143bd9b1fff241387c9bdd9b0b030601a01a39d9b17f10fa48d4142ad9b6cd9e50855b3ad9bb6d9597c65b362e9a2782f366c5ffc3ffe1eff0fbf877d42fcdbacd847685ffc3ffee8cd0f8e82274193a17bd0f718278c194e16a70aeb82f5c3e1e171f0baf821fc3dfe1f7f0bf387a4c195228a10ffd824ac3c56b8cd0fa7a146410ee392110e06e336a7ee0877505a830fbd19b1fff75a6878553832af4d057f87b5c161e0d1f0eaf85efc3bce8f8d689096d2412520b2940f26bd362ffe0ca90454bad643f4e0a670bb38239c13ce1fe7040b8211c15ce1d4d0ea2a2b93d69bbe355246a3e35191abd8d65c687a4d6a9a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b0b8d8266c11b609db058d82e6c2bd6169b0ac387965a8060a4927188214413e2091132b47500fe7ba16892f347900e3ffef3dd5c018f804cff208eedc01fcf7573ba3813202c89acd73fa67f9191abe7f41802f3dd052482ec413e2effd0eac855643f82171904a07bff62e361f1b049582cac18f60c6b79ee8233416627ba1194e951443b5a27caddfec7ffde7ba1e2b069585cac1556092b059587cac2d56171b0ffd85fec2b0e0afb1f00894643ab215590477823b5e7ba6ff90f8c83464133a0b5d05748320c120615a522087e7f6f3820850dcfefcf743b765f990bdd7a7f62ffe1fff0eff87a9c2fae0c8f064f8237c2cfe08ff3a54bb0f577ba1f8d6f7ec5d35cdf99efd8bffbe615888a08cf0ba6b57b42b7db6fd8bff82a3d239a1666f37ec5ffc2b3236f95d66833d5cd9a42f52c7a825b43cda166d697e82a3c3bea1666e97efcf75177a88e50efa87e9c14ce17670fb38239c2bce0817042382b9c3dce1e954fbe82684e7ba1f717758878ac1a56172b0f79824ac16561f2b0ac98276c183615eb0ac38312cbfce3ceb0f2282d9c3ace8e1d05248269414519f7df9eead1f53afa1e2b0555824ac2d56171b057d894643ab215590bd4badf43c8a0b6737fc8759bd6fb08ed79ee8a24cbfce0c4b0f258564c18a60b730eb982d9c2df26ff90f8cb28f43acd9d7d8400bcf7574fa28930f1e82cf4bfce0c4b0b258792c2b261f930629834cc16e61ef3054587b2c18561fcb0eb9bbac4ed1e0b670b7c90165ecfa1d670ba185c8dd882082d0b129243c3c1a17f905a082da3ecfb0c0179ee878c4164aabbd04f885ec538fa16e904a06e9f61802f3dd0f2282d9c3ace40590f1882c9413e217b104a085ba538fa1d590f2c894643d0a7df90bbd671f63e36089b059587cac2ab61ddb432c6d1f7e7bac07d05b3901644d660a490f649b0e417625fe70691827c41896164b06688564c3f260a8b051987834185a36c0e03effef43c7a2892ffdefcf753f7a8ce5052467ef7e7ba1ec9361c97f9c1896164b0ac987e4c15160a331b608dd2c3aceabbd0b8d824ac1036830d05b36aef7e7ba6ff905b362ef63fe217ff79ee877fc3d4e17d706478327c153e08df0f3f85bfc3fce0a3f0adf85d843d2afd3d479e9fcc43c7a0b3d2ff38312c2c96094b0ac987e4c2ca61ef30545828cc14a6eeb1675e878ac2e56092b0f9585c6c2bd60a490f6482a246e96086f37fc82bbb9d7baabd049587bad997a0a49067582bac2dd60b2b0f95832ac18d61e6b064dbf2f43ab1aabd8bffbcf7410d60a6b0b8d87565f97a0a490af587cac11f64d04fe5ec7fc42ffe1ec9330482a246e96086ee65ec7fc42ffef3dd0f75829243d920a891ba5830b410dea8e50bff87c6c11360b2b0f95831ac3cd6d0bd1f62827c3a17b08010600bcf7419a20d310f0682504f74209430610833643d021d41632863cf62ffef3dd0f2282bbc10dec33d191a9bfe42e361f1b064d824ac16560cab0f75831ac2dd60a4905d88269413e257a106989ee83867bf3dd0f1e9b7e3fa7b08ed0bffbcf75227a1e450577821bc3c620b257c9e9bfe43c7a45790b2e825759fea1e58fc9efcf742e361f1b064d824ac16560cab0f1587fac2dd679c10b64644f611da17ff79ee9fcc43c7a5fe706258792c2b260c5305b9875cc15de16f9491e878ac1556092b0b5585c6c15f61d590aac9bfe42f521f190437b28f6133a17430bfc82ba4184a5d42c91efcf75047a08eb4c7285bab047b17ff79ee82bbcf382323504287b0f62ffef3dd5cee830542c2a3e010f49aeb343d0e158705c3877fc3d4e17d7064782a3c193e0a9f046f859fc3cfe16ff0f7f87f9c12561f2b0b559d2a43d5608eb0b8d85cac11f60beb5dee8e484149a17f105f8ae174119e976d0f1e9a20da5da0a48ddeec5ffc18ee835d6a727af76142a0ca95d6685f9da7b9f3dd8fffa79743abdd3dd8bffbb775c4ba0ca90454963d43f4e0a670bb38239d98b9eddd8fff833fc15fe17270b6b8343c123e155f05df8779d1f1aecc10f94a8d7373bb17ff0fffaf5742efe1f7f047f833fc15fe17270f9385b5c3dae0d0f05878247c1a3e155f0eaf82efc2f7e1de7347fa3e35d982bacd0afa82cfdfabaa35d0bb0a2b743c8a08ef0bd79fce480b226b33b788292315bb9b5d6a6e878ac2e560aab049587cac2d56086b0535823ac2e3609db0af582bec17e20a49128c87f248f71d4dd8600b837411d60ceb057585bace332092b059587cac1956177b0635879ac193625190eac9b984f741e0dd860085fc417e20a4d63aea5db42e361f1b044d824ac16561f2b0f75831ac3cd60a493e10afb34f741c75d8fff878f5855a1ebf0f4ab927336bb1fff41cc824ac3c5608ef0600901642fe20bf10b188fdeb46bb1fff0bdba0d763a8a81ccfeaec7ffd4281bd5d8bffa8735c2dae25d4f2eb3974188a1fe55d66b9b34b1ea855d48e6879fd32b9855decae8319c9c6ad4e4ecaec29c51f39995d8bffa47343bfe1ea70beb8323c151e0c9f054f8237c2dfede5d063b85b1560ba08ceef2ee9095f3099e5d8bff8337d239a0ce6e72ec5ffd94ba1fa705338599c2ece1f6704738279c2bce0be70bf387f9c102e08475ecea52b394bb17ff48e682a3c153e1eff5a2ea0973c4bb17ff05ffa4734182d825d8bffbe1743f4e0a670bb38239c13cecc5d8ff38205c108e94acda2ec5ffc14e28f9d48e682ffc151e0cdf7c2ec288db839b85d860085ffd60ba0a450577821bc2f620d3104a06c1762ffe0a235fce856fd47dae8cd0b0a87f95b839bf9d8bff82bbc3e8a816d0b0aadab575998f9d8bff87e9c14ce16670bb387d9c11ce0ce704f38579c17ce17e70ff38205c182e08470f49af674188a1fe50b62aeb34c9ea0cf5217aad61596b1bd9d8511a05b43dce859d74668dbe43ef2154504b38313415ce08bd4dc4b167688be902cc2cec33d485ea1ef50573825343d2ad5ed1b7c8799d613a16894b4eada74e7ba1e2b0695824ac165608eb04ed879ec14f61df10fa485d245a0a156cdb4ec2fc480b2) (ReplayFast.packedGroup 3 0xe4838bff963d5710691cd6f2e831db710785030fd38299c2ece08e7040b8211d842a0c66d841c5ffc3ffe85034a81b6c0c3f4e0a670bb38239c13ce1de70ff38205c108eebdd761e87bd43f1a87034a56a140d2a06defcc381e940da9ca96cd622276c0e2ffe85035281a540d9a068f8d75ee90bd4b1ea74a948e6bb0f43bfe1ea70beb8323c193e08df0b7f87e353df9cd03c281a940d2a06159969eeae40b2a071fff70b687b5b4a071fff5b7e82c3b0a071fff712e82bfb72071fff0511ba7f511ca91cd0afa833fc2e4e16d706878247c1a3e155f05df85efc3fbe0b3f51ae85d84149a0c0179eeaeff5c8061e3d044196d243e0609bd055e85c0cc932177b0fbd823ecc952092b059587cac10d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f8d48e685de43bfe1ea70beb8323c193e08df0b3f85bfc185e0a3f40c1c5514117a6c1362ce77a0e2ffea5035d66833d5cd9adecd584183114102a0c155cee87e35f9068f8d6a72b111485ea58f50ba685ed44f0674a948e6877fc3d4e17d706478327c11be16ff4f7e7f20e3ffe85030b62b920c19fe17270b6b8343c123e155f05dfb08542f6d) (ReplayFast.packedGroup 1 0xbffb7a0c14f20a150b0a8dbe573ba1f8d6ac187e9c14ce176704738279c17ce1fe7040b8211c3ef2096740c182b9bab0717ff6f41829e4142a16151b7c9a3fd73ba))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 29, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩, ⟨(m.bitC 2 0 2 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 2 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 45 0 3 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 50 0 2 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩⟩, ⟨(m.bitC 2 1 2 (by decide)), ⟨(m.bitC 2 1 3 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩, ⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 1 4 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 26 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 3 (by decide)), (m.bitC 38 1 4 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩, ⟨(m.pairC 4 1 44 0 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 26 0 (by decide)), ⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126)) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) (b125 : f 125 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 54, 65, 77, 87, 121, 142, 155, 193, 200, 214, 251, 252] := by
    by_contra hno
    have : (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214 ||| 2 ^ 251 ||| 2 ^ 252).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h252 : (2 ^ 252 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h54, h65, h77, h87, h121, h142, h155, h193, h200, h214, h251, h252]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b126 : assign p 126 = false := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b43 b60 b71 b77 b96 b100 b107 b125 b126
