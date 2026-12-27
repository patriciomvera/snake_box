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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 118482109776547054372307076)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269071143044) (leaf 25840603750407)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128105521160329) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 131404458746027) (leaf 131404458746023))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 136617030286625992909299906)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992417901101244610)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 44535120453701) (leaf 57729259986953)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140421)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365))))) (.fork (.fork (.fork (leaf 59928820162573) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131406606491847) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 1712209))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896928613806145684))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 65427317907539)) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538582686))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 123709890961617) (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136905372803241) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 132507192074449)))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238745) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 2072701) (leaf 70926889607261))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4309253) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227377))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))))) (.fork (.fork (.fork (.fork (leaf 4505991) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4555199))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4538847) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4588009)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4522487) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 98967723868206) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff8bdbe84f102a00150424aedc1642c717bdc0e640734039c839d80e7c074003a123a180e2009ee039b37b8839e43ff8bdbe84f102a00150424aebfc36e0b21638b0aa04f607fd8396c0ec00f1603e481f601fcc0ff607a321f89144e05e5190fdb2487ff179d4b0828aef2c2316138bd508a1f053f029fcb82c858e2f6095e25a54a506c56022afe80b2c056e0b5e28fc5b0aa0ffb072d81d801e2c07c903ec03fdaef343ffcbce605192f5a81fe40e52075c078701f101f5407ee2983877187ff0afe8bd60d8552dc28ee7af3981cc80e680739073b03a180e2053071ccf0ffe07ff979ccbd1c0732039a01ce41cec073e073fa1d091d0c07102e19970dd0af4058e2f48b632dbce65e7702cb02cbaeeed79d4a54a5847a0d90ffe2f3a979f0af12dc3316022afe847e2d8552e1ba3fec1cb60760078b01f240fb00ff602c75de6af39979d4bcee04ce2e16de7187ff9659875d43ffcbbc03c3e1ffe5b6b0ff50fff061f177d5a5305855057b81fe40e52075c078701f100f8a0faa03f703f781f7edbaa421c016440802dc2f2f08978d1177e060511ae218100bd20bce06038973c0df286fa46fb237dd47de06a606a781aa41aac0d66035a01b241b3c06de06ef81b200da40d7f06cd837781354de3704932867408a088fb4223243dae17824d8091890ce20065c2f2e0b261a54d4c19272efc05064bbf204016e178249908dc08fb6f10826b909ac842104c704158364a1b290d4c0d4f06f38359c0e1c5c2f0597a1190160e058410a62552c433605ac34410fff2e1781a951a9c8d5743530353c0d5806c90703838180df8100308df826b909ac87b845b7370bc131e04c402e421748494c303a41d41142b85e06f153520de687ff03ffc1ff60e5b03b003c580f9207d807f301fe147e2dc376e1b216380b2d77761ffc5025283621e690b2c59fb1fb70ffe078bb615473543ff8099c12572c20a2bbcb08c2c0455fd02d980b6405b102b7177391e2e857c1cd55c2f2e8234a600af80732039a01ce40e740e76073f03a180e20073c473da2a58bb30885b1762a11e811ee46b44352a35390d508cfb43530353c0d52065006b301b041b3c06d6036f0361c1afe0d9b06938e8c4369e8512039c239bdbb400926429604a1829202a199e908a5704b781368141c8640139d5c2f2e99375e10d4a8d57435301ab00d9206fc08df826b909ac84ae2ec3a14480e70a95d1cdf0b6e6e178620974628d274695a194019540678067781ce109f4295d04c797114737c1001b85e5d4a0c4122efc178c3a314693a34a91a5686500653832a80cd00678067d81a301a740d460350833bc8d68bc86039c213e84d4c5d530737a1848188ec122459f0148478ae0582427f220bc4b5c1005b85e046202921741911f688de2e9c212e820ac1005b85e0512039c239bd4d4c04620292023ed11bc0415425d174e0135c89aa48dfa285852a21be60d948d9646a781aa41b5c0dbf99ad5c2f2e8ea1ce14d4c19270493224d84eaa846e1d18a188811f68d274695211640ca00ca70346019940b048b3f20df5d1b45df9882ae1797460a550249ab85e093613aaae8c51a4e8d2a43280329c0d1806650837a67801cdedd0646cb21aa41b7e18b00e715c2f14ae87388240a3ff8b85e0ffb072d81d801e2c07c903e501f601fce0ff603a121f891fb68438054b171ecb92821e445df82f1874628d27469521a590ca00ca7032b033ec0d180665065591ad1b9aa86a5435421a980d5206c906bf82499126c09174cf001ec552ba1eeab98c86a6035f172d5124c8d77435e235e91a9e06a906ab0359c1ad60d972e5d89ae87ff170bc1acc06b40364826b9b976092646bfa1aa41beca5b209028ffe049b08b08122e99e00f63048147ff170bc0d7c0926449b0245d33c00b3f03d8b4a691ffc06ca46cb2353c0d520d6706b59728425c023ee080084016e1781164118e0582420aa8531183c084604db02059105d148a1ffc5c2f028901ee90f62dc7d0a0c8a5750d9286ca46cba1a981a9e0d56035f0359c1af409264237014b011f6a14f0463a14cae1782efd4a7c2db91ffc5c2f2e30214480f7487b1423101490b8d6295d45df8a3e9173c05d02afc89aaae1781b250d948d9743530353c1aac06a50361035e841d4126a16dc8ffe2e1788791177e3a314693a34ad0ca00caa033c033bc0f7484fa2e2021a951aae86a6035601b240df809ae426b2a574095c098f03d8a17210c2404fe425c828fd874570bcb8788d76694e0d7a87ff170bc0f74a0ea0a0c84508801dc1687ff03b9db7514a960a8004a82c20a1d06e16c3ffcb7083eae1ffc5c236db5812a0129e2bfa039901cd00e720e76b6c30fff03fc81fe80e52075c078701f101f5407ee073fb5e258324894eb7550ffe07ff96e981fdc0fef03fc21fe40ff40729039501d701d740f0e078781f100f8a0faa07d581fb81fbc0e7f5fe195e258324d841457b83f39b74e5baa421c16fc10a2407b847afa9e644d4c1927114a0926adda16f750d4a86a846aba1a980d5206ac06b301ad01aec06c9036f035fc0df808ff4493246fc127ca33a0802dbcb46bb235dd0d788d7a52fa81a981a9e06a906ab01be41ace0d6b06cb846fc135ca165429904014240223fd0b225bb92ccd21b250d948d9643530353c0d5206be06b3835ac124ca10a2c27a14c87ff82efcb1b007ec454b5ae687ff932990d4c06a503dc210054d4c0480447fa1184e0643ffc0ee28514b0a30fff82950ffe2c2996598b6d65b842dc0a287c0a7c58416c230afe8b730d85507f3db94adca8399d568d4a9608e56d2a1ffc585507fd8396c0ec00f16078b81f240f9407d807fb16e141dce85192dab879aa8b4502587ff01f65b0aa39de1ffc5b71039901cd01cd40739039d039d80e7c0e7e03a001d040e848e86038816cc2c65c3ff8b0aa0f1703e503fdcb6bd6da21ffc07fe6c2a8e8787ff169740e640734039c839d80e7c0742474301c42c65c3ff808e45b4a6c2a81ff81e2e07d9b4bb0ffe2da803f6db410581e42a0814fad2ec3ff80f7485162cb1a1504b1db61061ffc0732039a039a80e72073a073b039dc0e7c0e7e03a001d040e848e86074381c40193c5b30450f814f80a32584155fea2bbc5808d0309a0d5963073db6c8cb03c925744f70289c0e6c8b1f039e2179491c23e90b0e70aef1602215e80e788b27054b167ec24ae0e6b6d64a1230b60e5b095762a1a951a9c86a606a7835d80dbc0deb037a023f9125e092e09400b67847fa9a9839c41005b58e5ae52d7721a980d720de7037c846fcb5f0048046bd29a981aac0d972681092e2ccd236591b2e86a906ab036fc1bdc0d7a2c258a8686bb01b240900a2942ccd239bd177e051226ad963d85b721a951a9c8d5743530353c0d580d76036481b781bd60e07036e01bf0090091bf0497824b809ac8b67454323258142c0a5e42630276c0b908beb181d5ab96d632216ed4dd6ae8124c86be46bfa1a980d520d76036481aa01bec048048dfd99a93cc8738ad52823fd1aec86bc46bd21a980d520d56035281af81b0c06f90381036fc1bdc070506cb846fc09acd8b8135d2ec5443781a950d4c0d6f06bb023f908d08525265807388200a11e008505a7145778b0110af4073c459382a58b3f612570735abb150d4a8d4e435421a981a9e06a9036b01b781bd606f406bf96a005128249a09185a77428901ce11cde85240543332a414b48e56b4e83a3126ad85618693a194019f71ad2b03c9257427c0289cb4c886a5435421a980d520deb06bf82c7c865e5af208028415439e21058164e0a9602f2b10b87ff161541ff60e5b03b003c580f9207d807f303f9c1fec596307edb65b108e45a04429e029ec24ae84f604f5027bc144e0f466d04168f110b607e2459382a580bca48e126258561ad0a968b1158e5a2d049321af90d4c0d66035a035d80900da2f044b04518200a20f8228c3ff8970410051ffc0ac7047fa35d91aee86bc43530353c0d520d6706d7035ac1bdc0b6b432081145112c8817041f820f8141c2a5a0f755a0e435e21aa41ad60dee05b5a1264228c12012908849606f7a35580d6c114615de2c0451f8a2c9ecfd43ff8b0828aef160228fc5164e0a962cfc81e69144e05e5b09104ce021c166d5091859f3665386a58200b66ed1aec8d77435e235e90d4c0d4f0354835581b6e06f906ad835ac1b7e0dee06cb9672cb3ba04d644d73674ecde4100516dc8bbf147d217401354d9d3020aa4c9008c24d4e131c04c502282126009320a8645b3a325852f4100516dcd9c045df8a3e90ba009aa442b0105508c2044626a70401426b226b910ac232b082b040147ff0120111fe846110f304158200a2db91ffc597a2cca824990d7c86a606bb01b24090088ff6ccd22efc51f485d004d522158082a8416046381ec50a244d5b02af21585154e9e5e080284d644d722158084210561ffc093614b9a2efc74628d27469521940194e068c03328425933c007b16cbe235dd0d788d7a46a781aa41aac0d6706b58365c458426ba11fe893f4f6304014352a1aa10d4c06a9035a035d81afe0480447fa2499127c0450441f2c5187ff03b9da04a851402ca027be97d43ff80ec2d8551ccd0ffe2c73361541ff60e5b03b003c580f9207d807f303fd8b2a00ee76812a145013de53076c20a2ca91f8d642d099c09ef021c0f09515ec23f16c8b165010d4a86a8435301aa41aec0d7f146d89268200a2db9b25e58504240223fd0b2206be423201a98082a86c9042b0135913548bbf02e828fa86bb235dd0d7886a606a781aa40d7c0dda06b381bc01ad60dbf06f702499b0988ac702d80128015f60a864aa6011410c84089642320b0e824601688118c048046bb21af10d4c06a906f3837b823ce2d9e1ffc079a45139640d0d7886a906f7163b4d0942b1cb1e810902c28212010d7c88c6023201a981acc06b42c769607908a284f6112d06a5435421a980d520deb06bf963a915de2c04681823f187ff10cbc0fd2d0310fc50ffe039901cd00e720e76039f01d000e848e8603881632d08e458c66c3b213e0237ed84146fb21bf1180e0604035481ab04b9e0d7f06ab8bb16c284399da55c8514027c1181a983c11c8b0ec84f82c20a15e8b16c8d7646bd21a981aac06a5037c8365c5d8a947216dca7fb124d04016c558bb14090088ff6c28211900d7c841543530215a09fc1a951a9c86a8435521a981a9e06a906ab01b240dbc06e206ef837ac1c0e06f40703035fc1bbc588e424601688118c0b67424022d790c920afb06073184a7f4c2499b0f2886f2c44a1282c2642db9158e0a86463701684190e0642060722bec0b0a855042ea01ce116fe09ab42620601847fa24f8127e9e9e1cd68a272c38d86d82c89312e62542bbc5808873c5ef9ccb1ac0f229ec13dc05a105b5a37ad0dec8dee43530353c0d5206a5035f0359c0d8406bc2c282216c0e78bdf32c2b024990b22bca6118d3d2209f2057cb0833fbf1c9bd84182c9530790928401841f045087ff8e4dc395416845b3c1201125e127f16cf4d5b9e7305962d790ffe07ff83fdd1fde857c0e830b6e47ff03ffcb03c8b8702e2017140bd80c77031e0395c1cb4075e075f81e241f1c0fae03f803fdd1fde8741464f012a021328e07435301a94b0420799661383b99212041ca784a0ee66a8b87e187ff95ff90a844bf32c0681fe81d740f0f03e283eac1fbc0e7f6bc4b08bd46b889470252d2cd87ff012a0129e4d08439901cd00e720e76039f01d091d0c0710039e22ca80a294ae2a9ec57232bc4b5ca4aeded77a064f15fa4afe48efa03df145543c955fb8afd887542bf30e77874795f9873554554a2308749afcd078603ea1455479755e2908028b6e6b9322a1c151c0a8f02a4015240e400ea6077d83de81f4e0faf07db817000b840f2743e735e7d10b657ac2bd722cb80b2c08f703e8a289c0bca4d5b054b0fa4033be1a7926252616c62168f9f6625913a40f3c8f5a452395ecd111e1d73435301ba415d68b5f5e630926435f21a981bf40e07a833500008f15013849b151f90902859603e8a289c0bca121c054b063d4157eb10b6bc689178240b3fccaf10d42a449b016580fa28a2702f284870152c3e900c7a8616c6216a12a048baabd11176088602aa18eeabbe5783a94fd75587ff95de4aef85783294f8771ab9495dbdaef4506c464f1309c1e4f5c9a0eeccc270ecd577208030401423915d55ae52576f464f15db9104c082728aa871887ff5750abab22a1c0e400ea6077d83de81f4e0faf0793a1f39aea60f5a4288043059ffe859603e8a2a580bca121c1885a677c351e985b89d35726a32f0fff0787d4a787ff15ca4ae9e0f17a937040145b735c99150e0a8f02a401c801d4c0efb07bd03e9c1f5e0fb70793a1f39ae588a470860b3ffd08c4088f02cb0229d23f287d1435a22d7c144e05e503531356c7d2006e90d3c82bac7cfc1e7913ce0a27855f0b6e42e302e3a8ab551941dfe51550f29040145b723ff81ffe04ce2ae2a2a1c151e054805c781c800e440ea603aa03bec1ef407be07d381f501f568faf03eca3edc0fb8040e0208817000b840e77464f15720ab9a843803e7358cd177e05ea2b4623da9ad948a6b0537014c014cc56c842460249c0a4804622b6581e79114c8d6a46b5a1ad91adc8d4f0354835580d580dae035e01b801c1c08fb45432142499520a064282247e5095c0c1b0320031e808840c0f42fc15b390ca00671069d01389188c8be782450c57469f8f15aae64223e72a44870ad8008a6435a21ad90d4c0d56035f01b803160249a09184fff4292011880b2c07d1454b058f41f3e88a642db21ad11ad48d6b435b21a981a9e06a906ab01ba41b5c06bc06cb01b8015d688fb45432169016be0469050b0142423f289aa42822223c18f404ae060d81e79ad248b6f05f388909478498721a7505b66091049a50c488554164e0d3a87ad21448ac7a0f6a6b3ba22990d688d6a435b21a981a9e0d56035f036681b3e06e0049321498150c8a57026d53f683cf228fc114c86b446b5235ad0d6c86a606a781aa41aac06be0374836381c1e070e035e036580dc0092644bf026a90988565e427907a5a7ffa16580fa28619054b018489ab61ac64cef94b5054ea163d07cfa2d1815d685a4063d0293ca7c80a864322a28580be408fb422c81609ac7c04e251e122b3c0c3805542471563908010936280aa6b180b2c1f4612ce04b4040b304881554046c24d355d242cb01f45152c561b07ad214480c2410720304a1821202a05f202fc01359135c897f02571587c17dc1e7a147e3c970bf194b511e15584020e4060943042405409ac906b080c0363c133689db2afb55e80304a1821202a04d644d7213100c8055f928e3241a908dc052c0353068440d7c0d86036c01c084ad41603050d256ed0f2c149008c455ed0543236f91b7e8d4f0354836b80d780504428508fb850b0142011f685045af80d77856381c110e0a870647072353c0d520d5603560359c1b2c06e006b701359135c88a744b782259091805240921a2858543550a89ffe51c6049324248304d53dc76d4315d198e0d3f28e45003850f81464a60e3b6a08028ffe07ff95681104c043c0388a38980e2c071e039081ca00e54872c039721cc480828c9e035a235ad1adc86a6035481ab00df20d960707046fc0c128e476ad1a287c0a3252630e2941196a8b810e038a43ff8158e10032a83b54600e640e66039a039a80e72073a073b01cf81cfc074003a123a181d0e0710039e3546caa38d52a176295559177e05ea08dfac2100df286fa46fb344ac0d4c0d4f035481ad01aec06c1036481b780d7406dc037501bd01afe0dcf230b22499158c1853423c955a823ce44020802d55f446f010550802908d052782a1909348a16041f89aa8200a11c510ae2d0442bb252950b520bff024c2326a09c9553d1c0e8705435301aa40df294760c1286086a99a1a980d6806c9036f037ac09acc119437d237d91a9e06a9036e035fc2118d19f463702ffc190e0c860543216d109400926452f22858c29c379c0df23e20208ca46f01b2c86a92895836fe09f41a951a9c8d5743530353c0d5806de06f58381c0de806fc08df8b48c827c1826aa2e399e143e051929318e678637d51682395373a8cbb51940fbc0e46077f03df81d540fc607cd83aac1f7c0f7f077f8f094a9ee3b6e1ffe07f903fd01ca40eb80eba078703c3c0f8807c507d501fb81fbc0e7f5e1281dc50a294bea08028ffe02c7152ada96ed4ea420a038b81e2e8f1b07352327aa5c43ff8a9be07fe039701d840f9407d907f381d09784a0b261dcf0c9e2a69a1c880ea807be03ea039dd0f9cd4d502c90eda828c810e2a38553150e2287312020a1ad10d6c8d6e4353035580d5806f906f783838237e42328c0ed4b8431d031d80ec854be05930eea828c810e0a02a1b9d083c133f049355196a35c3ffc0ff4072a075d03c3c0f8a0fab07ef039fd784a077142c9419287ff951eca94c529f26670f2faa4da3278a93c872203aa01ef80fa854981cef51550735a1c62a3ec3ff80ffc07d9a053040145b7351f5150e0a8e02a481c801d4c0efb07bd03e9c1f5e0fb703ee017000b840f27661383b69a00007ce6809a37ad0d4c06be049333fcea15545541e6f51be08028ffe07ff810501c5c0f0f478ba3c6c1cd48c9e2a328effaa1553f4a8aa81d24a7660b261d9d0f7f07df03aac1dfe3c2505930edbaa2e228dc0ea0077c07c315178a2aa1e46a3343c62a5b35452475381df81ef60fa62a29b4668a5b28a2b0f6951551e4d04006a202102408a80746074f81d68a882bc2503a222ca80a28519a1d212216c292a8a2b1d3751550e91040145b734f85095204ac04ad0256c1c560e8f077d01e140f0c078a078d010400b820b8602c894f9c0eecd3f5442dd428849b012328b3430f8144e05e52a118ba143c0d50247d20121c26253312c1dded418435f21a981bf40bd734e90ac70d3a22f5d1bf48dfb43530353c1b8e06e603748367c0ab40ac625be94fd849342b1c1c0e870443530353c0d7c0dc7037301ba41b3e0ac602ad0fa4024384b7d26252249998960eef45f74805883953f3a7ff90c1861f0289c0bca53e805eb818257d20121c26253312c17dc3bbe20281bfaa7c48519021c23f88338a617c33954dcc3b3410010902d3bf4407821ec10fc048a0389038ec1c9e0e56072f14f01099c3c88459501450a79c8a2b0e393f701cc3949c80e48857804532216c59a6060842fc06d3d0aa43a3148408571a8aa8e2fa9b9145540f300eeb03cb03cb80f24074929d821638a7660592a0d91bef28b3a144878fd4dd108e4537729cfa287c14ee0a7a028b0ba09a2ce848c047d043583102907205a3139102da54e19a7189090421a01a951a9c86a846aba1a981a9e06a903560381c1c3606e40375035fc1b9e06fc20b72727267fa41b020d606be26699bc8a9c189c9c9cbb33fe212086a546a721aa10d4c0d4f0354837ac1c0e06f406bf9337085fcae40586e10909c53506c428a5263826714d9d1d1c078428cd0e6e0a6d039871f1a94cadcc8c28ac3bcc1644a6bc535543a883e1c37880ed7694aa287e985c16641d6e07f111f9af8d5187c0a1f028c948f83b84120518aed333459b016701d6c0fdf03fa0f215784a051428cd01f950af05335296414d04a68085f81cc80608842dd1af9b2d0eac1154e0adf4342a1a190ca00652067d81a507462900a177e51bc237f531e1e1294cb5143e0a2b294f076a9cc3949ca98454c94292a9cb64352a1a980dbd04fa1bce86f443530353c0dbc519f46a71cb68200a22b8115e0ebe298681d150a3204380839023ed1aec8d7a4353035580df20d9708dfc130823901452937ce61ca4e451cb1f6cd2d8a982b4a903f0c3ffca60052fa475d34af4755c3ff81ffe0711439521cb9a53c391e1ffc0fff297434af41fdc07f8478781f141f560fde073fb4ba4a5d68af728a78fcea937a150a117c2efe8e6d064920060ffe297181f66965c1f381efe0fbe296f28fc439e43bfc0e7884a828cd14b54a4e408a656698e0ee963428ac7b5c349d1a5486500653834e80d4220f92337092650880df683a1212a047e3465e8240c3b7396d1cb64437021a80d4a8d4e61db81a981a9e06f485330ffe295c03fd80e8484a8a54f529e0733039a80e740e77073f01d001d0e52ae55a352ada6138e6b827c14a9d8cdcbeea442d8649c39c54a55a29eb012984eaff61ffc0fff07fba3fbda53c1d061fff49ba0950057ca52b06a606ab28dd84d7345f026b43ffc1fdc857c0e810ffe07ff949bd0bd8072c075f01e281f5e07f107fb21ff01fdc8740427c83278a4e08b2a28cd03f3da5008a2b0f733e3529391147888da490845df8e645114c9cb64352a35390d4c0d4f036f519b835a2fef0a9a5309c3cc4400e936d309c797c3ff81ffe526303ff01f641fee07f843a13409513df465e1ffe5244261383cb80e92079907938495c1e5e8f3703bb03cd80b240c3e29072fba939d68c9f4653232ad0ca00ca7032b0f4111a7406a1034b0f2187462062565610626827c030f816545227451583da80b6c8c5747ff9473d0c140c16060b830680e600ec7078d03fac1ff407f94743346680fd48578291422178732a8bbf78fb3c1e80070fff290c212481476051e071f01d441df407be03e2a1f201f34073a5fdd2216ccb443ffca41a0e660735039dc1cfc0e7f43a083a181d0e51ce7f2d520b47dbd1cfa8fea2efca3fc5206478d51cda90223b1e8e6d48090c154736737090995da62fef0703c1cc28e6c10051ffe51e84209020980922072a472d01cc48082bf96435a235ad1adc885b035301aa40d5806f906cb0383a09843ffca3c08eb703c303f790fe407f61f1aa3f3a8e8147751d8f473e08028b6e68eaa12b012b40f1a1f752216d1fc42db9845eb99145ef8efa5fcb418287dd4bc761f752fa40e75c6f290dbc99cb7f05107d45a706368563824990d7c86a606b301ad00d9208a744d72139444b4b34c0df286fa46fb2c2100d4c0d4f035481ad01bd606f406bf92980453c73ad0862085e064fa32991956865006538195819760cbf067d834e80cca06a1034b3b6e8364904650df48d4f037a413e9cdc101b45a46e62a1ffc0ffb072d81cb80ec00761078b03c5c0f9207ca03ec03f981fce0ff603a1340a5099c3c250773b45e90b1c05142511afba939d68cab5e3c4ab484bb012e90aac3ff80fc485140595145b816d48deb46f7a1a981aac06a5035b398a82d20fba910b61ceb4a2d22ade55a43ff96d9c11c8e25c2db9a29a85c605c7018281cbe0ec603c603e5c1f6c0fea03fe03a1d90060fd668a983cdd984e4fd99af15015077522c981f8e851428963eea87ff030f8a22c0732039a039a80e720e76073b81cf80e800742474301c40a230d12b05b5a2da937c405aa049f839e90e78859128982bb1411fea97345df9bbd8733a14500e78bf815e3b2b9186f5a37b91bde86a60354835580d4a06f906cb01c18237e0609608ca216c5d8a0e67439e214501654fe061cd6cc27a04d0ac7285002da91bd686f646f7237bd0df086a606a781aa41aac06ac03528371c0dcc06e903810359c1b2c06b6038301b84a1a250df05631439d08e450256613814500eec0e2f079b01e600e900791077583c9890060f2a43ca22ca87f2c885b0e75af1e54b9c100516dcd0e0420802e180ab44b7da0d71b9da0d9040145b722a1c151e0548039003a981df60f7a07d383ebc1f6e4b7d281a0f9f8200a2db91ffc50152858a2a1c151e0548039003a981df60f7a07d383ebc0fb28fb70207017081db4cb7d028a140bc1f3e8a8668590229d456007ce44d722ca8177eae4610b72c9208028b6e5cc5212a40958095a071581d180ef8077e03c281e281e34076644d52145010b72c421ffc05aa284183fec1cb60760078b03c5c0f9207d803ec83f981fec502968120f0941fb68ee7458f81450a11008a6442d8fba83f141ad91aac06e006f786f6c5b5d4120a0bc506b0df4141b1984e05140795238bc1e6c079803a401e441dd60f2603cb02c98a0dc160345df8ae443ca4216c7dd41e529af03b3a0952077c03bf01e140f14078143bb3309c144e0766680a2216c82d83bfe08028b6e680a9412d095204ac04ad038ac0e8c077c03bf01e140f140f1a03b321450164c23f8442dcb0f9f1a82dad37c4f032150e0720075303bec1ef40fa707d783edc1f3ed034680a83b690a280b26281b0580d177e2b910f9d085b1f7507ce8793a289c0f9c857802c8cca885638843c14b60452430092e6044b43ff80f34d02527ec4d7887ff501682500168416d686f646f7a1be11a9e0d5603560359c0d6c06e10453255321c35309c3cd410e035da51f216d68b6a42f2940389e923e7e0b5409264846a1af90d5206a6214301bf81c0e0609461f0bd7862ba34fc0d48cabe09193fd69ff686bc4354837b8de2c521109008def424b035580d6c229e0f9c8a279fe505161ed54fe6437b2353c0de005e527f422d189fd20b1e0fa308c60b0d4844217a879e85b5a1688093207d1454b075cd0d4c06be219783e7d163c057802a911bb8637810051ffc4f7c4209010f010fe044002208124009220711471301c580e3c0721039401cb00e5c873002060207812364041464f119f10d688d6a46b5a1ad91adc8bbf03530353c0d520d56035601b501b8e06e9037c81ae01b3e0dae038701af00dc00def07070391d144e4f9842c7016581c9c8a9626ad858f47d204c4a662581c950e34ab1145274eac85b5a16841c9ccf8b454b02c9c9ab60c8603220216c139e05616625871a85b7232180c8806411b13817210ba04f82428b0e3a85432120111fe84684503a14244fbc400c9ee64f7043a8812380e748a2720a906ee4de543adc1cfc9b9d47e70ffe273101cc81ccc0734039c839d80e7c074003a123a180e204d06639a22efc9e8c859627a521644144e3e90109511fb49eac092667a5b08484630168816d68deb437b21a981a9e0dda036102bec7c606ed282a5185e0b2339960af132ca158e3ff96c490e7b454b02c789ccace7105139356c9dbc3084278413cbc1cf485781847a327d194c8cab43280329c0cac0d3a035081a59915c677c7d20310b4c2d8abd142544c4a420b113a40aa80e6f428c0291c9e1c08ff514a117c59dd48926422c81a980d8098ee46cf037ac1c0e0d56022110a180d9c0c0f44e7a2ffc26d435d90d7886a6035481af81bdd0cbe2d7899df1f480c42d30b62af466252105889d205510737a1460148e4edf677993bb90df286a606f5837e81c373af21c0e8e0e435301ab09dd483369dc6981a677313b84080286a5020aa237839c41bd91a9e070e9d5911835fe986f683530386e756d394439c42b1c10b60abf42b0a15440af00e7a4cef8c42d30b64e9a6274823dc11f40e6f452393aad0d4c0deb06fd0381c1c364ebc230ba35f91afe86c046a781aa41aac06ea06fb01ba09d585936158e4ead437d237d95a088d4f035482d7c0dd40dcf0563051a517dc362605fd2f6e88c1a2d7cdbbc2db9158e06e6037481be4158c05764575a2fe816be05c842e802e7852528a0e470f21aa46d7c100533be310b4c2d8105889d20e6f428c0291c9d068462274421a980d4a06be020ab0cbd0850bb1a080286b106bb010e5085023fa158e4617435f21b010d4c0d5606b3036780dbc0deb070381b3808920a8661430273d181e89da09b50b2e051b046714f12310a174621be516d686a606bb134118c47189e0e6c89e70513b2cda6e4934199c004e292724ce32a72c237d941a606a906bf9bc8a669844bd3790ce531afd0b4623f30d4f037a11e78200a2499996006be420aa1a9811bc06b433af106c051390bd04226ccd321830ac7053d0145811ec047c0453247e50d688d6b422301a980d5206e6037481bf8158c1b2f42ba146987ff03fec1cb60760078b01f240fb00fe607fb4e278597028da67fc3ff8158e0a2702f28164485e84ab4090e084a834f24c4a43f4b312c21ac0f46445321ad11ad486a606a781af80dcc06e9036102499865e8ac60447816581fb68a961885a677c30b60abf6274815440f628462294b0ffe042d810d0212086a546a721aa11aae86a606a781aa40d5806c106f58381c1c3606e4037501bd01afe0dcf037e1373c1ff60e5b03b003c580f9207d807f303fd8144e05e502c892ad024381a79262521fa59896432f47a3223dc11f44617424601498111e108d0935105b085fa289c23ce848c20a94cda8200a2db91ffc04540457022bc08b00712074701d401d4e0eb6075f01d851d8e081f048f1145589cc8bbf02c701658165c44e50755a1d611d5c8a9605139356c7d2019df0c2d8c42d351eaaf462749312c0aa20e9a474b21460148e4d95435301b581bf40e07028222e7817ae8bee6c4f0ac706c781b601b6e06e6037481be40e100ac626c20aab015d48c6e05fd0133018760a1b0e9d0b6e42d4815d917f40bff02e421330187605d005cf0286c14bcd7e21ffc07650773a1dc01dae0eda077501db00ee80ed603a201dc81dbe071403a28399d1c4e0c9e2683215f08e688bbf268aa216c9a500591269e0289c9ab3343e0b6ccc4918af121c248401db99a9609265ff812d5c0d7c86a625d2229e814ec3027168d05b48200b200d0b544d4346f5a1a9859fa88175327040142da334f50d4c3e21421529938378aa3788ce21be51bec86a60354835980d6806de06bf824999a548a1f028801da50ed4852c05432291e1c35343d805cba1a09180a2702c89343d111e4d1b668e848709210076e5ff80452831409d78229430f82438490803b72ffc096ae6f16144e4d11424601646687416446108430685ea3b3e7d20121c26253312c1d9e85267fb9094f02540e67876db340839e45210361223fe1ffc23f1267d87e28dce841e037909bf516d70c9e267c03f1e263c2cb81f8e0a27266c24241086808fa0352a35390d508d5743530353c0d5206ac036f037ac1c0e0e1b037201ba80de80e0606bf8373c0df8105b085b333690918479e124c84a05d1742f4266a10c18543214245034834c20e4106a43530c8f823d644be1ffc0fff07f701fe10ff207fa039481ca80eb80eba078701f100f8a0faa07d581fb81fbc0e7f43b8a253820060fff265222bbc15ee0fbf47e721794144e059151b106a5435421a980d5206de06bf8f45054341424de64179546c41a980d680d7644cb422f45df907ec9928885b217a1325d99324c3d428c04a0514a43ffc0b1d325a82a46f8e1f7ebe9042550fff07dfa3ffc98e4858e1096a1460990c85241f48048709894cc4b261e07a187ff9320c5d0a3f3a37c68ac70848210d8086806a546a721aa10d4c0d4f035481b900dd40d7f06e782499158d31661ffe0ac7262b9054837c69090421b010d00d4a8d4e435421a981a9e06a9037201ba81afe0dcf02c882499158c212d490e124201f9cca6942502b1187ff81230987a85911f48048709894cc4b03d0a223c423a9d740d4b09e7638d1a8f62c90cfb467fa194019540d27069f81a78790c32ad4313262ac0c20976a1fff077208c420d30447930c4114c90904352a1a980d820d9e0703cc2a86b5235b91a9e06ac03610367c1c1c049a505f83218607c3ff81ffe0472051312fc10a840540260583fb80ff087f903fd01ca40eb80f0e078781f100f8a0faa07d581fb81fbc0e7f6606108bd177e4bf41f7f0fff967d0ffe025401cc80e680e6a039c81ce81cec0e77039f039f80e80074103a123a181d0e071025fba1cf110cd2bb28e688bbf039e2219a40243ffc0e2284a80e554be6421e038980e2c071e039081ca00e58073025670e478200212051ffc0fff25a3a2038101e0408043d021ec10fc0489024501c410e240e2b071d81c801c9e0729472b0395c1cb68e5e072f813e4193c057c2366a2efc978c88661c8d4bc2472322ca8149d2efe96f8858e25df11a9872352eb10c500b2b072329e240e4cc02e054b01c9192108578067da19f90ca0065203428341c8d671aea24380e46648401c91971acb971ff80ff34158e0d9e06fd0381c6052092646bf235fd0d808d4f03548355a5b142fb8607c16a8972686a606f5aa838200aa64d102e2cfd14f3214b038e42b1c0e4c8598454b01bc50de48abf435301aa40aa206be037301ba41ad60ac61e9a216a8575d2d581c8c8b2a235332dd896ba1c9a152c0ac7090e058f40e48c8031ff812d5c865e86be46bf235fd0d8086a606a781aa41aac0d9e06fd0381c0dd40df6036701ba0158cffde2438490803923200c7fe01a125fe68deb88ce239190df28df642c901a980d520deb06bf82da9865e05a4039231ae920f524221ffe4b3807f701fe40eb80f0e03e203ea80fdd2ce615de0af707dfa3f3910cd2b6e849306a2965a859903ad01e101f0c0fa603f883fac965c88661f7d41a71f7d4b23454383a981df60f7a07d383ebc1f6e424920d387cea58ca28dc1d3e0ef707bd83e1c1f1e07cc21249069c7bfd2c350952074603be01df80f0a078a078d10924164c410720340eff87ff12bdd08a80e8e03a803a9c1d6c0ebe075f81d851d8e07640733232780af804f9239a22efc164c3e9021030fba4755d2ba40e640734039c839d80e7c07400743109248bbe48040e790aef160232b6c39e43ff895b48aef11f8aafe85808857c043303fec0ec00f1603e481f601fec05928a3b0ffe2566a32781ff60760078b01f240fb00fe607fb03ff80fc48866830f4a21077f02c989560cabf430503b181f2e0fb607f501ff2306c16d918aea0f98a830eaa03ef03e6c840c8f7e07ff01f890fc00fc62558a2efdf4843ff81ff60ff67d2104f995390ffe254ba2efc955284f907fd81d82552c3ff895363c7d255081f240fb00fe607fb4287a54e23e5c1f6c0fea03fe428783f0c73487ff01d780ec08ec68e694a23427c83aa81f360fc60200b29501efc07de03f003f1c0fc244086532a205c94448400461f1161094ac0f5b47b5a28a894fc4a5e0f4d0b6e452b8132494d286a606cd01b440db006f90384013c109dc85da05ff0180809b285c8452382e785ff488df5ab706de05432291c0a49060a0802ca22420b010558348406e124c8499765b09e617ba823bd083409a6433621940198efa8608b8454e11df0400420101f781efc07e00200328fd0984042522c2023b9197e8cc64328019581a7e0d3e1e430cab50c4c8c3782594a3c22c2128ea51cc279c6ab528928a9c4fa6820e08d72138a23b90a700cbf433021989198c86500329032a80cac0d3f0334819b81a7c119b4268a18990c1c25ba13ced8821ffc1f8a840a10021ffc08662506a13d813d404f907fd81d801e2c07c903ec03f981fec0f4643d4a1648834a2f75158e0bdee233410010b6c8ffe24fb212a812ac0ef6078381e200f120f1643c611cd1177e04d14336219b90ca00caa069f81a780b240c7a2337040042db31fe19394854402a281d480f7807d203eb03eb80fb40fb60202010180b7405bc2383a2efc0b240abf467da19f919fe8680432801948195406560663833581a7e0669033101a7819bc3c1b0477b029d136c3c860313325dd13f425ba0b6c8c5764dda1828182c0c17060d018c818cc0c6703b103fe88e688bbf02c9468782db2315d923885ec05ed02f6c0bdc0bde031a031a81d7607fc02dc02dd818b60c5f239a22efc0800848147ff8164888da490807e7a30f8806489b624aa22aa892d08cbf433021989198c86500329032a80cac0c9f032e0331c19ac0674068381a400d38066e069f020590a984976449b0120892ee8419056d216780b40857e1ff81211008a48b6b444781661124c90910de3493c09a30481444f0245d8f5e8886025882b69167e06140313214c80a7009d604c384d282002781492c2081642a60fa8530df22ca09028c9f465330a140ca00ca7069b834e80cca487b5e0d8245d424e185209028abf454b01530925e1e05249d0abd1193e86514653219400ca40ca70334019b019ae06651e0d8245d11de88b61fd3225b8130e89e6134d08d709f53218d08ec8a6f04a3104750ca00cbb03361219023041001197e8650064f81a24102c8afa04230235c64eac86342d2024d85326b100185881a98124c86f17fa104004240b2409115408ab0487812200ebc0ec6040391cd1177e0592023b232fd198c8650032b034fc1a7d241e0af0cd02232a3fb75e43015508258189a91da8bbf1f1c2349d1a54869643280329c0cac0cbf0332832ac0b2404814f02923bd120e048404a33f97884e0410a2f84120518aec83e448b0241c090c0c5e03188164890f048a342a648e084f3b21f8200322c90ca00c9f0663833580d020d2724618abd119fe86804655019580cc4069e066f09dbc919008ef420d026997e32853847fb053905378189509a4861c130f055202aa0158820c889661f4083ffc7e32bf35466d219b90ca40caa034801a780b40861090f70400465f819b019f60d3a055fb229c134c841a1b89a2c5823b429bc0a7008ee458b0625820023ffc102c8c9f4328a32991956865003290329c0cac0cb6065f833ec1a0c0d1f069d034980cca0682034b11fb80ac405a8244322a58152e142642aa105e82db23ffc157eb22402aa0111420c8c87b42e5018400b402b6a0c488626458b3e3382002100811ae0aaa242a22a58152e485d2431a194019760cbf0336034e827d48476429c829bc08c0862644fd09a687ff81a241a360692057d016a02c6415e0494a1cfb482f233ed0c38065003448346d093416d930b6989e0c4b833ed19fe865006550198827d4853905378189909a489a642e6457486f5a37bd0d4c0d56035f01ad9e9a4120518aec80442cd02cd8166e059c03f803fa80908090e0317018c00b243df244db1209c8786327543f2a1940197e3efc7ebb040042db210080a9843c303f2afd75197e86604331233195eea06500329032a80cac0f4f464f8349c1a0e066e067f834f817fe2af442a8815503a628b7e42210259815b489a642e545c58293219f82c93ee982d502da91bd68def486b21a981aac2cfd435b0100539a2435a1ffc0ffb03ff01d800f9207d807f303fd81fee47ea8fd3057841eb06be4353037acd0941639f7551e1d0b2441a502002ff188f74899e23b321940197e0668067d834188f86316042bc11f59109c3fa327d504004240a16d9102c8ca64655a329c0cac0665034101a58783605620477223bd11ac4126190711dac808c10010b6c854c020d02598157e88ef42ec1047de0dc10010b6cc7ae42010153088da0abf42ec0fa047d1a90097d4308866cfb040063d421094109c3c5e1e303ed88200216d91ffc0816464fa1945194c8654432801948194e0caa065f819b019ae068e03328345c134cbc1b04f3023b911de9e05209790560130e8afa03f4a2ebc0bb00b1742d24746a39fa16488ecc8650065f819a00cd80d0620d281001090285b642692279c14de08ef420d04fa8102c8ca64653819940d041e0520ac0245d824c056204950125012dc8a9705cb0ada864f8331c0d120d1b06938f06c7c703fc623a882be80b6c8ffe2236869e40fd2c74642d20c9b864eaaaf444b332b08200216d9152c45c34331232a819fe0abf4555015504dca205a08028b6a46f5a4359616286a6040bacfd82c91041c7c7004d14336219b90ca00caa064f8331c0cc4fe62080085b6638391b3509540956071501c581d1c0734425403bf9144e472442c70164a389d1c518e4247110ecb43e121fa016581ddc878043c12279c0af0055202f282a5809a0986e0abd4712226387658239021988518078042bc0179409a28cde432b015480d001582080085b642a2015140a8c0e3f039081d481d4e07bc03e901f581cec84a807cda289c0bca46f3236722caa372c16388dca076c61fa016581f3c87d04b1ea33ed19fe86500655034fc0d3c63be09028472043310a30157e8f9e467da19f919fe857803280194819540cc703428341c0cc43c1b19d5823bd122e849404950ad68e25876c8200212058d44880e021e01224091407104389039581cbc04a8072331ae4144e46bb42c911ad43896389e0af041de0b1c0a2723528389d10cd1ac20af0df5a15ac85a402cf05b482f291a9978e4418323550ba14392469d11c0e86a61814c0459fe20719a1f081c6513cf0ba60b6c8c57633e23058182e0c1a03190319818ce073003b103b1c18b40e86425403f198d0c858e1e3e8289c8d12077461fa01fa930b26c2e08e40866061f4003a33ea11c8144c086602c90f1f4851807ea42bc446fa2638774a2f801cc81ccc0739039f01d000e220a27230a01cd9830643b721ed919b1094804a6124d463942c702b1c0e78c648073da2a587be616bc490e0677c6216be900d3a2616c351e8e0743822abd189d206a606a7815441cde86e6037481be40e1c0a4705631193116bf191a16dc8bee0322a30be275c16588c74399e158e0e7b454b0f7cc2d78be90090e069d142540abf4703a1544b2842199fc1c6ef416d68b6a63188399d164c073c443340fa82391181c8c4c85a2039e2249982a4093f047faf7cc10b7185e1cf6873c454b46228246104d8200af7cc580a4616442d9185d125e08fe421401055082cc42e5dde249a61081484124d09b604f3c6088200a2db9158e05d1020f0550a103232ad7d208656034b4048a302a164439e42ca839e5180d7be61cf28bec073c59a9ac459094804a6049321af91afe86a603548381c1bec61a28be833530e79094f0733a219839e4146024041005095044e3226821150115c045803a803ad81d7c451545131146484924570074d3177580908b26820f05b64593116108b4845c462d591721197e86604663219400ca406560693834fc0cd20d3e1e430cab50c4c85cc7dd108ee42002fa413b4c14e03135145e2e0c23bd116f09f20800c5ab04d32134513ce0e9661ed82da90b4845b34328032fc11dc8425840b0400464f81a241a360816457d01094109c16320cd8866e4328032a8193e0cc70331425b8200210088b22459e43362fadc3374269909a2853822cb0fa407d42be8d430e2b4582db233190cac3e81469f1e038200212b812be041a074b223bd148e2f7503a723a5d14540a57138e8a0682db214e414de3c1b608ea331d0cca86500653819b01a740d2a04d3213490c4a85cc61dd040042db2327c1a4ed5468a7e4565422e02c980800c54e1f481041c84dc8816453793e985931013878de04fa22a7023bd0a683c1b608ea27ed198e8665433321844096206500653819580cd0066c1b89a34a80d44fba20b6c8c57465fa33190ca006560693834fc1a7c3c86107c8cab50c4c8636461b11f082002120580908d274695234ad0d2c86500653832a80cac0cbf033c0199419de0cab1e0d813e88a46c5240477a188413fe89fe4258814808182205a08e90906164cf17a1ffc0d06034c82fa856dc216c4535041c88da05521f1c056082c71145a02a5041e1bd42198755c10010e8ac4e642c70165889ca07584755a3ab9144e05e5054b0fa40243819df10950616c157e8561440b2154489d20e9a428c113ec85ea3a5a16dc8ac70d3a2291c1c0e870443530353c0dcc06e9037c836b8158c0504450322e9c0b908bfa0aed06120c54a22f8c3551318ded4163889a43aae1c4c071e039401cb0808286b646b7301b41aac06ac0392a37bc1c1c06096143216381c8e857802f2a8d9a262a163889968a2602c94408a264b131c3a25131c144f127e144e712e0a20712e0b6c8c57624611270144e4408624fb0f8487e844a045ed02f6c0bdc0fcf43d12712d0af009e702cb03f690bca0a9602a9058f519f6867e4340219400ca40656064f8341c19bc212a056ba1349110ece0e88090fca1dac0772076fc3b08240a243c09100eaa475d81d1187e8075642bc0289c389685960757a1794152c0552290104004240a16d908e40a26220422198851844764455022ac1d760756423b215e0197e86624328032a81a4e0cff1f1c20ee862bb11950c680c6a07e7a15e00bca055202b0233ed19fe865006550327c198e06621e0dc25b8240a315d87e4891604838121818bc063103e0215e0881289b61e3910481876e43db02f2883d4611e8cfb433f233fd0d0086500329032a80cac065c066b01a140d120d27069b032dc1a0e0690034d0198819bc276f0200216d91ffc0fff02a9110a80b400afa220aa2a5c0a980b7e45f502059088a32754261015b115bc8ffe0800840142db23ff8152c441542cf016d10b480452420e01055108c08164227022e815cc88ef45fba29bc0bac134a08a4840142db23ff80884041c08f7a105517d4884605b782e59f8cd02b479d43df81d5407de03f043b0876b30f841e7489e721fa01f011efcc3f80e2886fbc613e885b37ef059602f281f09643e58fa5a46109080690481462bb0ec10b340b3602ce01210121c062e031810f781dbe9c4b42c701f790bca43df609030edc84850bd43d0411c887b085920fbd0def46ab01c18d3a43ff8876c89b620902216c0fbcc28c03f2a15e05776be3842f20349d0ca00cb6068301a6417d4056a42b621530222c15e05776be384693a1a510d2c865003290195819f6068e0655c3b2a0a006a583d02279c0fbc85e5696d040059373ab2a18e2381d0e0887054383238390d4c0d4f0354835580d5806a5035f036680da206d4037c81c201ace06b806c70367c1b5c070e03790385c0dc00def06b710cf908e4438c483930cbd10b6058e8519437905b5a41c910b643831fe3a1005158e048c5d093d3461bf216840b2405901f77428a02d09041c1f76c0488229040145b721638114c885b21212f4d10918428a21ae01661820e40482138a27980f4c8a5b022921070082aac6b421482d7c09e08bee052702fec0c8a8c2e0b910b2b21aa22d7c09400bee052702a19189e1916080285b4463701910190c064121a5a1070107613a216dc88cf1635a29dc14b6052c0314a136813ee061e44e726f3016fe12fa20e48401442d842401db6c32c6197a16388664848c20228734601f4f4d01d9e89e7855f0b6b45b5216a8826c1db90af0431d05b5a100508a485a102a9010701dbc8415458f021185d0c85e285bd058e85ad0609430430bcd08e41c4b42c70165886109090421b01a951a9cad230d3a01a981a9e0deb037a10a6023ce42fe0902c120201a10bd084728927217b83ee91f76c2f9048ba199531ea8ca70695404882d3048448f34179461c489e7659b048c82f1429b2166a123085aa42e8209003b3d1db689e702c8817959a9c216c85b01a742143237ad0d4c06f90d7003b6d0b22d9520800ae865f1c217900d2cbe794251058e076da17957434100580da40345f10269d00d4c0452420e4182a16222ffc34e8429643b423b3d0b1c0edb44f342af83b730ab885788edb613f03b3d13ce42bb855f42a108030401614321bd91bde8d4f06ab037180de006b6059381900852a3b7a0bcacb360b1c429e442d904801d9e8edb44f3815e0659a85e202f202adc157684a282a08926440bc186876db09f80bcac4668498885b852f3d60424641828593428fa039428682d10c2c5102e1bb70229212582c450a258514428b461f4276a13f41a6a0d2bfc6a138109c9820f0122190c2dae09028c9f465321940194e0cbf0332a82f9e391060de9a410010902bc1b048ba23bd3970d8a60adc406d20390b48e07c5041c7d2109ba13ce0bee1e7d05b6612d0f06c84b68cbf4331233190ca00caa032b034fc0cdc0d3e1e4301349655a9195031322ebe0965043c200416d9198e86664328019580cd80d3a035101349655a919b5e4302ebc2356189a824040342121b081919568656034b02c988090fa42164c41a6847f04005ecf411a879f2279c820e423660240d568f02c100582a08817829340480240ad5686c40895f183706b884d343ff81ffe0fee07f781fe10ff20729039501d701d740f0e03e203ea80fdc0e7f6100a29f8129c0947025281dc5124c86be46bfb060c0d4c06a903d0a1b241c0e06a806fb014500c1298680d7001ea109e442020797b08107dfcf0ac2004fa4040b417941655054e396d04661ffe419c4246107e183f605140ee30fff1e128289c797c3ffc835207715e1283cbd838e412003d0a3efd20e40fff0304300d083b2a12a464fa3299195686500653819581a5c0d3a035081a587c7041da20ed872ac7afc14620e9c1639928d07350a48051820e9a16380bcac38e4528966e46bb219240d4c0de70b5d0fff07afb07210b1c05e5395705e5423f0fff042d84241086c06a5435523efd0d4c0d56035a01b180dac0e0706d58182534e805f203d0a1900806e09e70229211080930049620aa83d7d3a0c9d04601c0671a0d1906490b24fbaa6232c1077c711d0a080341924e75a32ad0cac069605950e8c5f4843ffc83220f2f5e1281dc50a28419245950fba910b7052e1ffe3efe08028fff20bba205c8302885b021a0289c0ee28fbf42c93f83835f3060c0d4d060a82801afa158f00ea1ffe4149449b100d01f9c8a2720b103ffc0ee2c1524e4f0a2707ff905a00ee2c15220b4a216c2120ad2307dfa3f390b22057802f29b4f9393c15087ff9058082a08936201a03f3982b488661f7f0fff042d9053c1f9cc15a449b415087ff83efd0b243fa11f1c2b8e828330530507421999f7c29dc14f4ba0a6200249a0802c06d1691ac5c851509f78a4aa28ac3dc42b1c124c86be4353035980d680e070453a8140304cff28d3a41b2426b4321c190c0a8642da212808f3c38591c2e870c435301aa41aac06f903828365c8232182611cc08e7045bbc3882db2315d1a4e0d3f05bf2183831b41001090288b6022e100b82db24e9462bc41c8d3a4199527402dfa0a723c1b55c00626822e081685b721359135cb62302e905c89f480100131ea3c1b2086823b97d429da6197e8cc64328019581a7e0d3e31df04004693a34a90d2cbc5e43280329c0cac08d7065f8199419563ea1102d073c5ef9bee9a077a69d180ce0e0742da21a980b5406be202dbd34a02d90291082c40ac0304a18210be405f805ff8e628814e04004240a3ff81ffe40af2055103001e7c8794475503f180fbc07e004f3900d5178e40484693a34a90d2cbc5e43280329c0cac0cbf033e034181a1e06650341032ac0af20562040b2d58408d4245e817a87485d8a074aa05c2179478fa079803cb3e1fa05b2f7c83cb416d918aec032460b0305c1834063280070f3a47bf2ec503c8c100539a241ca1dfc8eeb5d8a0eee879323e6d76283cee08028b6e45638105508a488a64215102191c0e87044382b00f90d4c0d4f035481264093006e6037481be40e1c06f205b5a2b180b30a32745fd0172117d60c2e0c8b0ac71f10218250d4c0d6603710377c0de208964ddb819000932049605b5a1661161e8afb46ef235581bee61a21bd68def4353035580e0cf8820d688d6e435301ab01c1cf8827462fba678e41a744703a1c150d4c06a9035281af80d6440412029ae6291d1c0750022a03a9c1d6c0ebe07638fba8755c1005168c4045440d0207e01fc19e10cf2865003290331c0cc0f1920b6c85e105e38b7e8493241c90b541ea959fb0401443f8452821d08a6856381c111a9e0d6740d70d66035a206b8c393e3885b7217484bdcd569add441c87f92229a7dd287a243cc2279da99c1005158e400a200d246710df286fa46fb241b10d4c0d4f035481ad00dc806ea06e78c0a4158c092642d52cdc8200a2b1c34e8bc720703a41c90d4c0dc7037301ba4158c30290493216a87c42842a562306be46bfa1a980d520e0706fb04670d3a4fe5977400624469d234f90ca0065606630f0b5773aee920802841c60550b6e45f7051a56c4e0bff02e421368d9bc2b1c0d688d6a46b5a35b90d4c0d4f035481ab00d7c06e6037481be41b3e06fe070702499158c088f105f94698836041c8114c86b4435301af8114c892646b522d1836ee8d4f0e1d05b445b5216882cc411490d4c088f31ed06a61c0f06b443533e2088348452849b012319104279d9a9c3ff81ffe07f8427c8e7f87ff01c4509f21cba0d4c06a5396d0ffe03a88fe583e5432fd0cc48cc64328032a80cac0d27069f833fc1a7c3c86055fa18990c4a8a97033503379f74419b0569489e709a53c1b4d863ec18693a34a90d2c8650065381958197e066506558f06c7f0810020b6c8c575fc0a3058182e0c661dd00fe35177ef15608008624469d234f90ca00656064f8331c198c3ea1586105e57dd31cb632cf0481462baf9807dd4859a059b02cdc0b3804840487018b80c60073e5ef32fdbd0bca07965cc3bed982db2fbf07cee07965ef9226d87eba8cbf43312194019540d27193aa33fc7e08855405bf22599f40c10011ffc3f464693a1a59447c8650032b019b019f60d06034c834e819562af4440b22ad87e920bea13990ada84b30fc8514de269a0b6cbf1843280327c19ac0d1b193aa15307e6a2af4458ba1a010c38065605bf2337812ccfc66080085b642aa02df912cc3f19466d219b90ca40caa068381a787e4285390312a1899162c05ca023b2106056d410010b6c88ef447721060162c0ada42e5062493b7be7a82db219b019f60d06069d0f7c41e9e8bff1f82215440aa81d3145bf21108152e0ada42e502e580c4c8538134d05b6557a22afd0ca28a97032902df90d1c506a080085b642010c9b9155432754347219400ca40cbf067d834e80d2813ea455fa14e4152e21300c4b3e761f72beb382db2315d7c4e2dfa0b6c8aaa046b84f7d78bc3c60054b82a5816fc8afa030e0497c58d4e6e1e11412050b6cbe321f6084fa9197e866257ba8194019540659032e0346c19fe0abf454b82a5816fc8afa02610c9b9109e893b113f05b645378f06d198e86500336033ec09a48abf42611b398328032a8198e06627d43040042db2fa40102c854c09efa15507d40865006638349c1a7e0b7e5e430fa85198c8656069f3e91983804818240a16d9197e0d3a183707814122e866543332329c0cac0d2a035102df9790c23f623370c9f56a4aae94c2cc12057d02306e0f028245d198e866457bd819400ca4066c066bbe7a865fa19895eea06500655033580cdc098709a3065602a610769cdc3e668200212057cc43a314693a34a90d2cbc5e43280329c0cac08d6065f81994195637fb122f39871cc8af08817dceac2746288d778bd0401443f811040e228728022921ad11ad68d6e435301aa40d5806e9037c81bf81c1c3e4945df8e8c57c403c721e2f2235dd96410010902ab910392a61a1237e07184a34a2ffc18f40e374c2c8bdd45ef61e051e0d8b0c848bc16d90bc405e416fd0deb5cc28dee829c88ee82bc083d5f16416880a4c04480233049a82bc09b65571c8cff50c31cb8861b02ebc0c6c84d24268a307d37242b1cb27c1be4c34410011ffe078e478f213c80bc03a314693a1a511a5486965e2f219400ca40ca7032b032fc0ce20d06068f833a80cca06700341032ac783605620477af7ec102cb06e045d0221c6cd23df55c23213382002f678084a08471ecba297c4ebc1530110e2b6a0bca39ae6c921e82196c066c0683016d93b3409e605bf2269917340b9604b32112820021f950af0365a1ee00eac1102c89b602a60f74d177e05e51d18a1e591a4eb9914328017c81a0c15aa080085b647ff0b0b44804867e467fa194819540d07034d0198815ac856a420c02fa911de85ca029c86268200216d9154e3da816168900957760cfb467fa1e590ca00caa1cc381a141a4e0662084522b7d0ae08a97042382df911dc8bab329f0bbf02f28e8c50f2c86945cc3819480c10868602fc0adf8693a34a90ca00ca7065f819947836ee1a08008fff1e700f41d10b63d041eaea21a8396cb9915cc381a951a9c86a846aba18210d4c0d4f035481ab00bf006b4036f037ac0de80d7f037e061a035c03d6207f701ca40eb807ee03d42e8c50a280bc6059502fb80d28bb005e2f21e850ca40402023501094108e04f210b2233a80a54275e7ac0957e2203092642292479de41c12050e90079803cb038bc1e3ebd3644db0145016543a314693a34a90d2cbc5e43280329c0cac0cbf0332832ac7a763d4404932249d90941af91afe86a603548381c1bec18681d58221198804100109028936048bac1b93b4c1e3978e4f4ce6052249a0a280b2a1d18a349d1a5486965e2f21940194e0656065f833ac19ec06650350832ac78363c860229210010902888f04470f44c122eb06e03c822059108c2a525880014b0493412051ffc0936024e024dc124c853a435f213d10d4c3d024703bc7e9e558f37478e0ac2f1e3a0f1f8200212050a2805e005950e8c51a4e8694469521a590ca00652065381958197e0cd70675019940ce00cab1e0d826bc39d608ee5e728205960dc0917424e3c63820022118084a2a52429404ec85b722f7c73221e66080084815e66a21e8087c0e2f472b02018732285f205e3017807462a40f0693a440c270cf324798e87485e30874c83cc2f1843d8410010902bc76028a02f180bc03a3145950349d1a54869643280329c0cac0cbf0334019c40cca067006558f1cc7958213342220221c122e9cb8102d3669096d0481462ba16680b380fdf03f801e591ebc8a2f1cc8a5250746285f20453a349d08840650068302b690ab815b218aeba3143090349d1a5486500653834e81a8c06a11e430311d186e0636459f3c578717af094713c673862bc1e59784a3b7e08028446024c81055366216d20bf018220b6c8c5745bd018c9e2ac32ad0cac069674633a3148669ceb8515079082f9249886b721ab1e32cf1a4453419d919dc86500653832fc0ccaf1921adc9534035601e391c1c69d2783623be130c13b214563d9a145e52560d12bc5c1a2d0d27469521940194e0cbf03328f06c477417d063fc30dc31b416d918ae8ffe07ff82dec0c140c16060b8183018340c660633839780e600ec7078d01f301f6e0feb07fd016e41ff687f9474323278095004f902be0f0a47e341001090288d7046b0245d198e866543280329c197e0ca66c550f76451507b28218010b840b4f0900ee8bc2502f28f36821c188f823901451e0d45255396c8d5743562d1e82f283cd914563dda64201206080085e5079b2ee8077d007b245178e61c732285f21e032100808623c0b0e5b149586aba1ab00df80bee0c343b2c9df48effd197e8650064f8525577fa72da0800bbf858610d57435601bf030d03b7d0fd5048146532329c0cca14954e5b2355d0d5806fc0c3402fb81e8ebb2c5dc1272e0cf4c216ca4acee7477b23ba9455b873ad193e86514328019480cf03b8b4347028fc13fc88e7163504004200a1205197e86604663219400ca4065607bb2327c198e0674033c834f8145608164623ae61c108c05320535014e00c1089fe427f217e0116c04ae048ba24d8776a1cb6020aa5064324e49620d4a8d57435301ab00d9206fc04d5a6b8030d0097f03d5274143f541001090288ef445b04fa9a17c1001193e0cc71dc308168240a1288128cee3a0862045c1dc921981198c8652032b019e41a7c09fe45350c478240a23bd60dc04a2029c8245d5700e05a0cd00678069d025ac7360311e09029cb80477a22d848bc327d76ec86500535034e9c0b41001102c8aa709f52235c197e919116350c9f465321940194e06680338819c0096c84ce76d4bb66079521e59db3c3ffc0fdc0fce5d18a4159d188ed7576c287281dad073e9dafa9054392ced68482a39ea1ffc0fe6120a87e9864f015f076aa8fea120a8fd69da923ad8482a3aba765e3b4c1da3a1e141f4e27260fcb0b6e42e20171417be243c73233b45520a8f9f99158ecd07682a4150f030481483c0659c3794241503f30c210124c892702300245d11ac04a211d70c57507c818d94bb2861137430a2b07b7b02888f385b482db2315d1ffc0fff1d210ec0117b605ee031a031a80e580ff643fe03fb90e808fcf43d1232780af804f902bc0ec4c74ce079842f2b64982002120508880887040b2327d0ca28ca6432801948194e0cbf034301994122e84a20477224e8126e15ca0800848142db2315d1ffc0fff1d582182818cc0c67039803b1c1e3407cc07db83fac1ff405b905bb831681ff687f9474321fa91e8e8c9e02be013e40af0399545df817947486ba1f42220221c102c8c9f4328a32991956865003290329c0cac0cbf0338834e80cca0670034b0e059122e85320535014e00a7209360477211a4126e0f7645158e6bd730e05f20304217e047be04d803d5226f909880bfb052b812b8135697b66c3b081642a637d687ff03ffc75248aef02bc01c941fac0fce43e001f941e7e8e7a43f4a13e4193c3a991d4e8e99c6c92e90e08008acf04438c92c40b410010bca3a315d21ae87d0d2c888720eb04004240ae9ed0bca3a31492b8e90d1a4e8d2a434b2e8c10ca00ca7032b0e944197e0665065582059110c0887020c03ce9b2e410011ffc0fff111f0e9990e3c07c443e4a3e5c0e728f3a43e0215f0193c04f91b2d02059110e3a671b24879182673a30820021205749884ce092b8e8c174a23a54467da33fd0ca00caa064f8331c0cc40816583701061b2e416d90ac2b6f63673040043f2a1e816cb40887102d0481462bae90d62328b3602ce024380c602bbb0fcb12576d8b04004240a16d9115408ab075d81d880eac847642bc032fd0cc4865006550349c19fe20ee48bd05b682002e87c1e8e0f3a03d101e801e7e85781b2d020590a982b9142db22f180bc00b7e5c678d2782db2315d71f68bda02f9017d017ce39c947ff03ffc740e8730076383c681f6e0ffb43fca3a190fd48c9e02be015e0732a8bbf7323040047ff03ffc739639ef438f01d400ef80f7a03e223e380f928f97039ca1f010af80c9e1b2d0205912ce0f5745178e64559a65256739e854c1cf409b850bc039dc039f36698240a315d0cfc8cff4329032a81a0e066218370db7d0b34059c15ad0ffe07ff82efc0bc03669439403ad80f0a0fa703f723f9957f40c9e7323040042db220597358433a1ffc0fff738b0ffe07ff8e4d0736e8aef02bc01c941fac0fce475701fa01cf4878107cf81fa5193c39915669a40a82002e624102c8cab432b01a58735ee68a14d413fa0b6cb9ab05bf21781ccc43ff81ffe0730076383c681f6e0ffb43fca3279cd043a186cb439ea0b6c8ffe1ccc22efc0bc00b7e47fda15f1cc8ce6546cb407e54bb305b6462ba3058182edd1e0c128e07470721a980d5806a506b7072d8453415306cfae5fe1c0e8705435301aa40d4a06f906cb072d8a2ec12050b6c8c575cb78e5250b34059c056b234191a0e865003290349c0cfc0b7e42f026e182db2315d1ffc0fff030503058182e0c1a039803b1c1e340fb707fd03fed0ff28e865ba3a32780af80bbf0304a381d0e0a86a6035481a940df20d960e5b05175145e07b2451f8117009fc8837433d232a832c416d918aeb93f43280349c1a7e0b7e431b21780186c871e090285b6465f833ec4dc285e005bf2dd2469543ff80e22857c0e5d04004240a16d918ae8ffe07ff814701474071e03a801df01ef407c447c701f251f2c0f97039ca1f010af80c9e02bc0d968102c854c1c83a2efc0bc0060945bf2381d0e0a8d27435301aa40ca006a5037c83658195c1cb6041ba517508b80a2f1eaf0561511b019f90ca40caf033901a70106e84de445d011700a70925e090285b6462badfe871d4851c051d01f181f2c07c04270a15e00ce2a3d3432802f180bc0b26e080085b6462bae048719a85ee05ef018d01f9e85781c68a19c50ce48ce64673a19400ca40caa032b0327c198e0660034881a106b12205a09c28a67137f0650067db7d68240a16d918aeb83042a60e1847180859a02ce01fd06c728ada45e33770862bae27c71428c5a03f5215e0715a38a8465fa1981198c865003290195819be0672069f084cd14d4e05a0944053905378e05923e2d922090288ef445d0e2890ca00cc764250fff478b05b648bcb88c8240a3ffc1a4e8d2a43280329c195c067106830347c0cca06700341020dd122ea133445d0e1b0148c8f0e70f48650065f819c419f60d3a055fa15850af03881429a2143847727814207e8666432b01a88162ccab609028c9f06638337c0d0223e4048bae1b04344b67e033f215880ca40d0715af0fff02bc078150ac406604329019c81a0e06901099ae11856d412050b6c8fff05bb817806c72383743280331c19be0681069f8245d708a857802b1078150cc086520657819c81a0e0690041ba84cd15b488ba052305a0862badbd9446c067e5956a1948186c0672031b22919099c35fd20f086a903541cb682db233ec1a740abf45d708fa10a701896080085b6440b2327d194c8cab43280329c0cac0cbb065f819c41a5c0d3a033801a840d2c213345350cf49152c38161b1d82df90bc03639645705b6462ba3058182e311e080085b6462ba1488700404e24270a13c817bc04d8466fa19c10ca00ca7065f83299bfdc10010ce28672432801948193e0660183708168200212050b6c8c575bd62241c090809461be28df950bdc05b807e7adec50af00650064f820590a98306e5bbe8ad78200216d96faa85b903f52dec50af00650064f820590a98306e4331232a819fe0552157d04004240ad9a4102c8c9f465321940194e0cbf069d035186f6286a10477a2f181254c912080085b645bb02ddc16de05e01bd8a1940193e0d3f040b2153060dc86624663232a80cac0cff069f0cae455fc32fc0cd0306e0477a22d825b4dcb808008481462bade610a380a3a03e303e580f8085781b2d020590834096a082f2349d0ca00cbf0338b6e082db2315d1ffe377c42f7018d018b60fcf42bc0de210ca00d06068f82b5d0ad88a960b4104004240a327c198e0816448ba1530083404a2056ba23bd5c5c341e090285b6462baddb90b34059c03fa01f956c72857805e3015b116fc98721a0d04004240a16d918ae8fff1ba323058182e060c062d01fa90af0375143280327c198e0816448ba1530083404a20477a19810ca40d07068d01a4015b685810b4104004240a32fc1a740c47429c823bd0834d0be194e0665642522360c4904004240a16d96cd20816464fa32991956865006538195819760cbf069d019940d420696048ba2df909440bc6025a023bd64561182080085b645bb02ddc16de36f203e001f946dbe05e01b7b2dc40102c854c020d02afd175c371343280331c1a7e103f5956a12881a7c88ef432b0cc6865f834e8329e23be0b6c8c57464fa329919569a9643280329c0cac0c3605d7032ec197e0668069d035180d420696055fac8ac0c6c854c02b28cf480c9826df18ff05b650d121581175c6a5a08008481462ba15e06da6851c051d017806cb421a2440b219f919fe841a0329032a80ce40662139784e082002120519f68cff4328032a8193e0cc7033102059122e841a39bd04004240a17806cb4363910d12205919f68cff420d0194019540cc70331365c82002315d1ffc0fff0797a1c600e92079a43c903cb857fa0f2a43cb01e390f22074803cc03cd8193c05781b2d02059110e054c1b4fa1780154c2c2d10d12b09c23de8cfb4328034fc655a8c36031b231ed845c12050b6cb6691b3e8d9f90be40be71613a2df9177e0d274695218250ca00ca70703a1c11195c066503530353c106e8917435f01c3808b808ba049b03c7d1e56892645a30293d129cd8ddb3dc11685686c1ba0b6c8fff1b3702df9178c2c2d10d1289090cfc860e03290341c0d208f0e1ffe0d2750a121940148c8f160800848142db2106812d40b7e4693a34a90ca00ca7065f8199460dc08ef4251091782db232ad41ea865602f002f18aa4c3b580ee4077403a201db90ed08ece4767a179409e40a2762a909e76aa104004240a315d0ca2066403390341c102c89bf42a6028e815b6859a122f0bc603080b9b83f2a15e11ee410010b6cb62845e302df91a4e869650a1219400cac0534065f832ac11de88ba102d223e4785302c16dd0b460527af6b8225049a85b7217700bbc18220902b6061b08b21285b721af80da806d8037c82499142e85c844fb21490185e0beb5ff5040042db2331d0cca86500653819b0194c0d2a0269284bdaa8c10010902844402910251811dc88ef4495022dc6b9eb5ed433621940193e9da60802845803a723a69145435ef4282a1a9836b4353c6d74363c0db0ac22080085b6462ba1349084a0816464fa1945194c8654558e019400ca40ca70655019c419ae068e033801a841a2e0987426c02be80aac0baf027022c5d0be805a50c6d04005ae501349084a30f8102d0ffe07ff819b119b48cdb432801948194e0681067d0341c0d10056202bc815b117ced5860800848147ff03ffc0adc359c1abf219b119b48cdb432801948194e0c9f066381a040ce40cfa068381a20102c856202bc872e0122e844402910d58517ce04b009c50ffe07ff8221c12be09a643362336919b6865003290329c198e0681068381a400d10056202bc8c1b80800848147ff8245d094408ef441b022e815ae8ad642fa05a08200212050b6c84d250978d5c0102c84c20212872e016fc88ee469522518c38c12051ffc0fff064fa32990ca00ca7033e034181a1e06650341015e40ac432124240a1110128c08ef4495022dc153c2b5a080085b6465fa19890ca00caa064f8349c0cdcc252213a2dfa0800848142db2d0390adc3533420481028115408ab0487812201d760762023b232fd0cc48cc64328032a80cac0d270337033fc1a7c04d2509782df9175ecc720800848142db2d3710a88054502a3016f80f7807d203eb01f68080c05ba02de02afd19f6867e467f233fd0d00865003290329c195406560663833580ce80d36069f819c81a0e069c067b819880d3c0cde0269226993d8e350344db8137015b49e05048ba25199d6412051ffc34f61a71211101374091742510d3ac11dc8bf6049b81271a71c120518ae85f404dd818d969d6091744a3023bd116e061437430481462ba128814ac08ee429d224dc191c09d6130f04814270214d00a4408ee446b09178200212050b6cb4361a63212a812ae0ef60783826990cd88cda4337219400ca40caa0663819c80cc4321242220148826f412050b6c8c575a288d2d86966888704af8269919b486520339026fd09bc8bda028e32cd862ba31ac1fbecb3608008481462bad2410a3807c6048381218643e31605a4d02afd152e0a9602b302b3868b4b33f032801349193e0cc706938205909844192692e04d25097b44c8336233690ca006521586a19c817ce41fe080085b6462bacb3517b405b8062d8d205689804d2433621940193e0cc71a0d081682002d1690ca00c9f06638205968ce86604331233190ca40caa032b019c80d38066e067f834f83d8e0560455fa2b38152c04e0430a029a83134100109029cb8048ba11100a4409460270223b90ce48425032903368269432ec197e0671067d81581157e8ace054b0cf48270412050b6c8c57451d02f79966c1001090285b6462ba1760109c31d0040b22df920bc0c9f465322f6817bc06500653832fc0ce206650f028245d0888c79a0b6c8c5745bd83058182e34110a2fb42e8f02900b82002327c102cb40f026927b1c3e3e097f03d921ea91eec8a2a05ff8295c09e086d1435301b781c0e2aca150d04004240a1098109c04d24337232a80cc41cb867e3095f04d3247ec337416d918aeb3ef45bd02dec18cc0c6703b101fa90af034004d47a93b935e833ee0800848142a90158119f68cff43402194019540656064f8331c0cc40cde190a0816848ba2518477410010b6cb36919e30cf390cd88cda4337233790ca00652065501958193e065e0339019880d0033cf42bc0c23d0ac29a8f02550255c152c33d204df215a426f414d0147e0522663b078066f7040042db21349134c9ec710978255812bece9a0800848142db215100a8a054603de01f481f3c8abf42bc033ed0cfc8cff43280194819540cc703428341c0cc433ab048ba1110128c0ad6449508ef8240a128811dc8937049d05708200216d918aeb37b42bc0c27d494a0bda05ed817b817bc0634062d8ce0d109c0816464fa32990ca00ca7065d832fc0ce20cfb068f819940ac28a9619c3a1110641e41a21ffe33784270214882d0410010ac08cfb43280327c0d0a08164212057183e003f3c0fcac45a080085b6462ba1760109c081658e80327d16fc865005ed017b81f9e8d0602bc056c8200212050b6c84090205022a811560ebb03ab211d90af00cbf43312194019540d270337033fc09a4a12f02b0217605bf4100109028ffe1966a21e8087c048a0388238ac0e400e57072da2018080a090602428cc2510cc3317666b05520ac10cda4337219481954065e03390198809c08534051fb31d82db2487066260b7e42aa01870157e8560454b0159866388d3b434f234f90ca40caa032b019780ce4066e0663013813d8e0534023008ef9956a18951a7e864c0328326c85f3812c0425e9866137f0d27469521940194e0671069d01a8423368a4602fa04e08713a712d0b2c0726454b048702c7a0724597c8cb451a4e8d2a43280329c1a7406a131df0b6e45d5015500c380abf492f8216c20d805c8596d234e91a76869e432801948195406980339019b865be04d044dfa13040be40e3645ffa2ef85b72267c0bb285f80839146387ff84654655a86a04329032f81a4c05a8046d0b1b82db22df917ce04b047853154190f8ca7c650a854c02190221c12be0abf44d3219b119b48650032901a04195e0d070348034bc657020de175ccab6090285b6462bacab90b34059c056d22f9c0aa82dfa191e18da0ac4caae18ae99ce0c4b048142db2315d1ffe055418f282df917ce0b9b456d224a818fc168208008d2746952c7410ca00ca7042f819b00ce20d37069d019c03d8e212f026927c7c109c04d8055fa1581152c056605670138114d40a46492f0481462ba3ff8642a859a059b02cdc0f0a0fa707f3212100c5c073e592f83b7d10ccc9d264e210020800b26c43280327c1a360816446b82aa82c6416d90cd80d37069d07b1c425e04d245bf21760175e0abf431222a5830a411c83896859607eba2a586448a12a464fa19401976068c057fa16010c2422fe5a92919b454b82f9c0960060e17370c9f465321940194e0d3a06a301a845a92919b45f3829180c1c064c18ff0b6e456381b980dd208a64563061a11ad48d6b48c52353c0d520b5f038701bf8149e292902e422fe8a34c16d918ae9a964c55818d90c8c0c36623705b6455fa625c0aa8ac525cfcb086080085b6467da1a010ca00656064f8349c19bc212a612931c662e104d24212b2118f028917847721289900c1180e6f410010902b2004336219b90ca00caa064f8331c0cc408164f0284fa9128c245e0800848142db284bc09a48b7e426101550175e1d9a040b22afd193e8ca6454b01598159c0650065389e7d0ce2066503380235809b00917429104e082db210c8110e095f055fa26990aa8066c466d22df90ca0065205f381a04195e0d07069782e6d0ac40837457f0ada82002349d0d2c8650032b019b01956212a040b2257c4d341001635a8d27469521a590ca00ca7032b019b00ce20d3a033801a841956119b5095029180be809a644af8205930b69f1f056701360270416d9632e854c02190221c12be0abf44d3215500cd88cda433722df90ca00652065502f9c1a7e0672034f01389148c466e080085b658c4234e90d3c989e4328032a8152e0aba064f819b816fc8816426104d28200216d962f0212a040b2616d152e0b7e42610187009a486254336219300ca00d3f233705b6587c2b52530b28aba05b7812c00c1c890a0b6c9a8f18b22327d5a929859432802dbc152e04b00307034e91214100142540816455505608200216d910cc056142b022a5c561a86500336013490bb0084e48a90578184fa216c10cc212a464fa19450ca886500329032a819f6068e068b8c50162860edf51b10596146c258f87ebc100562503120474783be80f0a0786040d839a90ecc91aa0a3e2c49d08d21aed035301af80aa4163d449322a5823be8afa02d2058c87d3a8d88563835980d680d7606f58229d2908225a1ffc28d847f321cf938963b7e16fc86100c4d30ed188b0ba1479fc3ff81ffe09e7184f83f391cf487e94254013e4193c310361c7121c53ff06be46bfa1a980d520e07070b037d8b38cc4040a4a1eba610c315e080286be46bfa1a980d5206b403540b170453416d9193e8cab4d4b219400cac066c034b084bc09a48baf16fd0fff18742279c613e2c041f9d0ffe07ff81e850e6c857c1e8d30e115cd0f3f87ff8279c613e0725075701e041f3e0fd603f301f041f9c87e8073d2c31c0edc87b658450c1b461680f4e452b82a190dc0b08d46ab010d080b41ed9611430b807a72295c150c86de437021a981aac0d9a036881ad809b23030114d2f75158e0bdec6104c29a126c048c17952aab8200a37ad1bde86a606ab01a940d7c06b6020aa2499088c114a0902921c0f028c1cd5504091758372a708200216d90af020f51847a33ed0d008650032b0349c19bc212f02692269916fc895f213b04004e7d9a90836f26e8182e431f83134315d0f6c8a2a03d7273250c58c0fa126c048c58430400454b0abe0102c95480f8fa2afd0cd8866e45558194019542b0d434f012c11204120524382a6b4f028245d128c4fae08e41c2342cb01f9124380a96055faa9850aa8095f04d3219b10cdc865006550349c0d3c8d5e0800840142db21b790dc086a606ab01a940d7c06b6020aa229d082c04461820215e041ea08164e7da33ed0d008650032b0349c19bc212f0269213085bf41f980f82249a0b6c9ec74e64a19b10cdc9baa464b8194019540611069381a7816fc8c360c4b0a570543213b90992b5f6181e85da0c13083a0935088f08a52b910f6d05a917f88c0711c0e87064353035580d7c06e004932293c5434c00c150c86de46df236fd0dc086e143530353c0d520d56035601af81b1c0dae06e301bc00e1c06b2037901bf80d6c06f804932249d7e141005158e0a4f0527024990d7c86a606b301ad174242a190dbc8dbe43530353c0d7c070e049322d18322c100516dc8ac7053b0bf40124c86be46bf235fd0d8086a606a781aa41aac0d66035a036781bf40e07070b01ba81bec06ce037402b182ce2146945ff82fe809b405c8422926cdd741c249c5ed286a6035881ad00d8c06d603710377c0de20deb06fd0381c1c36040145b7211490884041c024b01264111e043a4ddb82dad0852042a17d3a2ffc181e860842e70be600b9086fa46fb2353c0d5206d206cd813644ef4bdac12f62f9817b72be200be4064003b423b3d141c09e603b4a2578147e18673d8f0ac705fd0303d0c10864002f301661161e8afb46eda1bb91a9e06a903750373c158c8c9e5edc85f20320028385f02079c4da507a48240abdd43c0a09174332a842c198e866543280329c0cd80d2a4edf0cbf43312194019540c9f0693819b93b7c18250c8a8c4e17af0beb149486098200a2db9158e06a5036a01b601b6e06e6037481be40e100ac605a30bcd0082a842a02bb22ffc17f40a5e42e422fac5e881868438221c150e0c8d4f0354835580e1c06f206f78191516d68c2e030a859885b724670525285d005cf030ec0e1c8e1e5796a353c0d5209f646b5036bc08a48496141d0401441d01070093486c246a7835a8229410050852042814372e7e5d3d0ffe1777a13c40a78125742670289c5dfa074103a1227ac13dc0e6e439b2ac705e2085aa073d215e034f2a4e943402257c0cac0cde134d073842370bc1458d686a60358837ac08728b6a42cb0b700b5e41005082c083a0aa40bb1d0b2c0e7b454b2a61827c842410d4a8d4e43530353c1bd60d87177902da908f412861ffc05aa15cd07e987ff0bb100e820742576e2bb8909402ee517628289c735c1a950d4c06de4a810a27039c239ad0a582ec54ce598b28200aba790b542ad50c5921a980d4a2b8407372bb141cd689e6167ea105810741548039c211b85d8e859615000e7b85b5250c847f4ba38200c3ff8158e1090421c010d85d1686a5435421aa914ec0a5b0250014b00d4c06a906ab035980d6806c606cf01b581bd60e0706cd836ac08a48b6a42da227dc112c88f7031c03218379804da04e7212f9366e1eea1ffc2e865748212805d1e90904352a1a981bd60e0705b5218e0217e21e40fd32e8b17428e7a8435821bc20ac2cb952f42b1c212084360352a1a996ab41db90af06d3e08a4841c112d0516051b014600a326e5a0800840147ff011c85888100316d92287c0a7c0a7716f3839e90fd2ae2d42d202d58127e2e5b16f921a980d4a04154e5b010581e5487b6451501eb954ea121c0d63020591554185b454b94318200a211810d4042907952b8fd08840452435a21a980da206d4036c01c200f6c8b6e4517028a80f5c89f6153a84870358c0a1e5564030ed1e9c8bba4223040043db228a80f5caa75090e06b18102caaf45564011700aa81ae850832261d195c865019ad06520cc1040156332b811108c08170435010a408502c6b4795212850d4c0d87436221ad01a9e06a90229236a80db4044203db2100109028a2a03d7227d8143c861a0d4b0205908b821064657232bd0ca00652066381980122e894611df040156f921a980d720d861635a12850838045246b5a1ad90d520d560379037bc0b68847045172a378200a2b1c0d620d66035a0381c08a4841c044b210e909a869d21ffc05aa16f1ab4547fbc10055b802dce56eca10705b8e06b1035a01148568c21da0802acfd420aa1a981aae86b1070381ab0087486fc026a18688200a3ff80e84adc3420e011490d6886a6035c836185934b46659faadb5435306b18200a2b1c0850042a0250a361d0d8a8d4f06ab037381bae59361ffc043a451587ba85638b3455aa485aa05ab024fc094007e8073d213e45b3e886a0e5b221b85afa06a54353035980d68b54e08028f2a45130b5e85afa0a8656ca21a980d6206b40e68843a8200a1a941bb412d1020aa553015f60642032201eb9082c083a020e010781e7e84524f63a35a9312e8d4f054b01bc0161e1f92080286de563006e08200a2db9158e081702148b55d0d4c06d4036c01be40e102d5a0543236f91b7e86e046a781aa41aac0d67070b81ad80e0c04524b388225917dc06094607a1ed90bb40c3b0a1d052504fb0285c3db42b1c1acc06b4036f0b138229410055a96853c027c813e00e822d391cf52d18168aad48946905b68200ab4f01cf4ad4043530b1ad08382a4a08a50401435a011490838b1460802ad2816998b4d10d4c06b1043b2205c43bcb26839c410055a5605b446f5a37bd0d4c0d56162d2cfd8200ab1645992b46a568205b4568ea72d959a606a546aba1a980d580e07037e1868839c2b2690d4c06de2a5304700943052c168a8b45039c4b3ac3f441ed90802acf8167ea1a980d620deb0703838580b688c860304ab34c0874842a167622b1c0df48df646a781aa40dd40dcf2c9b0401456381a940dcc06e959ad0401420e011490d688d6b46b721a980d5206ac037c8385c1c1c167159c90b6e42f8017c421328aee4703a1a98374c1005158e2cd843530371c0dcc06e9056302bb915d68bfa0215055a8378837ad56a41055158c042a15d71cb6481011bf87ff03fdc0e8487e942d50b24c0a282cc358d906a6035c8361858d684a1440b847087ff013c40a780a7b092ba13d813de09ea07a321ea556382b6803dd21ec5593486a6036301b580de20deb05b5216d10b30840142db215f8160e0b06050724870550404ae041d8abd1134c897b42aa019b10b92065006938b7e85b722b1c1b0c0dc7037301ba45328a5fe08028ffe1636a13c40a781257427b027a8144c0f4643d4a1ee955f40fdb45958b13416d49a2343d8a37ad1bdc8428051f87b1d12bc06a60354819b119b4a993070b819400ca40c56433b019e4183604fa09fd0ffe162d87ba8200a1a941b0c0415421404a18200a2da934468deb46f7a10a00d4c0d56035281ad839a210560a58b1660d6c73460802aa4a02292107058a686a658a306a506c32aae8563835980dbc154c112d0b2b030b02da91bd68dee435301aa4532c0e1718ad048142bc083d448048cfb467fa194019540cc703310245d128c0514586706a543530381c213272c6080088ef422d04fa840b428ac145e3d5a0800869e511b232a808040cff4dbd05b6462ba2f9c0be8260752ef1a8487ff0b0691fee8741464f015f009f2547e567e8a1f029f029fc14ee0a7a15fbaafe85808ac0b55c70aff514561b9e42be073887ff0b0190af80ee7428b07ba8733a145839c43ff85800074242bd0e7a87ff015f015ec1fa61ffc0e6b42be079a87ff03f990af81cfa579285a402d50afbc57448edf428c01464e29caf2c57982b9105b723ff81cf487e94795241c8114c921c043301ad11ad48c7a03530353c0f6c985906cd01b440df2070e051501eb9358c07e45564016841e9c9b770d702136452521b3013bf2b915725048155e20c578240a315d571a2ba3459b016700c6007e542bc0aef914563dbe0f2cabbb15b48edf87ff0219841ea26d9467da33fd0d0086500655019580cb806850693834d80cc40cde13b789cb8089c057042b922a985fbc19400c1c90ee57322b9d15cf2146414561daa56d23b3a099c2b6903b7215e146c4ae441cf487b6451501eb9358c2a870fc90a2b0f6d0578482b051a051b0ece82bc288787ff015b853cc073e03a12ad1d099c2b6a44332b838563ab4d861f0487056fe1ce22fbc331e158e0a2a0737aa9d4358c2ac8073722ffc56b48a0f027821b450da48da743530353c0d580dfa0703837380dd85e4a1cce851838a70481451f87b1d3992866c466da325c0a54065006538331c19ee091744a3053a856382ffc09428d8646c3a1b150d4c0d4f06ab037e81c0e0dce06eb9792837301ba4158caab20cd0066c04b704d18735a28ac39c4331d2fbc1896106e9a970cc10deb55670def87ff0a5cc5556073e03a1239e9193c05aa02bd0acb1144e12570735aacc055e0399e0a2207384737a14b156942b1c55ac84f1029e0495d13d609ee073721cd9561e86a606c30371c0dcc06e905632b1382db2327d19568650032b019b00d2c1d9a10978b7e839c2a65015d6963b15dd0deb158385b48200216d9193e0d270d7b08168266050e863d016841cf68a9613388120555ea888704af8618431ea0837445d8917854b0abd51174088704af9a1b8aa42a618200284a8102c854c157f2aed0c5921a99571424f855c486a6035a035d81bd608fb447fa16d1160e0b2e33af040145638371c0dcc06e9037c82b1815dc91bf0bdc22bad17f4654e5592852c0e710b6a551b85b4829282a190dbc86e04353035580df207062f710c87181f18b35573040044f30aa08102ca1a2422e012c435d089a642608336939f4865202b4032bd0834100516dc8ac70352836181b8e06e6037482b180e70a9990200aa65020ac2ffc5774120552f62a36464f015f009f227271523216a816ac04a0045321db90fca06b64a9a035581e5486e0043304b442a980a8643d723cfd147c0c8704f387b1d12bc26954336213a40ca01af3466399e9845321ad91aac0def02d085b487ff82aa83e3e985b4336219b9152e06500655050c50d24069e08ca85a8864fa61650ca0064c060f98d9820022059113c865143290cba8200216d954c28a9715328a34840b42aa83e3e84c0046b9b338200216d9312ea9764f122daa30b61d9a109790cf85b72363c0da806d804fb0285d14348bbe099904014563810550d4a86a606b301b784dc4225a0d6c8d560370037bca95441b0114c8d6b435b235b90d520d56035601bc81c2e0def070702da90b68967102d0859887ff03f980fd28af602d50a78020060b6e45638a87824ae08a654f321ad114b6052e035301b980dd20702056302bb915d68bbb0c01040147ff02b1c480e29e64278829ec09ec09ea07a321ea553e686a606b301ad00dac06f106f58114516d485b4444b220fc107c04160aa40a7f81dce859607eda2a5830b662be1ffc0472043301661160c0a0e03d8a7b1d3992866e48fd11958200a2db9158e0d8606e381b980dd204a1456302bb915d68bbb042b855a85b722b1c114c9a11435a259554c1c2db9158e064e14e8822990d6886b64353035580dcc06e9038101b801bde0ac625d90b6e47ff02b1c0a780a7b092ba13d81e8ca98a0773a21980f74a9ac0250a237c5306040147ff02b1c1acc06b4036b037ac08a28b6a42da2225916560416041f820f81fb68641054b02838312e1ec70f63040145b722b1c1b0c8d87436221b150d4c0d4f0354835581acc06b406e701b941bae045145630225915dc8aeb440ba97c86c30a64d11be128616dc8ac706e381b980dd20ac6057722bad0bb4156a16dc8ac7059702da934468deb446d81a981b8e06e6037482b1815d68aee45dd855a85138145024ae2976464f26bf87ff01fa515ec4bee1ffc056e02bc0a3341fcc07424801a96b8a0907ba87ff0a4c152a8295345138495c0f34851203dd21ec50a58141910a78a564968c26b909ac8976025d102686df2852d1a9e04ba06b3a14c94a783ff843c8a3de150c86a60dbd05b6462ba3ff814dc053005138495c0f34a8fa42e4814501dce859607eda2a582c7a8cfb467fa194019540d27069f81a900d3c0b7e430e03119183c063642fc81694647ca3bd51f885a4049f812800aa428ee524d0b6e45cf01738322c2db91ffc290603cd2a3e9173c0b9f0a2d216c052288514028903b9d0f6288ff435e21aa41b7e4b461ffc2415090e03b9d2c7a88ff454b035d91aee8fdb43530353c1bb406f044570ffe144383b9d11fe86bc4354836fc25a207b1428828d887ff0901947cc8fbd24b43ff851ec24161dcf0ffe147921a981aeca36a1ffc0d86097004a19476aa36492bc3ff851d28a27028a28e687ff0905451b00ee743cd2a36d0f748d7646bd21a981aac06a5037c8365ca0943ff825c023fe144e05b642a90487023769a79454b832ad352c8656030e1549916189ae864f09d5551469257427c81cf8507e28870733aa2ac517228c0435327a3837c82db951608e1a4356035ec4bc423fe16dc893f047fa35d91af686a6035601be41c34062a462b218540b908c3a0e71060608ce21be50d4c0d7606f5823fd127e2daa4ec227601416039ad507e28870733aa249233886f94353035d80dbc0deb047fa24fc127c9e964f28284714448a22d0d4c06d8037ca873836f038593c5ca1480c2a315a0800848144330289841ea26d9467da19f919fe8680432801948195406560663819a41a0e0662066f09de048bc120516dc85c8542a0399d10cc0a26107a89b6519f6867e467fa1a010ca00652065501958198e0d2703348341c0cc40cde048ba9df1128c0738452d823b909940c3a428928471428a9ea070bc2db90c548c5645dd019080c800a86460721b811aac1c1a127c08ff435e235ed0d5206ac06f7038693d0c120516560b2e073da399d0aa40a960433028980abc8cfb467fa194019540cc703310245d128c08b711df04004240a17a84f8a0e675406a2cac1cf68552054b0157919f6867e467fa19400ca40caa064f8331c199c06620e758245d167e0946045b89e0011de8816453302218495c2db94fbc8e16470ba1c310d4c06a906ab01a941b0c06f90381036fc1bdc070506cb826b909aca7ea05b3a9fd40b9085de06430c0e8200a2db916fe097702e901055181c84c5042b018050a5c128608028b6e45ab01280150c8c870607217780b90860144bb8131420ac18a918aca7d1425009f544f908d964354836fd3e941be50d4c06de03210a8693e721a981bd69f260df227c846cb21aa41bdc064116cf0b6e44d729ecc26b42db9165c279413d1a1a980d4a06f913d8a35e91af68d5603560365c1c3409ae426b218a918ac8bbe05d385c88200a23fd0900893e046d81055084209ae46cb21aa41b7e0dee0543219105b3c37ac1c2c0b6743208c568328a19510ca40caa03470345d09349a9808dc23fe080088164d7a8867849f8128011fe86bc46bda1aa40d580dbf070d02a190c84315a1bd68dee46f7a1a980d520d56037c8385c0e0c59c616560e7b446b822dc475410010902a76f03b42251811dc88ef422d022d812540494040b210953b4410010b6c9f1f0ecd027984dcc205a11ae205a0b6c84d24268a279c12dc8a9705cb0adb839f215f0114c86b446b5a35b90d4c06a9035601be41c2e0e0e2ce304004240a315d4e42859a059b016700e7c857c027c89c9c1dbe85141393233ed0cfc8cff4340219400ca40caa032b0327c0d0a0d0703310337839d608a64a9a01e594e5c081642a602b590832041804d3229bc477c1001154e057042120211c09a48a6f11dd153e2c9926e1136f283d510cc14950f2d269c136c09bd44e3496de150c8dae46a78dbe890e09c4c24ae0e6b439c211b84d4c97e20800848142db26a18351e0816464fa329919569a9643280329c0cac061a0338819940ce00696048ba1ce10a58046e12fc2993513dc0736429101110426684b04261040042db215f009f226db0b2609b8d24381a860d4789294102c9a964b1ea1870d9cc269912cc2dfa13ce25ba482a3b3a148e2a1a0a9804310ac30c1f096d04004e7586a1440b41338482a9afe350c868a14dc053005138145024ae26c0535f81ce11cd68e675353011b811fe88fb42cb09a7d08b20e7b433f22a58167c0c1e0329034682c149aed0af826bc0a4a8ece8a99964c862ba1ce11cd68e674296011b84d4c08ff534fa165819f699614328096d81a7e06a40737218d9186e05a502fd0c8f86bb235e90d4c0d56035281be41b2e648211fe85960b1f0e7b82f909a250a780a5b0297014b00e708b6e42be022990d688d6e435301ab00e040e0e0304a303d0bb4180649e0266442788494d13d609ee0513899141cdc873652dc86a510c34073853340399d4bf08d76435301b600a1c897f1336899c130b284aa41ea056142a624e98340255210cac0432066f04d284330981d41ea24ee2a9105b6462ba98d81cd68a2712dc899143528861a039c299344bf026244733a2f9c13ce08661303a83d419f6a4ee0328092952edc35d90d7886a6035481b500db00dbf12dd8a1a82db2315d17cc063e0326018991a74869e4328032a8193e0d27067f884a83b362dfa4bd489b612fa898910a2405140737a1ce11cce8a470237023fd150c8596036f265850d4c05b134e70c5752dc897e01ccea616431f019300c4c869e511b232a8154e085e067f856082db2315d1ffc2607467da19f919fe86500329032a81a7e069a034f018d94bf22faa4c088aa7042f056082db2315d446c21a24653283d5194e04310350897650c6c85ca374308ff42cb061b073dc35d91af486a606ab01be41b2e11bf04d721359097004b942ab073642fa094994b2ca5b612e40973c4b72978608dc1ce20e7084c412bda5a8867da19401a4e0d3f0f7e0b7e8200216d918ae8816511f0871d194c8b7e4653830d90f9c35d90d7886a6035481be40e0a11bf181d0c0712dc81ce1098804d64364a36590d4c06a9036a01b601b7e0a174543214944fb41ce108dc24151ccf0512028a039bd0e708e674262011b8433825a84603813591b2c86a906dfa5408200a9688082a8d4e42782353c369413c10da286d246d321a981a9e06a90364835380df40d5f0980141292b6217a4237e86f9437d21bf10d4c0d4f0356035d80d9206de06c38355c150ca57c4289014501cde87384733a11b8433808fb4813014084d5495d9082c040042a9094d030b2205a08028415442309504094285b1047f8487030b221a21ccf25674353255585b7219201774180616dc86c90703826b909ac8c0e42ef095680e70840144c7010554aac353a16dc897702e421be918dc4636080286a506c301be40e04251c46cb2365d0d520d5606df81c141af40c0e52a0094b40942a541020aa616529f4237c39c4144825a239be08008416040b22a9c4a688512028a039bd0e70a19c1ccf121c0b1ea50a4152c0e67473da1658a19c2d58127e05b10300a23fc175422ba1ccf2511128da1a980d4a06f908df818250e0a86a906cb0504839c4381c181e860948dfa2f380df48d4f07030180516ac62ca4a0686a6070381825237e86fa46fb2353c0d5206d206cd8136409dc84c40e71040145b721a941b3406d1037c81364483891bf027722fec35c084c502e421c15082a86a904bb836584d7415f009f2939a0800840204af8868930dc269a080095480d430816927224060aa64100516dca4af4836022990d688d6a46b5a1ad91adc953403530353c0d520d560356059301b1e0d9a036881b500db00dda038401ae00de006f20370037bc1c1c2498426c82a19181ea49a027722ff80b908b9f05cf019100a4a05b445b5a27d8127e0598457d830ec161e8a1a04672205cd9fc92614934106b0381022991adc86ac07070303d18dc180608008d27434b219400cac0cfb065582059350c0aa712000ece85b721769177c41c8304c185031343ff81ffe0ffb072d81d801e2c07c903e501f601fcc0fe707fb81fe148a607e9522c2123048ac857808018901c08028b6e47ff02b1c187c2442435301b980dd206f9056301721175405da05db81770135486ca46cb2365d0d988d4f0354835581ab40d6706b5836fc1af40dff054321494149c07b150a621448460022c0022823b9d107c120248ac8c3e48ab23f147ef057848a5223e16fd0af647f90b6e522121a980d4a06ae035f01be4124c85c845d502edc0bb809aa46cb21aa41ad6902216dc86c906fd026a90bb82f5a10ac10564874902a0c98636616dc8fff05ef83fbd0af80c9e0836236086038181008028fff02282906c09b2214c440b81080107c241c04cda14b0150c8525032203d7d0c840512120e88ac83f642bec587c296c4efc1005111c2409420aa131426d414500aa4121c115d215810c381a9639d705b645bf212d91a4e86500cd1106c237f0a4e139d240508030ffe029607ba822821118472e105639d61a8543451ceb0ac10698030e05d9830e062585b7241b00b9085dc080a89aa883623f58307062687ff046fc3f142ce8167616d21ffc057c0fc50b6e42570269c471a8bdf11df21810a9ac19c41a7404e24535062582002327c1a4e0816454da3c2866b833a8130c275e09028c5742cd016700eb20edf42b6234194792341e09028c57428e028e81d3c0f3a476b213850ce28672432801948193e067e43450d06068f8168056dc16d916fca35743081d4f8200a2db91ffc0fff056383fec1cb60760078b01f240fb00fe607f383fd80ff087e251c921a980d4a06ae037301ba40df20ac602e422ea80bb40bb7119381fa50af0239c020aa8e511cbc1005158e04b8041f886785f7c211846c6216a16bc2d9e1ffc05910fc50ac7035a01c0008a084e517df040145b723ff8158e22ee435301a940d5c06be036a01b600dcc06e9037c8400c46aa235c51a9212e8082a884611b003fec1cb60760078b01f240fb00fe607fb03fdc0b908ac605d501768176e07e25193821690fd2857802c883ff846b021e61dcf0b6e48dfa15f00be08bbe1ffc0fff07f7846fc3fc41451118416d944802dfa1ffc07f208df8fe785b723ff8158e22f408df817211ff60e5b03b003c580f9207ca03ec03f981fce0ff603d8a2ea8179e05da05db02edc13ec0ac603f1214480b22040147ff08c4d124e232703f4a8c941dcea1e411958105528c21eea08028817041f8597822842bd82bb42978543416d918ae85781108888d8447c0b7e430881899192e064c031b234fd0d4286500653833ec194c868a08028926517b810550842083f07ff011411ad686a9035e01bf846000ee74a9f2120115de0af6116007e987ff08bec0aec07e942bc22ba87ff02bbc15ec22ba0fd30ffe042d2237c3dd42db91ffc05f007fba15f020e4303e1ffc0fff06b301ad01aec06c6036b01b780de20deb06fd0381c1c3622dc47fba3fbd193c057c2133040147ff03ffc4558848c115c81fe1179c11bf437d21bf11a9e06ac06af01b901aae10031161a24f8114c8450457b820fc082a855910b522b1150d096f025d214c87ff02f590a2421e405d503b9d430e88c21ffc22b1080182a190a5808a642be07ba854b19f4822821005158e083f04e3889687ff03ffc43c20ffb072d81d801e2c07c903e501f601fcc0fe707fb01fe1440e892703f128a4d0b1c0ffe059502c9c1dcea1c81fb7046209010c5747ff030f817ac8baa1136229b80a24051403d8a1ee91dce896f02310149029e88f46447da120115de0af605b3016580fd28a8647eda15480a120a9602af2141119fe8c1b065504de018f4069e031b230dc62343ff844c80ee74a7a22bd80fd2a1e410ce84808239088a844c08aef114d0ffe1129288440fd28af60453a1260111e04990801825f916d68598430c064582db23ff8446c223e05bf22a5c449008a7457b088c03f4c3ff8111e0f46512121838243887b60c4c864c447118ab030822388693a1a590ca00656067d832ad0d14315d26f06e8a1a74869e4328032a8193e0cff434505b6490e058f543448a97219d0afb0b0b04004200a16d91ffc0416025d012e0107e07b147a32229d15de0af603f4a8844102c8c9f4655a19400cac0d2e034b02df9152e061126e10aa7042f0158119f68cff4328032a8198e06620e5c10968200a2db91ffc092646bf235fd1a9e06a906af01aa01bec05c845db81f890b2221ec0773a145043e42165082b06a10c6d0846045322bbc24380c7a0c2ca1a28200a3ff808a0883f020aa216911bc1eea0a0223ee1ffc05960c360fdb87ff846fd0df48df6437e2353c0d5206ac036901b701afe0d9b06ab8400c379421cc049322ce816760fde42be05b490e52223c22841364438a1142118c1202352c1a8443450401441f81260092c049904bf22a1943788c07114d0fff0607a2bdc0af80fce47f703c380f880faa03f703efd13bc21ac42c702ca809001dc61ffe21a3052f2191541d4061803b8a1fb10a2861b21ffe4352080088164e75a06a844789cf907b8701824b04508237191f90c2a12e40bec09ae50a581b251b2c8a86435301aa40a4c06a5035f036181ad60705049323039421406490943055228530caa0cc5217d435301ad00d9206de04d722a19138e114216dc86f902e4217f042e20a8646dfa852d0d5204b806cb0855426b485a4135c8d964354835ac0e0a0c0e427304508272012e0181ca15532a3083f08a10c574693a34a90ca00ca70334019c40cca06700350812d8200e86364222017d1099c100516dc86a5037c8105509901722148e096f10a58a868563a120836f236fd0d4c06a9035283658396c26ba08d2143a14de138a08008d27469521a590ca00ca7032b019c419f60670065582af9154e081644438138909c284f209b1061c16fd09e7025809a687ff83d7d0a20847e0800843221c318750b6d08b611df0afa16350480447fa231808c82107124d089608a10fff10820f5f884801460114e964c083c035ad124c86a9023101af024046fbcdfbc111456d4265827841aa46bfc14b8192c09264dc70b6a86538ca68200a236c2024114211b610560962054c106f0fff0f7d81dc5129c20e6457782bdc1f9c8fbf507a84870f6bc1930183e189a1a9e0d6a08a105b6464fa32ad0ca00656067d81a580ac28560454b82a985bf41005092c04460e0608fb902788201091810030e55a834c419e1cb305b723ffc0c108c0f42f9017381f7e85c845d50817417dc1e860df29fa44353010d08354826020e483321adc621e1ffe20a40453a35a91ad68d4f03548367c0e1c06f2105d01e8534e88b6e42ed018080b9085d039df040045b7228fc13ce095e0f63a19b119b4865003290327c0ce408164443813890be4060948ce017680b908a4f1040946a87ff87411111e07a14f63a17d00cd8866e4328032a81a7e069e23370fff0848223e811ee06a5435301b040de20e07070b0386c2ce20a4f063d0820409349b770e8221e850be41ec74322a306cdd542d1c597c2b1c40bc9f654848210d80d4a86a846aba1a980d5206ac06b301ad00dbc0e07070d835fc0df809264801881a4112c114a0a98158608a49a7445b723ffc0bb405c845cf01ee10a2c052c0a94954f902d9f6584f382578e7d44241086c06a54353035980d680e0708018303d08a48ac705f7089682002211808041fec101187d952120902005b723ffc158e1090421b01a951a9c86a847dfa1a981a9e06a906b301ad01bf40e07036901ba81b9e0ac6080181821181e919c02e7017210bb80452444b251a4138c0fce44ef073ed0f5089e62a910fff024607e901f7ea011484821a950d4c06c107038400c39568c0f447b817c83a080a4f0643049a8200a2db91ffe0ac70ffc21a980d4a06e6037487fcd082a8ac608018111808c20a4f08fca432c181e85ce02e422edc24381cfb02bb0fce835a0381c114e9d0442f91e6a8200a1a94082a90030223018213608229e0b6c8b6e47ff817e03f3689270fd207f1c3d8e1f1f0ee181e850f50888f029302fec17fe05c847e7217d83fa41ddf05bf2349d0ca00cfb3db10b6e47ff830180ba01cef46cfa1ee11a9e0516052b836f8543412050b6c8b6e47ff819b10ca006590663819d01a4e09174fd6817210b920b7e426107ec01f9c8bff03d4227980a52089713af044c0557811b0427c3ffc17f60bfa03d423f3913cc04c0044d014a44ebc10050df286fc435301ab00d680d57020aa42408cec3ffc3e56866c466d233790ca00652032b0331c19be0674069381a600ce406800fae81e85147e09e704af07df11bec86fc435481ab01afe0d5704932400c21201f612c99048142db22db91ffe1f6905bf2172417ce05c844df2138917f404d8422203f390980089a04eba14a448bc2ea809841f654fa59090883581af837909003053b829e8146c0516361f040142db22db9136c1f1d04d787ccc0b9085c902fb02df909841f4b020aa42403e3c888e025e1f0687ff835390d5086aa46a781aa41aac06c8036c835fc1b56092644fb03efd15561cfb02eca3f390c340bff03dc213300a2c052c0a190fff05fd82fe80f508fce44f301300113413aa0b6c8fff0f6381e853e261f1d0ee182df91a4e8650067d87b6d13cc54fe3e2c1006080286f9437e21a980d5806b406ab810552120088e114f0fff0ecd013080f508bff07e723efd155e1da3432801a601a7e1efe0bb306b446b521a981a9e06be06cf86f2114f413a218ae8c7a061b06368200216d91ffe1e0f0f62a1480116c09460477a32fd0cc0866243280194819540c9f033b0349c0cf2066e067f87b1c0f429ed70f68a7808102c88460f640770c16fc9d9a03d422ffc1f9c9cfb1f7f040047ff82bbc15ee0fce4d9e8fbf820027b383c04205a0b6c88460f64079e416fc84b239a51eb5080309e704af09a68200210050b6c8fff0e8a076043bec07a14f140790c3cd28846020107aa016fc9e79437ca37d90df886a6035481ab00d680d7f06ab82499082a8947044704528200216d918ae8ffe07ff812c8134c84d14537814c414ce042402128213811dc8cbf4330219850cc4865003290329c19540cc70667819d81a7e0cb7033c8341c0d200688067f8401d093c84fa0222813f9184e05ca05cb83098157e063642d002d3c0af22b6e08028b6e45d5017210bec1e6b435301a940d7c041544932400c111c09473acf0e0708018c0f8200216d916dc9e5205bf22ea83c04081646532329c0cca1007449b024990d7c8d7f435301aa41c0e0df602e42400c0bec303e096409a6429c0299c080086110313234e91a76865003290327c0cf20816422e05008200a16d91ffe1e180f1282df909641dc344d321be51bec89e6035301aa40f5086b406bf82ffc124c8fce44a381149111c0fbf420aa15e0108c74aa09028d2a4ef11df08240a16d90d508d57435481ab01afe06fc04932770c126c0b7e4d86091787ff876680f508bff07e7278453b883efe1ffe1db61f7f0fff0493812943a2807a14447876043af29d750ee80fbf82510235847742ebc312c12c408b809a645378299c11de8cbf4330219400ca40676033c9cd28336219b93a2a8650065501170e70c10011a4e8d2a434b21940194e0656065f8199419561007440b2128808b823be3a988ca70251187085b723ffc175404c20ecd0172109a287a842fb012b839de8d9f46a781c1020066b8208008fff0edda10083a2a1dc30e900134913cc07a845ff83f390af075b616dc8fff02e4812c80b9089a645fd827983d442db93b0c1db602e421724ecc410011ffe1da343280327c198e08164803a117039d084a202bc023bd1f9c866245ff832a80f50866e3b350fff0336033ec3b3407a845ff83f390af00aa60ac109e6026084d28200216d91ffe1d2a45bf215e01a4e869647e7219400cac0bff0336032ac0f50881644f3012c44d343ffc17540bfa0e95215e07e7410011ffe0aef057b83f391f7e9d6d0e741d728801875d43ad41d660c1106f9435301ad0229474a9102c8aa6064fa41e42b046a1919f69d0e19ff0fff07dfa758c181e8e0e4356035b8229410010b6c8b6e42f9017380b908baa05db874d508041d150ea2229bc0a701d4c05bf2184409640a97031322e6d1a7686521a5f0d27469521940194e0cbf0332823b908d4401e080085b64e7d213490964042505bf2349d1a5486500653832fc0cca08ee4251100787ff874a90af00fce4563811490d6886a6037301ba4158c15da080085b64e7402059193e8cab43280195819f60696367505b647ff8130809800b7e43d42349d17fe065007e7233ece7dc73402004279c12bc1cee44d3219b10cdc865006550331c0cc472e6082a86a5435301ac421d428fce7e4226c4ebc3ffc0884088f03d0a28fc13ce095e0c3389a684af04e282bc1a8684d3216d90cd88cda4328019481a4e0d2f05bf21844152e2e6e0a4c13a2147e09e704af1cdd8200221780862205a08b8054c02b0a33ed19fe865006550331c0cc41007425108ef8200226990cd88cda432801948193e0676033c8205908b804fa13f7041c08a5066c43372194019540c9f066381988e5d4315d147e09e704af026990cd88cda4328019480cec0d3f033c813e80c6c8c1f09fd08164803a11a8094423ba0802886a043704158703a6e8083941a951aae86a60356038580df859c61ffe0c3e0e4821678125e04990e4f8229d1ad686a9035e0435424043ffc10b604380797a3efd168e07ec454b02c9c0c24121c0cef86c65157e858a15ff0fff0563871e10d4c06a5037301ba41bce109005630623c1e5e90720e2a059b9377c84960453a35ad0d520b5a45ada1bf80bfc51a60d6806e206ef8381c1c3608a647ff8216c08700436084823cbd376e0d57435601bf0149e1b7703d0a28fc13ce095e04d3219b119b486500329019d80cf204fa04fda13f908b20c1b0309016203f641458c34c1458146c6ce2389e8eb737f11c4d0df79c0b8de1a1794755c1005158e1c234457022bc123e0ebf040d024680e9c9bda428b013f011fc9bc346bb235dd0d7884ce03530353c0d520d9a06b3836381b3e0d6b06df837b80e0a0b6b4a94a29d814ae04da022923218112c89ce4d9b84be8200a6fbc37f01c0b451d814781ece8516054321b791b7e86e0435301aa41aac06a5035e01ad8212008a74240223fd107c08de082b1bf7421c042410d4a86a8435301aa41bd60d7f05b522dad37fc848c211b09264df42128014f40516051b1b96859d1ba98c4786f18dfa41264df4c6fa114ee0a7a028b028d8d89c1460373a0b6a459d818e4378c6fa224c45212373a0b6a45b5a6f8821201078379106a5435421a980d5206de06bf82499094054a6080288ae0457811601d348518047f235dd0d788d4f0354836b81bdc0b6b432201904282428ec0a3c2a1a311e164c124d1b9d05a30b6b821c196e8200a22b80e928519021c04a0424041af10d520dee0382908c836f26e6c37042db9158e11700aa10b6e456382dad0dec8d4f06e301bc0161c858645d305508dd40c578dce8b6b8336219b90ca00caa069f81a780c6c8c970c4d06a60352909087ff07ba86f5a37bd0d4c0d56035281ad82120229a1ffc1b38442d823e80f748c6f0dc6a10d039c442446f5c1ce1212086a546a721aa11aae86a606a781aa40d580deb07038386c0dc806ea06bf8373c0df8109903c823ffc36e01ee216dc8bee0322a303d0c128b9e02ed05c885b522dad0b48059e0db522efc845c6d380f72040042db26d5d09540956077b03c1c1dfc84d14336219b90ca00caa069f81a7818f4059123370f6b47b303dbc1ece105b03db215e00b220552284f0f7b07cda416c0b426c02147e09e704af026990cd88cda43280194819be0672026c09be85b7217704cd41585350c054c102d0561454b8b7e87b39b1385b7217d80c1285d0139d084f4d81066c8d0e86a585fd85c88200a2b1c114c86b446b5a35b90d4c06a9035601a940d5c0d8f037301ba40dfc0e0e020aa2169158c146945ff82fe84cbc1848152c19df031221609117c627a1ffc1b0f47fba547c3a0c3ff80f748f77361510081a55121c34f31b080e71093f124d1aec447b03ffc36021ee21adc86ac1c1d06500cb31aed2183040042db215100a8a054603e823e79164e05780845055e85558b7e832d2194064fc19b119b4865003290337c0ce44302127e45ba35b6858e0d6e83ffc8704120509621a9c42190221809a289174c37866c85b7218212352182621829a1135890fff0d3da38a81dec0f07078721e201dd687784d682179477f441a90d4c06be0493224d834221ac442cb03bf90f048612054b19e88200a2db933de88a6435a235a91ad686b646b721a981a9e06a906ab01ab01b0c0d8f06cd01b440e0406b806cf81af01bde0e0e0250a11f916d68b56064301684181e846842ed01805102e083e02108266809d004d909dd04b102a6010c809a29a19106f0652195f0c9f4c879a8d820026a10350c1a8d040b215300864158618ae8c9f465321940194e0d3a03509a7d842f82a9c2b04315d19f68cff4328032a81a7e069e031b2325c312c3ffc34e41ee20800857802a9058f530d6158217dc18261b0c128634488bbf083521a980d4a06ae035f01be4124c99f0049b069910f3085e50fc1048142db269350bca0bc602f003c7d1e6c0e2f03a401e440f2c0f260795a2df9152c0d27469521940194e068c03328678048bc10050b6c8b6e4563841c833de86084304a11f0114c85f205f702fac1eb68f9b07e301e511ad48f3e42e422f1c0bc20d4f051f8279c12bc05de05dd82df91ab60d8e06e3021681a4e897a054f810550ca00422433881108271468707b5c2da91bd686a6035f036180942249a0d4c37ae34186862106e89a64b790caf845321ad91aac0def07b7216580b422dae0b5408a64250a1ad10d4c361a0afc0a960cfda1a980d7c0d860493224d80f720f660cff83d7833f867ca0c240f6f038e19e882d504a18200a1ad01ade0d760453a6764311011fa33e4861233d107ac0c4107ae82cb041c8114c8609464301ad923c02dae0888245e080084814c7a8677c33c009174455011582c0c2cfccb841a311a3486500329034fc1a7663be33ae88a60e6919150cb706595177e0bc602f0067350a2c05190f210c9728fb19644c2719ca835306a58200a12050b6c8ac70a9f01cc80e720e76039f01d001d0c0710073da2df9152c0d27434a234a90d2c865003290329c0cac068c065f019940d420cab0cca21a980d4a06be037301ba40df209264563024d8122e8b3f0cb8039bd323e04154cca839e930d085aa0382a2bad0d52042c06cb04d682a919888200a2db91aec06c90703823ed09ac89ae4304a10840ba410260e7104004200a120518ae86a5035f02499126c0917459f865c01cde991f020aa2118102c88bb02c1230fc183c0622031b2169411b449a60c24045e0b050a3b028f03e680e748792428c82a190dbc94921b7f196304530e6b828c86138311e0732039c839d80e7c07400388039ed152c194c090e058f41cf4994e0e71055a421601c1520fc135a0a721896324e18b7124d0481429b029980a2407384737a649c124c89360296062dc1cf4963d467da19f90ca00652066383338122e8b3f0c97a1a980d4a06f90968a46fc1b7e907e28250d76036f023ed150c84590523824ad08881cda0d7c8d7f435301aa40d9206a806fb046fca094231c097408fb46bb235e90d4c0d56037c8365c237e26ba099c05e5051386431152c08a61cf706500326034e8312c22980e640739039d039d80e7c0740074381c402d788e7b490e0616c315e8416021902afd0aa20738428b06360316e623a0d7c249a198e86664328019581a7406a20c55919b82db263911a748d3b4328019481a4e0caf05bf2259841bc16d918ae91950c55818d930c206a1441ba329c12cc0d2a16fd0d3a0c4d040145b722b1c316e0926435f235f91afe86c043530353c0d520d5606fd0381c1c360d5e037501aa01bec06e8020aa2b1830d0885a4575a51a50bbc0b5f030101721173c05250c8b052c02d5012851b0c86a6036f037aca95414b0968c1001313c08164c2ca1930183c189a080086120c51018990c9818590c309865869da62790ca40caf30c90400469d21a790ca00caa064f833fcc48410010cd88cde432801958193e06800c2d8816828c953e849321af90d4c0d6f06bb011a047dc20f823441230091c1853428b0229839c44870b1ec3ffc0f220796077583c980f300f2f4795216580f28857802a9120d890622df919f686501a4f0ca70332891783280cc7866f2195834044870b1f41530870c2b3c2c143ffc3dc441445b7413892f22336a102c84320258822f841bc32b9195e86500329034fc1a76466e10be0aaa157f0c9f465321940194e0d3a0350919b8b39a1658165c0c9e0c26a2298743c2b1c2dcc88a6039a01ce41cec073c439f01d001d0c0e7b454b060682cee86a6035281b500db00db7037301ba40df207080563060cd0bfc2bba08028a4f05a3016d11bdc8def437c21aa41aac06ac035e01bf80e0c06e1047da5ee0150c846102310105513ec146945ff829792dda2bae08028ac705af816a42fba86f9437d237d91bee86fc43530353c0d520d560356035d80dbc0dfa07038386c1abc06d9036e01ba80e120dcf06d58355c11f68ac60230824b808c41172420aa39bd13ec0612028905bc50bf00bff05fd015d010b48a5e461d825fc28c20e6b42f285f8c2f2006094bb00bd782aa018700bb28624434c2194069d4100516dc972c0bdc039ad0bca0a270bdea1a980d4a06ae06cd0293c2f6a0a8646dfa1aa40d7808fb422c8125808c20462020aa39bd0c24173d03042303d0b9c179045d505c886bb01b7811f6892e0bda917285b7246fc828c1a98364c100516dc8e6b42f28289c2f1417a245fd0172117d6060945cf019151c36870e43530353c0d4a0d772f190b6e456381821181e85ce02e422ea82f2008fb46bb235e90d4c0d56037301ba41bfc0ac628d306520ce504590231039bd0c245de611f68461082b040145b72205c2ebc86a606bb0386c11f684620bb081821181e85ce02e421770176e177010b50c7a05f701cd9147e095e09bc01401233691f10cf30ac706af2357d0d608d4f0354835581b540dce06dd037581b6c070a04fb02b18b78c51b85b742db90c0451aa16dc8ac70357036680dcc06e9056305d2411f68d7746a78359c0d84070e024d2112917dc06094607a191517f4410e16dc8459024b011881cde86120b9e81821181e85ce02e422edc2bb42db917fe0bfa02ba013681cdc85c8442d2279817d6097f0304a2e780c8a8e1f46ab01b40b7cc100516dc8ac70703a1c110e0a870643530353c0d520d56035281ab81b3406d4036c036dc0dcc06e903840367c0d780d96037002b1811f68a4f022c8125808c2046208b9210551cde89f60309014482dd20e6b42f285bc517fe0bfa02ba013681cdc85c8442d2279817d6097f04e781cd9147e095e0280213410cf2865219b516ef452b8738852f215d9080285580216030ec50dc46fc09ac9412260316d60b65a381d0e0a8706435301aa41aac0de7035e01b801bde08fb4497845c924fe16d20df286fa43530353c1aec06de0b3ba1bd011f68b5e464b11728b4f25ac82d7888a74a3fa1258093006a6047da379c0d788b5e4354832581b7e2a1a0e680739073b01cf10e7c07400743039ed1cf496261cd711bf03042192416bc8de7437a237a90d4c0d4f0356035d80d9206de06a7036ec11f684d64a09045c913b6297a114c0734039c839d80e78873e03a003a181cf68e7a42bc01548152c11bb0735a46fc0c109677435301a941b6e1684047da1af10d520dee21f7092f02da237b90df086a90356036580dc204d64a09045c913b6064a14bd0d7606f5823ed125e16d21ffe08a61cff119c0304a46f0304441e0124c8fff0453235ad2cbc86a9035e03efd11fe84804b2a823181f9c87ec42c896268200a1ad11ad686a6035481a940d780415423084808200a2b1c10ae08a6435a21a980dcc06e905630aeb87ff812302c74893e049f811b8114c86b646ab01b801bde100305432522c3dc42a580af005520abd0bfa0ab50ffe07ff841e02c460ffb078b01f240fb00fe607fb03fdc0ff0879a497d81fa528f8858e02cb03f6d0fc48552054b015e08ddc56d5193c106a4a3e21658165c06a606c30363c1b3406d1036a01b601b8e06e6037481be40e0407080a8f82b1c158c15fd0b01822990d6c8d6e46ab01ab01bde0e0e084585b48839022990c1286b64abf235583704100516dc95dd4839012800b540b560453235a91ad686b646a781aa41aac06b8035e01b8011f68a86496882938190e09f6023421364181e881702ed030ec0c028a1a04cd04ee8200a2db9114c84a146b5235ad0d6c8d6e453b014b01a9e06a906ab01ab013ee06b806d701af00dc00def0707023ed0b688c860854a1904181e8aeb45fd015690b90881702e80281c23441af10d520dbf06f701c14215216d21ffe0fee07f781fe40e52075c078701f101f5407ee0797a41ac158e06a50357036181b1e06d4036c01b980dd20de7037c81c20158c10030453235a91ad68d6e46a781aa40d58070e035e01bc80dfc0e170707023ed11fe858e0abe018250c1091bc0200a2db917d605c842ef02eec10b4041542320b2f82500321c54343ffc177e119c07dfa100516dc8b2f423201194160e0584020aa27d82ace04a1453b019150b9c05c842ee02edc42d43ffc0940156145ab855610aa43f3a16dc85ac4a34a17680ae80bff061d821691434265e16dc8fff032482d5c181e8fce42e7015e021ea46ee158e08964aa582938543429d817dc19160d2c2dfa08008cfb4340219400cac0c9f066f0205910be04c009a50ffe07ff8133829e889360246054cc1fde07f844532400ca4a454a1127c093f045321ad91aac06e006f78400c0b688644150d106a435301be42006147c42c7016582a3a951e4839109988df92d0862ba3ff81ff60e5b03b003c580f9207d807f303fd81fee0fdb43f124bec25a08a9603f4a2efc0aa405780a2d215790b4a0cfb433f233fd243886500329032a814dc0cc7069f834680d3c1096431b22cfc183c0aff42c48c4688390534828ea14e247ff0400c28f8858e0a7203c580fb00ff703f124cf8292e85520fd31099099f147b87ff03ffc1fde07f8483c0249928fe86a608018525028ba88a746cba12581aac0d7a11f70ffe07ff8400c29980fef0a4a87f887ff02b1c29320f1603ec03fdc20f00926445321ad11ad48d6b435b21a981a9e06a906ab01a940d7206e6037481b080d780d96037f037bc158c148449a123ff80b1c0b2e023c81f89292e855102a901fa529440aeb45af8293c24d4100516dc8446020aa15d910ac05da04d5217405eb4327821325256291c8c9e045321ad11ad686a6035481be41b2c51761ffc0ff6083c148a832205b484932400c114c86b646ab037bca4141201125e2dae28b485a42307121c0abd06b406bb123983260636894088ff864f046fc24220609488121a988d441be51bec86a6035481ad01aec0d7f24750bfa02e422fac0c128b9e0c8b0b6e4304215d9181e85ce05db8bd7830421738607c2378131c286e0ca00d3a0c4911bf026b240f04d74100108028ffe07ff83fec0ffc0e5b039701d800ec20f1703e481f280fb20fe607f383fdc0ff0879a4a0522a5c0a980a9607eda5098102c88460a1883b9d0a320596045321ad11ad686a6035481a940d7804154232048088c58dee82db2145011ae1269430e02df90d28911e1a570514042f048702b0416d90ca286544655a19481954065603470345c0d2c0afa05bf2187058bc1ad11ad686a6035481a940df20d960200a2db909ac89ae44c7826380b908977082b040042db23ff8279e0ee7428a04f7d178c05e005bf2349d0d288d2a4695a1a590ca006520653832a80cac0cbf0347019941a2e0cab09f404259128c13ea040b210c408b423be10bc08d711dd0400446b012880b1888eb447722be91174085e102d040042db24870157e885e021882059193e8ca64655a1940194e0656069d01a840d2c46c2080285b645b72315d1ffc05190972215e00fd292fb099f211a40f74927e446f02efc273e0926435f235fd0d4c06a9035a01b240dac06a806fb0229d082a883e041f826a90a1405dc02e421724173c050503d8a144818f41269461b818700c6c8b7e4350a329c6954100516dc8c5747ff02b1c26de86a6035a01b240dbc0700070d8229d09300446044781264082a8f4646aba1ab00df81003054322858135484ae02e8031e80b908bef05d50191518361378031b2325c186e1193188d05b6469fa1a850ca00ca70697034a816fc8be71737040145b722b1c0d4a06d4036c01b980dd206f9020aa2299158c04460230835a91ad68d4f03548356c0d8406bc06cb0120126a609aa49a721740176c172216dc89a702ee01089173e172216dc89aa42e8012e80b9089f602ed02edc0a188aea453b02d7c24d4100524fc04d6442b0471845321ad11ad686b6498e81a980d520d56093f01af81b6e06bc06cb01b801bde09264801823fd11f684d64230845c9125e101e02da216a452f41005088c0496020aa23ed0d4a86a61aed0401435a235ad0d6c86a60354835580d4a06ae035f036dc0df206bc06cb01b801bde09264801823fd11f6892f0230845c90b688415464b04c01131c04c514bd0b6e44d5221690ba00bb70b910b6e4563816a8114c86b4435b21a981aac06e6037481c080dc00def05630400c15d68aee42da22eec18dc064403002296c54343ff82552848c096fa11b83dd43ff825a08bbf02af248710a2407ba43d8a14b0114c86b646ab01b8020060525150d0401456384afd0d4c0d66035a035bc1aec06c90453a23fd11f689ae441f022590b2c096f08d1040145b721a940df208a646b5235ad1a9e06a9035c01af01b2c08ff447da26b909ac859602108105508d084c804bb05c887ff04a95177e127e0f7505b6462ba3ff80abc8cfb433f248710ca006520537029980a240689068d8349c1a7e0d4703d8a4a1d08d20b1b42c6230dc0c380620057d218d916fc8b3e05f30c7f883521a980d7c09264231023ed20281af2150c8c9616bd127c083592688200a2db911bc106a435301a940d7c06f9020aa2499088c08a746b5a1aa41b2c09ae426b225dc131e172224be2c6e0d7c1250449321184088c08fb4453a1af10d5235ae0b6c868e491221948178c05e0034a0b7e88ce892687ff0494d13de04f90f350ffe03a1213e0735c10050d4a06be020aa2499131c04d646cb2365d0d520d5606b5835e891cc381d0e0a8e0e435301aa40d5806be035e035b8124c914311f71224090e02c6d0abc88d602a602a580b6c8c57490e0158124480b1b458ba11b00c180afa4433a1a250ca0196a1a36868e4328019481a7406a008cda1930312c16d918ae8cfb467fa194019540d27069f81a7823368c5a235f0608432482d7920d6379e240a1e42080085b642af22af90bc80432042f90cf82f284809152c3dba0b6c8c5748dda1579182c0c17067fa189119541a7a114e86b446b521a981a9e06be0361012684934194869dc18445bf42b6d0abc8d074329067e845321ad10d4c0de706370b5e87ff8464023b0912f1f570deb4848892686ab0def85b5237b91bde86a906ab01af00d6c451216dc8fff089783fb80ff20f0e078783ea81f7e857802a901644237611820797a41a90d4c06f908df818250c1085f805732226c23521ea216dc8bce02f485c888bc0b6e82db21794144e055e467da33fd0ca00caa0693834fc0d3c119b4326018950c4c861c03070b7e828b077a85fd91a0828c8467d207804d646cb21aa4190c0dee0b690beb0b910519080a89ae822308a788ba0b6e82db2315d232a0636460b0305c3124325c186e189616368d3a43280d1b8200216d90a8845b61a9e0e060c0306a90d7906b4435b21a981aac06be06f782499168c16d20b6c86854343219400ca40cfb034a015790bc00bc616fd0beb02e422ee80c8018a60bd005e60b91047c04970a8682e882e7c304c43585b543ffc0a94116508a7a3c3d22840f06454b0eff8200a2db91ffe054907d5a1f39152c07d142cb02da91bd686f646f7a1a981a9e0d56035f01bc00d6c09264453a125889b43ffc226a855207dfa45081dfc07e007e303eed15360a9a21a70480424b08a782cb02da91bd686f643530353c0d7c0dda03780249915f608c602d105868888217e01ffe112f07dfa2a58897441ac8834100109028fff07f701fe41e1c0fbf42a60164422321066449b81130102c8651432a219481954068e068b82be82c641a191a1c86520653819440d140694068f02be886fc2db91ffe0c0f430422efc0b9c1108087010fa888121a980d7c092645a310d78328067186f5832182da41be51bec86a60354837ac211a16d21ffe0fee03fc83c3820d8040042db22db91ffe05c847dfa2ea8179c0578054b8153016fc8f2f4693a1a590ca00656067d832ac0ac0885f102d05911f7f040042db22c5d0b18861c023602df90a9c205a0b6890171bdf05160f710a5a0f71040042db22ab80aac081645bf232ad0cac1a5a1c0e8e0e435301ab00d4a06be06b704240124c8499114f1078124d04d809bd10904352a35390d5086a606a781aa40dbc0e0605b7216d116d488fa063704235190c06440304a303d150c85da052d860185b72249918dc0c86032201825181e85da0300a296c150c88f6094304c2102d048147c701fc048bc2db917be05f0181f048147ff01f241fcc245e1c0e86a60d7d0401421a010d820ac35fc826c2dad190c182619f6867e4328019480d0a0d07056fa15a90bf041ce0d2886520d0d04b0137d06a91b2d048147bd03e9c48bc1a150ca033ee20d61afa0aa415c21956205a102c8656195705f2181f0e0e4356035b8453412050e72073e122f06f9435301ad04534126449342a5c154c419215cc856415cf048142db24178122e8fdf03fa0b7e82db21f181f2c2dfa16dc905642ad22fe8176e1822158e0ac605b722bad20980609430422fac17f41722168c249a16dc85aa04932293c168c05764301017680c8a8b9e0b91048147cb83fa848bc12050f8007e5122f040145b721a940df2102e020aa20fc12ee08a742e4235b90bbc06ac0707060885b721320114c85c846b7217480d580e0e0c13040145b722638131e041542e42355d0d581bf2080284c5020aa22990d4a86a60d6906e046ab01ad8453436590d520d6b114d088e082b04004240a3ff80f9207d807f302059122e8ca6465386658240a3ffc0f8807ee122f0ffe07ff8326c19341fe2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20237 24332 == pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| neg 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20237 24332 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 43] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.upC 18 1 [22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 32] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [57, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 3 0 0 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 38 0 2 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 1 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.bitC 0 1 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 10 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩, ⟨(m.bitC 2 1 0 (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.bitC 2 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 2 1 3 (by decide)), (m.bitC 3 1 0 (by decide))⟩, ⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 12 1 3 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 2 (by decide)), (m.bitC 14 1 3 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 5 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 22 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩, ⟨(m.bitC 26 1 2 (by decide)), ⟨(m.bitC 26 1 3 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 38 1 2 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 4 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 1 (by decide))⟩⟩, ⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 51 1 3 (by decide)), (m.bitC 51 1 5 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 58 1 3 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 2 (by decide)), (m.bitC 61 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩, ⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩, ⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩, ⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| neg 126)) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) (b125 : f 125 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 54, 65, 77, 87, 121, 142, 155, 193, 200, 214, 251, 253] := by
    by_contra hno
    have : (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b43 b60 b71 b77 b96 b100 b107 b125 b126
