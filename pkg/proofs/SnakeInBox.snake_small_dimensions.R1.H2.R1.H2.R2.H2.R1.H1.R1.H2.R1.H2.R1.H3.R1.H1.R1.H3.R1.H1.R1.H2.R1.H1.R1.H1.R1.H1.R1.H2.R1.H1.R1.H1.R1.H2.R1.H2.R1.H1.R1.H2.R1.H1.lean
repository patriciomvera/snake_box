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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 118482109776547054372307076)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269071143044) (leaf 25840603750407)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128105521160329) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 131404458746027) (leaf 131404458746023))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 136617030286625992909299906)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992417901101244610)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 44535120453701) (leaf 57729259986953)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140421)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365))))) (.fork (.fork (.fork (leaf 59928820162573) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131406606491847) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 1712209))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896928613806145684))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 65427317907539)) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538582686))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 123709890961617) (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136905372803241) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 132507192074449)))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238745) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 2072701) (leaf 70926889607261))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4309253) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227377))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))))) (.fork (.fork (.fork (.fork (leaf 4505991) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4555199))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4538847) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4588009)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4522487) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 98967723868206) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165105b585aac1076380118b4c34942c2921698600878d47f520b2b0b35825ac3ed616eb064d879443fe21df10bac85f042d220b4d0fb4822c27f530c010bb6834ac19f616510ab5875ac3e560cab0475827ac2d361ff10ef885d6416b20b4d061083504116208990b7482272655317ff1a5487f745f920aee9a54c2db43d4617ff05ea877cc17e6270904298294c2eca166505228322c3b161e4b0fe5878ac18de3c29065887634131a1ec304e18208c2bea0b630bf685f342cfa1fe29e14cab0416560beb0b24828c43be230299280827aa405316151fe4c5a4c2f592fc993e48eb04459127c9860085db42f622ac10595834ac17d60cfb06a08592416221e510eb5832ac2d36175905ac87ba43e32089c9964cfd243b1922c985f5885242c920c310588877c451931e5104f5832ac3ad53f4985b682e2c49120a530b1e820f4129617ec91a4cdcc42c913d498bff8e5243ef20cf905674e5262ffe0a17047c8759a42930c01069582fac1a8216490b8c82d642d361e9b065585aac3ad615eb19c44e1263c0e0d070b8382cac195609ab05f5827ac2ed62b898b248ce2670a21df091c4c92244e121d8d05ea85ac4132a169505b687a8c4e1208351244876343d1a09b104c1857d43cc20c8b042982b4a49131d8b05c58214c14a615cb04158ecc413260d229384c2db43d461df30ff98214c2aa61e4b0fe582f2c766215a31f584c42611060c930bd68eb043cf536099a048213a4c13080105b682f542faa093d053087e847cc13409869e8a0242d2a176e9404c2db43d463bb105ea85a0c3d061ff31df8c248c57e3155305e54cfc63ca2096b0ab582cac3e560beb050d82b242c9131f185298772a43e30c430bf64fbc63b6a0bd50f058294c17e53af18b28825ac16561e7b1e78c5d8c2f592cf18fff884c446e23e910eaf4a3c63af631210b24483c62d561f7a9fb8c55b42ef61f7b065585aac13d60b6b122848dc62eda1fff1f4885dfc19fe170f0f878557c3fbe08f5052a83134776228310fa78ab0416560cfb1fd88320c110608fd0b3a87644656208ae9fd8c5db42e7a0cbd044e49ec647a2176c9dd8c2db41a7a1e4505ea877cc3fe608530aa98792c3f960bcb10d8cecc47d630993069182c8c13863ab185c185fb255630b45057b4cac63bfa20b09158c33147e62278105ac85a6c195616130bbd825b241631d7d044e4fcc6198a35010bac4dcc616221e509398c97442ed93b3185b687a8c6a620b630b4187a0c124535318f4987b0c1a4539318ec68572c626308530ec5484c610020b6d048a8db426c631f2b0b038300a74630cab04f54a8c612d60b6b059585aac17d61f7b0b248e0c62c5a096c9418c2db41a160b0b04298294c3be6094b05ea8af46107a33d18b1e85fb247a31d7d044e8577410260ca292e8c22f4167a089c94e8c27c42e92161490e8c31743f3a0c829768cb5842ad936d18fff82a5469a23e510f878a1442c1e16950ffb4d3461802176d0fff832543abe0b9f0b4a8317c169a156d0ebd82dec3ef60b2b0f9585aac17d6087b05b5859243ca20b4916c84f9463ffe3591052a87f7c50a217f7041f858fc3bbe1d950aca8e58248a308091c28c2d243ca1285185a6855b43af60b7b059587cac17d615bb043d859243bea163116c8c28b4161935919088823f43ffe3e910fef85a545d213e919d608b0425d230801060487ffc2efe0cff0b8787f7c132a0c4d19888b3043d9209910b408314c12a62f1185298554c17161e8b0afa8263266230b0b0b858294c3ca60c5305458252c2f1615f51fb0484462eda1fff0f818220c3fba0b9d11088838457c12211940882cac58230beb0b24858b47ac138118429831ca50231d7b1808c584c12d92011867d85bec16560cab0ebd8ef866c42096c95f0c7ffc2efe0cff0b8789b046bc3080105b685db43ffe089d0fef855742e7a08f50f4a826542fda1f4f0f2582d2c10a60b530ef98754c106a30e18fd085a0241c30c4d0fef4fd8610020b6d0f4682634138609b10bf682e542d013d6184b68b5867a021f7a9ab0c2d1411dd25618ad2823ba72c3080105b685d5416aa3e618b408b9862fda36618ea982d4c16953a618f0385c1c165609ab069582fac2ed621210b24833243ca1306191e08592240c308d905ec4fe8642420d2b0b95822ac16561f2b065582f6c2c0e2da18bb6825b42ada15f10bb18d8842c260913064187c0c2c2a0add0ed28300a6543176d0b2485d8c2c260913064187c0c15ba0c030ed2858542de20c289b90c28642d012721860485c7c10fe1e889990c5db43f7a087d0f814b486181217ff064f859fc3d1129218f038c48616560bea9090c300412c20b6106a04d8863fd636409310c75b47443161306414a8863be60bf304298294c1a161e0b0fda82ad411fa39c09810c252c14a60b0a9fe0c21a42fb12fc1865585a6a6f830c090af78797c3d112bc186858cf0610a61df291e0ceb0417d53dc1852a821d25b831d530b404d7062d020b530ea94e70614fa1f0294e0c5c1c1356176b0b284fb0618120ce705f387a224d830cfb1d60c2cac5583096b0b284cb06199216489160c7a542caa24c09660c59d4126a1e749260c302416da2f410f4487efc12fe17ec97a0c2db4163e169f0bf64ed062eda2d41056a857f43dba088296a0c78d42c6a176d0eba8990462830c830441875f42bfa089c9b20c58b42c9126418bb682ab42c921f250b1682dd414060add06898e1062f3a089c9420c30243d3e157f0f444fe061812081f069f87a224f030c010bb6834ac19f62e8106a087f043dd21e51044e85dac17ba09ab0b838220a5d03176d044c85944113a176b052e826ac2e0e0c829640c30042eda17190f8c83504113a20818f55826ac13f52f018600834641a823b018b28834ac1656096a9180c20ec7a0316ab1680c2dac2ca135018b4d8940619561d6b0b284a4062e220d409880c2004181217ff064f8237c2cfe3a018b4087a24640316531100c794c1a653c01860487ffc123e0bbf0f444e0062ffe1fff0ec98564c11fd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ff0f7f823fc159e3be9065f89f14171a0b4d0edf828fc591b0a550b4a823d47761388d9ada85e4c558227c505a685d341656161b0f8d8566c18b6095b046d878ec16760cbb067d8281c110e3f150f1a858d46fea380d0b2882dac2ed616ab04d587dec2e0e3a2104b64e03653821651064182dac5faa16ab041d4dfd61802176d1bba8a70410520aad0b56859442ad61d6b05b587cac195616ab0475827ac10761df10b0a8c5a42e4a1e130b7c822c419b21f030f4082b743b860c030ac28566417713775860085db42ca20c290ab5875ac16d6176b0b72826943e560cab0b55826ac3df208eb0bad827ac10761f7b0b83877c412da161319508304c3e061d750afe82b54113a1e81042e8781411613bb584f5832ac3fb6177b06838ca8412d935b58fff85dfc3efe0cff06538275c2e1e091f0aaf82efc3e9e3ac10f1a834ac1756161b0f8d8256c11b60b3b065d879ec19f608870b1a8e0042ca2156b0eb585dac3e560cab04d582e1c13d60a7b05fd87a1c2e0e1df10ff882e344faa0c83044189ec41802176d0ebe8227417ba1ddd0ad08350412621f4c97eac20a46fab1e130b0a49f563ffe1fdd139887f7c1802176d0fa6824c41a621e0d0486835042df23cd5061485b941a260b9d044e827743dba15a09e6ac7ffc105230d50f5688d5414aa173e986ac5db4135a32c5056e825d43ffa1dc30ad0856143d3123558bb687ffc19261ead0f8185cfc173a08f51af08eec27cab1e350b488e9544cab17250b0a4e9562dca177d06894c956169617ec912ac20043be6080b042982d4c3f2617b30b4087e847f2b0819052c4be562ffe1fff05cc897942d9209891cca87dfc11fe35958b2889656700225249ccac8a542f921fc90b2882dac2d56083b0fbd8e004552b096d194ac244c2c292295956082cac19f6380113e282e34169a3715178a8fc5653823320978acfec442d137158f5185ffc3bfe1da7041b85a3c193e08df0b3f85bfc3dfe1dbf051f8efa442d21695065f87f7414aa08f515a282f541a5a1df305f987fcc4e12085305298554c2eca1e330fe58562c17962d2105b187f342f061ff506468588a4bcb29c114b28d71451ca17ff1c0089f14171a24e50b478237c3dfe0a3f17cc8f49414aa0cbe9272ccc845f323bc49472c5ffc3ffe1f7f047f88f042c923fc505958e0044a4a37450f2887a6c169216ab0af5877c252cb17ff0fff8e0044cca1f7f1a92823fa4ccb17ff0f1a8cc942d1e08df0f7f88f042c92165104b5855ac3ad60b6b059587cac195616ab0695833ac16760cbb050d827ac2d360bfb0fbd858d4484a28590bff82e342e9a0cf1051f8f49418aa0a55065f8a294694b1d750fd687c94159128a5860085db416220d4105ba85a8415ba1559042e85af2664b179319908d4927a4b2e250bc98d4962ca2252584b5875ac524b0b2b0655833ec2d3637449712c5ffc2dfe23c115124e8961226096c9512c59247002165105b585aac3ef628249212c20243e921d6c9412cad14125a38309012c9c2417a93fc584b585bac671137c584c982d8a4f8b30290ff84ef162f263fb118848320c50220b2b11584d71619f616fb0595832ac12d616eb0ff58ae225d8b15fd044e875f419062ac58bce8344a658b176d044182dd43e060b9d0f6e87af2718b088305ce87c0a618b17b10b8c876127e8b08530ae58248a6e8b3fb105ac89e042eb12b458400830042ffe1fff0eff82ffc3b4e0ba7041b830dc3d1e0c9f054f8337c2cfe1e7f0f7f823fc159e2a050f4a826542d2a1dbf164285a042c4231850f3b83314169a165104b5875ac16560cab0695827ac1a823985849882022530b3a310bbd4c61616da09450f588cb24138617ed04a58bc443a95328584a285e84790b2709041a4b21616da0c5304a98754c14a6155305a982e2c3d160b4b0afa85fb4560b09c30f464cc1612d61d6b0595832ac1a560cfb0b4d8a4161802176d05ac85d643e321719044e87ba41a812a05840082db42ffe3e790f3b825147ef2163d041e85fb43c96094b0aa58752c1696085305298794c2aa60b530fe982e2c1a661e8b0ea988be45a421629157c85a0418c23af9856887dc255f317a1197cc7ac42ee122f9840085ac41452098d0eb885dc42bea15d10bd085a027ef3080105b689c243faa17a1063085a043f2616530ea98214c3ca60b530ae5830ac169621b09f3cc300416da176d0f5185ffc198a24e9047a832fc77d22f99065882bbc5f9217b10fee8fce42c920beb0ff582cac1956096b064d82d6c115616fb0f28835042f821fc10aac82a1413ba089d064e85e741a0a0c6f05228578c659234b98f618270c16c617ed0615882e63ca6154a9f9cc30042eda1ea30bff878d47db20b2b04b58326c17b608070ec38794411920b110f88833241a82162f0f55826ac13f638010b0a85a142ab20ba9042e8578c113a1f7d0aae8344c3b0623d905b187a4c3d8639310b1148f6616da1fcb06158214c3ca6174b0aa585fb443b31e7d0ece4fb661802176d0f1a834ac12b608db059d832ec19f60d410b28858d416220c310ab5875ac3e560cab0ed58286c13d6169b04048e5642ab22e59042e85b74113939598bb68796413ba0a210fce822725cb3176d0aac8217415d2089d0b7c82b743dba09850aba85b943f5a0ac8942cc30045f92205985ac85a8418e12f998b28825ac3ad60b6b1b8c82cac195616ab17e482fac3db609eb0b4d820ec3ef616491c0087fc43be20b5906188a7443e922f0104b6832b42f492499860082c4416920d410ef8834ac165616ea9b8cc300412d61d6b05b582cac195616ab069582eac17d61edb067d827ac2d36083b0fbd8592470021ff10ef887d24186229d104b6835042d2620190b8c8c0661a3217a4900cc5db42ab215a1042e87b7411393be98bb6878d4155a165104b582dac165616ab059d832ec140e083b0fbd858d4700226e98eba85dd412da1ddd0bb18244c10061da50b0a493a62ffe32a904c48fda441d30bb105774fda62ffe21690fee82f544e120a450577831bc134a) (ReplayFast.packedGroup 6 0x16151e69c2f6c524a1fda9a69ce34c49a716510eb34e34e198a2e431869cf88c14ce0ce70b7382f9c102e08470ef385a544ca627091bc68579c5ca608e69ca9c2b541342315386838bf0416b13e5386728348a5ca73c931ed1859224ca70c0905b285994148a08e70fb38f24c2c9216c904d28f68c2bce378d0ef982fcc10a60a530f1985ccc3d121fcd1f4982cac1a560cfb18b48fec43fb62fc114824fa4e2dd60bdb0ef88585419a21e250ea48244416cd3c9385f587fac16560cab064d822ac2df620939fd88a4127e271e310574877c42dd615eb059585aac19f61e9b1fd885d626a270b99069e879144c2616950b288779a7c27085304c98572c1a4526138b288299c19ce0ae70b7382f9c102e1e17042389eb43bce27091da18fa8c16820a610fea8315411ce0b4511b18f68c5c452de385f5859226bc71e3305998214c16a615cb05158fb8e75463b309771c2db449c615cb0ee58214c14a61e4b0fa985fb42cd21ec09271c2db43d4635311d5182d8c61860c2b0f608794c2cd2154b0bf64cd8e2b960b2291b1c30042eda1e351ed18592417d617eb0ff58206c16561f2b065585aac2bf61e070ec385eac157608ab0b7d822ec1a8216351161856843aea32c505ee87eb41406089d0bce834941a253da384d282ab41852161b1cd1c2cac53470bdb0ebd8aa52434709a518b44fa8e10022f230b408cd0c754709930bc182c8a6547080105218a28c1646099319a18c30c698528a38ee58bc8c14a61f5312614bc8e100215cb05e58214c2aa61f930ff98848a7a47080104d985ecc10a60b530fc98202c42473b430b404f88e198a2f949711c592417d60b2b0fb585bac11621df09111c5f0411613c2384c482e2472860b450b288239a504727091bc64c08e3ffe0c4f05a7875dc2c9e08cf0fa78553c169a094f047a829546c1135c3930485fb43be629c384298792a63871e5310e1c34cc3d113ec38429878ca5d8717b305a98202a4d87270917c64eb0e132a30e09561c7cd4141932c38fff823ba458731410bb64f30e14722cc3989e856ca698716811261c298418d217d10f604c30e2ea61f531fa1c214c14a61fcb0ee58ecc276871fa10aaa87f5266871f930b298214c3ca615cb06158ecc2728739cd05a685d342f2636431721c59443c2d36438f1a8b3b42ca20967067385b9c13ce0be7040b8585c3bce169515818f73416560d2b04ad8236c3db60b3b065d833ec110e16351cc182ff42ee93983860087c942c5a096d0bbd87dec11f60cab0b55826ac13d60bfb0583830ec3be223bd0b0a830c414620d410b7c8cb143ffa17a51b76875d256070c010f1a87eb4195a377d067d82bec2df61efb04fd82cac3e560cab0b55826ac2dd60bdb0afd8781c3b0e17ab066d8276c15760c870f9d8756c3d561df10b1a830c42e920a3114e8835043ece16f905218291463da08fd0ffe857f412ea15a10bd28770c3fd230c50eb3834f471fa213d0641883743d7938fd84aa8270c19ba092304658bdf610a615ca9bbec30042eda269d11de8759c1a7a1e451bde82cac1a560bab0acd87c946b7a16150fed832ac13d61df1066882d2418620a3106a087d9c1486379d044187c0c173a213d0aae822726f7b16eb05ed877c42e9235bd14e848ef62eda3fb118a04b6f616560c9a9adec30042eda1d67069e87914547a28bd0afe822743afa0c830bce8344c3b0e0b87059587cac1a561eeb131e4a2f62eda1e35044187c0c173a089d0aae884f43be216eb0af582cac2d560b3b065d85fec527b163519624c4f614a60a72909ec334414621f6705218cf724c7b1df1061883502547b0c010bb687a045eba0b2b0b758761c3be20a31186e8220c3e060b9d044e827743dba21dd0ad04cf762bc6177d05b387f142f5223d904028ecc463e20cf290eec78d42f561fab043587cac195616ab0aad85cec2bb616bb0b6d82a1c2df2163518f64c3765d8a176c906ec5db414062ac497aec5db43c6a0bab0acd82cec19761635192e877c43dd61f2b0f358286c170e0ac9054885df419061f030689857f47081325d8bb68334416920a310fb38290c6f3a08830f8182e74113a1edd05ba4de762eda1ffd0afe825d415b21767044e856842cf21d7d0ff48320c2f3a0d130fc385aac10b633ec934ec30042eda1e350f038241c1a0e0b07059587cac195616ab069582eac2b36095b046d87b6c16760cbb044387e6c13d6169b041d858d43be21f25066882d2418620a3114e8835043ece16f905218291465da1d67069e8c7b43ffa15fd04ba82b642ece089d0ad0859e43afa1fe919f6c7ce416ce1fc50bd48201410b20cf314f6c294c2b6531ed9f7687a9411cd3eed8bd282dd46ddb0c01046a826843b861d849976cfec416b22905180c4b3b65ada3a6d0f038341c160e0b2b065585aac3cf609eb041d87dec3be21f4914e88ff2412d92d6d867d82bec16561f2b0b7582f6c7b9a097b0ef885eb42d2629d09d36cbcb4535a27ad0f288ff14169208c90595877c43cf609eb0bd6832ac2d261fdb0b0a49eb612ce0ce70b738279c17ce08170b0b8779c2bce2c8d0eb34a6b67f620883064985eb43cf6097b0abd82cac3e5609ab0b758326c17b6172b0eed877c416b2290514e8876e42f492f2d8b288259c19ce16e704f382f9c102e16170ef38579c11ea0a550b4a8eec43ace3fb104418f73416560d2b0f6d890b43be209eb065585dec77c1242d8fa4825b42ef608fb0655826ac2d360c3b05ac8a41453a21db9054985e927b9b16eb0ebd877c43e92096c9ce6c7ffc2ca21fe698e6c9cc4190627b104414bb36478216490fff859443ad62f4d0655827ac3fbe1ff104048d5342c62173f04df8313459192f4d8600825ac3ad60b2b0655834ac13d60d410618820226a9b0c010f1a87a842ca2096b10a6c2cac7c9b0b3b065d8d9362c6a1d749326c7ffc13122b8d0be487f241762165105b585aac10761f7b1c0085854744a08ee97c6c5a546f1b08f5052a82f52771b15fd056a4ae362ffe1fff11e08e2343bfe168f064f8237c2cfe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ddb061787f143cf217a90b2c826cc2b660853052982dcc19e60af90efc82fe419a21d83052182234137d254785a28cb0a728f0b450b6288e6a628f3e470f6b88fea7c8f36471f7d8e81a6c8f387b069e8755a748f0c010f1a8e21c2ea21f510fc487f5c2b02158905cb8adec168a09f90bf88e1ec2dd61eeb04f582e6416561f2b06558566c3cd6171b0fcd875ac3fb6177b0683875b4652a16e50f5282b6414a216130b4885ce47b360be89c43c30047df623fb1d0387714178a1e6f05a28585417b61fdb041d82cac195616ab0695827ac16d621210f28820243fe217c11303c5ec41a813a079efd8238442420d2b045582cac19561d7b0ff5855b43ada2ffb04c48d8825ff71649117d820a42bca0b450b628b4ea47f715cd195d4f7ee7c462c7b12fd4d7ee199232fa92fdc8bec3dca15e505a285b1472353efb84628dcec2ada1dcd06718b1ec45f532fb94648909245f7373b0ab6875b451f621211c7dc8f0444f528fb8695822ac16560cab05ed87fac2c923b7b84148ca5256f70c010ba887d4411a21597046285fc43dd609eb0f95832ac2eb6177b0eb6899ee12260c1304824a9ee3b8a0bc50b0a489ee7c46264d0b244b1ee6e76347b8b16875b248f708e117694e1ee18021751064b8331411c22fbb9814820226f7709eb065585dec1a0e262099ddc2f6c7676083a9eddc5db43c6a21d1042a496ee2eda1e350eb682dec3e56163b043d85c34161a165d042a4aaee45761ea2995dcdcec3ad922bb84d982ecc10a615530fe582f2c51770b63185dc7a4c164520bb8595834ac42412f3b8bff82bba6e771d7b0fbd8ecee165616ab069582dac42421650969dc5ffc47361da10af882bbc3ec6363b04b08239a5c7731210ebd4d8ee11ce2121069585cac11561eab059587cac195609ab0ebd8781c3b0e093b055d87fac3e7609fb19908213c3ffe21db04774f76e2eda177d068987c0c1906179d056e8227243b7156d0eb6824b4179a2adb0fee8e88255b72e5b06778200416da3d5b055485aa42dee1e0f0bfb8316413660bb304298554c3f960bcb0af18313476613d5b8eb7859bc3ede1e6f1da082dbc11ea0c4d1f2dc295479092e5b8ef78767c76820c2d100d4a96e3f8a1e790bd485964136615b304298294c3f660a73046c85f627f37176d04ee856626f370c351615826542d012b9b861a8ce6e3d2a17ec91cdc79bc72353d9b8bb682df41906085d0b9c4e66e3e42281b04d94c66e6e160d2a90cdc77f411393e9b8600878d42ca2096b0eb585dac16560cab04d5834ac17561f1b059d832ec17f6170706a0856842c6a32c50ffe857f43d31331b852185a547ee60923050685f445e45391b8bff8f86c3dfe3f15060b4f86e2ffe0aef0f778a86a4c3722010aa54e86e4e1233ca950dc886c11cd321b8fe485922443726eb0b7887ffc603608ee920dc5dac13561706940dc214c19a5301b9b758c1824037080105b6824541a2a0b15042f85e7c3c9a08f5151082f525bd71d550bf64d7ae15a625eb842987e4a73d709b30ad98214c14a61fb30539881826dd71fc9176849bae76d60b8d1bb587ffc41c122eb8604831a44e560a610b088316451d71e891f61826ca41d7176d04418cac41905376b98308c42c48d53b6b8fff8ef2c2a8e16f70f0785c3c111e1d77047b885ac1a7a17f690b5cab0416560beb0b2485b246216246b05a685fdc141e2c6b852185a5445e5246b860085db47de6165104b5855ac3ad60b6b0bb582cac3e560cab0b55826ac2c361f1b0acd8316c140e08eb0fcd827ac3ef61707061482fc43ada16ad0b09830b43e0608b1056e8300c3d0217c106108566411720cd905dc49cae18d2099505308316466161ec09e95c294c3ea52d2b8fc98f84c6c55252b8400890ac5856362b1095c5a047c5709950530830d26c571ea30fc98594c10a61e530ae5830ac6f952c2b8fd08d0ae3caa08349215c7a8c3be61ff304298554c3f960bcb1be5c2d8c3d260d229de5c7ffc539608ee99e5c200411ea0a551bc68eb0c106925cb8bbe8320a7397161b06144a72e49161fdd156082cac1a560bab05f5833ec2c9221f30b648932c119e0d3d041f4932e18120b6d1b25834f42c7a083d0fc785b3c3e8e0897062782d3c2c9e1d4f0bf685a543c96154b04298794c13160d33107987a226c970c0105b685db43c6a29c11f798220c190609f10b28829f42efa1d7d0ed78767c2c7e094f0ab585f3c113a1e3d061e87cac3f8a1e790bd482f743bba17ed0ed585c6c2c7615a10f25857a43f2a0d4104298288418e60a11051c4922e4e161d6e9c45c55b43af60b2b1045c2fac2c360c290b244dc2e16561d7a9385c982c46153b0b8f6085964661729ed0fa948c2e2ca20b6b0b5587dec2ede0b4d1485c30b43ad9310b8556859441852096b05958586a4c170bf50b4a8efcc16560beb0b0d859242d920cef0b378ffcc2f5e27f314f94ffce14861f6f04e388bca4fe70aad06144efce1802096b0fb585bac3ca23373111182fc24be729f3052188bca53e709af141182eba43e70b4d1f79ca7042ca20c830b0982dac41e21d6c9979c24443d1122f38400830246bc63f73107987a242aa20b510606483ce3f9a21d29fb9c262c2b160853052987f2c3b963ee299b9cf5cc2ca209669eb9cd44c5da634d30fee858f4107a367305a283314109d2e738f498df126ce724d317218a9ca74e70b2b06954a9ce18020c0905b6878d45f2a0a67067385b9c17ce08170b0b8211c3bce17ed0b4a8792c1296154b05a58214c14a61e5305a98262c2fa60d3306158754c4a660b2b069582fac16760cbb067d859242c6a16c90f4487f3443a61f671f89835046a6615e7116182ab41a0e1d750655826842d360b589a99c295444652533860085db42dd60c9b0f03877c416b2175906418308414ba2c810473488ce10020c01060487a8c1a560beb0b2485b243d121fcd10e987d9c7e260d410b1085a043ba20a0d0fe185e0c14460b630696856c4659121d3852182f4414192ed38ee282f142b3e0ae705278331445a7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1679040c85644194a1eb8925fc300419f609fb0595826ac12d61eab06a0884846e613b3f8fff8ea7c136615b30bd98214c14a60b530f1987ecc12e61e4b0465829cc1016375f061787f143cf217a913ef85bec13f60cab04d587fac3d5616491c008848461be264c93efc302416da176d0fff8cb7c2fda0c9d0f3e822742fb20a390afe823641222173f040c856443d720ca50f444cb7e2aba0a191a6f8e97c424134df9d6082fac44f63801186fc7b942bca16c505a28f86a6ebf0c0105b685db42db2371f0fac8e67c113a0c9d05be85fb414323a5f06a0884845e3e171104f48b07a74bf1fff0b95822ac15561f2b065585aac11360cdb0ff58756c2c9216f90fef8755477ce0cdd0b9f82b0c3ffa08ef04cc82d14134a09849ccfc7ffc3bfa15fd045785cfc2cf208190ac882ae2753f0b6d0fff8f1bc185e391f1b8f8e1dc2fda1e4b0429877cc76de3f1f8b3c8fe525e3f2d1f06004dc7e18020cfb04fd82cac1356096b0f558b47e1a8221210b8887942723f1fff159b82864115e1ffd0b9f87f7c3eaa38b704298232c3f962fef066e4b07e12d6156b059587cac17d61f9b113d8579411712fef8f518578c4fdf16c305b14efbe10020b6d0fff8f83c68de08250b68858a43ee21fd30419828cc10a60a530aa987e4c16e61e4b067982ecc3fe63c6f06178f5bc62de280f0b408588444de38770bf68acdc76df08af0ffe85cfc46df3be70fef4f5be10021fff0fba87bd42e7e379b0fef4c5be10022e6f140785a025cdf0b6d0b10889bc679e17ed05348a59a44df35af06004f1be3cf217a90b2c4d1be10020c0105b687ffc4a2e303716fb830bc451e384f196785884140222af0bf68cf3c6b5f0cfb0b7d827ec16560cab04d5825ac3fd61eab0b24835043c5232af8b8882942455f080105b687a8c2ffe1fff05348596418b21f6506328799412420d210b9085dc43fa608330619828cc10a60a530f298554c3c661f3305b987f2c3da60cf30f058212c11161ff31e0082f2415f20d1105fc8790c153a1e9d0b2187f5416c6082d0f96833d43b6933cf860085db42aba089d05be8eb3c16560d2b05f5835042c9238010b88878a479ad3acf8f038ab3e70021f029967c200416da176d14a785fb42aba280f0b408594c3ca60d331e0085b242c920beb0ff582cac19561e070b7d8227470020b7d0f814a53e14d2165904728799410020c4305918572c3b960853052987e4c19e6168104e882012709f0c0105b687ffc461e348f0bf6829a470ee1659067d85bec2cf20b2b0655822bc12d61feb0ffe859242e7e1e29052885c443fbe0d41047a85884552d228f86048552c51ee21f69a47c302416da08ab0f55832ac13561feb04fd8592470ee16c90bf68986c3d11230f8fff8acdc115e1ffd0b9f8c43c48ee1fde9887c7ffc5b6e1fde9f07c7ffc3c920d29128b830bc3e22303719eb8d75c42ee1fde9a07c28a42d6217709c07c7d741a45280f8634827442cb21f650f3287dc43fa6083304298294c16e60cf314b34b7de13660bb31a8b8214c2aa609d11873487de10021e4b0aa582d2c10a61e5305a987f4c1a661d531e0085a04145209d10fb84a3de4cae1e5305148870a7eef176d0fff8557414322b37044e83164115e0b7d05d48fb9c3f361f2b04838e00441d52177840087ffc776e0a011a8b8e1dc412e0a590b3c822bc3ffa173f123bc23d46dad38778bb687ffc193a0a69044e859643bfa167904574eede2eda2c3716db82274193a233696dbc20043ffe38b7042987e4c3c6616811e008274445ce0a29047a87dc42e7e0a330ffe8554c115e0bb3159b4e2de3ffe09b30ef98acdc115e1ffd0b9f823d4766f1655041a4acde2cf20c19052c48cde10020b6d0fff8aa5c2fda08f50f2582d2c2e7e085305a987ff413661d53045785a042cf20c690b2c4b0de3ffe155d0afe8aa5c11ea173e981bc20043ffe1f750f7a85cfc3fbe36d711738a75a67af38011aeb8ab5c59ae08829aebc33ec4baf0b2b1cebc25ac14a129d7954b85a042caa1f9319e0820d26daf2c2b0ef98b85c3fe52ad78fff87f7c71ae3cd78f818b35e2e0e09ab0bb58294271af080105b685db414fa0b9d044e855743dba359705008d45c48ae1f6504728995c2fda0c43053487a5416463e578ece8772c14a61f4a932bc792c2a9608530f2987f4c1a66177105588f00248af080105b68af9c14b20a69069085fb43c96154b04298794c3fa60d330bb8828a4780135978fff8aa5c11ea173f18cbc78d414a2096b059582cec1976163505ba4aa5e10020b6d117385a043f261d53042982d4c3be60b4b15cd4825e16da1fff050c820642fda08af0f2587ff410a6173f0ef98ef9a6a2f216704004945e3cf217a917738596413660bb3170bc214c2aa61e3305198ce9a542f0d41069582cac18d60ae0960bc7f144fcd34178ec887ae2482f1fff050887c44185e1fc50f3c85ea47986165893f3c5ea414713be7847a8b0aa57cf165905b6826cc2b66085305298792c3e9617ed062187a543b393ee78592822e25dcf1fc50f3c85ea46ecd3ae7840085e8418c216809173c2744132a0c350ef987fcc10a615531873c78cc14663c0117b3c28a43ee13767840085964136615b304298294c3f260b73067985a0413a22967857c877e262cf09c105284859e13660bb304298554c3f261e3305198ae9a64cf1ea30fe2879e42f52165904d9856cc10a60a5305b987f2c19e60af905b187e0c17f12ba78b408ce9e780223a78558828a42ee12da78600855842ec20d409cd3c781c417629c098d3c34ac3d560b2b04d585a1c13f631cc9d53c7ffc2f86212705e687d2419923f270f28875ac195609eb1ab0820227e4f1fff0ed0823843e9e1fdf0f16826fc2d2a1e4d052189c247ee6331b0fea82a343fe921278fff878d4478e0b2b069582cec19761e7b1090858d47c461f4f14e08951c5d9a2fbb05a4879443ad60cab0ad6876b417f60bfd196248f1e12d60a3b0fdd8781c3b0e16510fff8768411c20b61109087d3c7b761eab04d5827ec3e4a) (ReplayFast.packedGroup 6 0x15a0b868d8d442c2950d18fb482ba4994140d18bff85af4148a49e10aae879dcaea37861218859d462ffe63511c0085854134a165104fa82bbaa6a3169512f958d4610a243518600878d43f821e390b48535462ffe1fff30f0877fc3b4e08370b478327c153e08df0b3f879fc2dfe08ff3c0887924147e725105c685ffc2a9a1e4d0f3b913843b7d4a51851882022e4a31ea30bff85f0c2d7a155d26c885d94148a0945063782bbc3cee1f690518824944bca162f0ef8820243eea16f50b3682d34197e16150edf82954190a169505ea824143fe61d830aa988f642bc60bcb05b187b0c2c454d918bff926443cee25e50b7a832fc93c26991b7308202293230a712a88906443eea1650a0c8c5ffca5226211065f85bd43ca208c90f8883324700217e90eb682334e52308c3068954a4616da17ff2d8897c442fda1e952248879442dea4311065f512462ffe1f110b17942441706270936f0542461646099323885024675460843238857c463c960b4b042982d4c3be61d5328b051c463d4623d9145d56c462b960bcb04298554c3f261ff328b050c4616da27091bc6945843d2a2e60ba88c77d41a19551184008300416da17ff05a082ba411d21fc10637858bc3ca21f750b7a832fcc42216810fc98754c10a60b530ba582d2c2fda1e95062188762c4231e550bd0820d43be61ff304298554c3c660a3311d38b482f0230c010bb685ffc2c9217eb0ff587cac195617ab045585bec113a1edd051f831349bc21e7704a294f84d3420d40b9f0c30ac16c553e18b10859443eea27090af19b78666865160a6f0c30042ffe08510fe0835042b4259e18bd882bbad3c30c050ef8527862ffe0b4d1361876fac3c31fff1fd882bec2df609fb0f95832ac13560a5b04ed87fac3b361eab1c008a9ec99c216490ae6877342f7e09f504b653386a9c21f1104285538619b268e10428513862c620808bc70cb4ac48565160b470c30043f8208c905a4833242fd2161527b08780c2ca14f618fff87c0c3dea09f50b9f85dfc2e1e091f0aaf82efc3fbe17b926b082e342a9a0809063b535863ffe71610bd28344cab8208c3063b826fc128a26c2b8b0c7ffc4ac15161840085a0475ce5580bf30c7c443e715e61bde08301adcc30b4904285398617623f12bb30da18419d20b7d0bac9d2841936169b0b0a82cac19560b25069582fac2c361d6b0683859242e0654210649830a2f0c30a551942561862aa60a32b430dbe841656096b064d82f6c2eb216150f1c82142df43176d067d8227413fa63a10b0a87f6ce9420cab047485a6cd5420b58b1d0d96842eb2169b0655875ac1a0e1703059c82142cb430939047485c0cd5423152b4d0c7f0410a149a18f518792c2a9608530f29822cc18e60d330439830ac16d23c0105b18244412fa7320b550c30042eda0d2b067d835041132089cbe50c78943ed274a10b0a532863c6a4120ba50c2f6c3fb60b2b0655834ac2d362da70bac5228619620b84b850c7d94147150a184008792c2a960b4b04298794c16a60c730ef9821cc3aa617d50f2a85a043c227321851c830e414f208d8a190c270c2fd97d218f3c821a42cb16d218fff87ebc108a7e20aa90c200414c230e0a290cd70c16d979218b6887dc2b24315f50ac65a48610121ff10b18824c4f0421648a090c5a4410a17e218fff920843f5d6e219090823143ca2264d11e0875ac2c920cab0518827ac101172219f7d8f7eaa4430d110ada588862d320878a110c32ac3fd57c2185d285a4c2c922e3b0ab65d0863ca61652aa10c30043b62290104285e0863b620d40ac10c31a4132a1ec0a410c7ffc77de0c770b94967043eea1ef50b9f87f7cd78227091eb759f0613261f8305915ef063e56156b04285af0616da1f930ea98214c16a61df305a597706186a08350f4a859542fd955c1860082d24162226070ef856706f902404104c48e004754e72c13e608e69c2eda1fff044187c0c14fa0b9d0fef822742aba6e810bbe830bae5830cfb125f82cac12c22ac0be60d190453824cc0b660c5dac78454cc18fff925043ca2156b0eb587cac19561f9b05c3829ecae820c2f12e59fd062eda0add05018227410ba3ee6aba0c20042eda1fc50f3c85ea478de09b30ad98214c14a61f93053985a043c220a39053e8320c4e620add044e87c94c0822ac4a4a0c7ffc482e1f1106178f1bc12fa09b305d98214c2aa61fcb05e58ecc28c831fff1090857c43de20d2b05958306c18f61e070b438761c639a1f250af19810415923ddb120b830bc14fa3c6f06898760c557560418f1687d3280831e352f408d37c42420b610695822ac3d560b2b0655826ac2cd6096b05ed8781c3b0e1feb04fd85924700265813ac0c5a4414a1558184ca830d2cb030a5112e585db43ffe0add044e85e7411de0b4504d28ca547ca95e81bb408d37add031e790bd48af9aed03212105b0834ac1656166b04b58781c70021f030528878d48503177d0b485f20610021621050089bfce20234df1090882042eda1fff0f1a8848416c20d2b0b95822ac3fbe0b2b0f95832ac2cd6096b0afd8781c14b60abb0f9d858d4700208830f8189cc4173a089d04ee829442d2232c50b1c85cfc2f723be70457859e444a971018fff82624497e1fdf3100884841a560b2b060d8781c70023aa70f8187bc414fa24170f928584c15916201860085db43ffe1e3511ff82cac1a560b3b065d8e7fc1a8216351c0082c4418621f2519f88e9843e060b9d044e87b744e123be705ba85cfa47ff096b0f0387944482e0a7d15674e7fe18020d2b06a08e00416220883120d879424dff0b6d0bb687ffc11fa3b3f0f24892fc78fe3c6f1f8f8e1dc185e08af0f8882c943bfa1ffd044e85cfc16fa297f1fbb85fb43c9608530ef988dba52ff176d0fff8580c10ba3ee70fcd823bc3e560b450f5285f6c2c293c7f860482db42eda1fff04d98214c19a61e3304b98792c3d1236bf044e832742fda0a1910df85cfc3ffa08af0b3c832943d221eb890dfc26443eaa09b10f904dafe3ffe1dfd0afe822bc2e7e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a692db4913a4f9d2676930f4547a6176208e6b0f4c239c123277a922b457ba63be608530f259dba63f9656e993f785fb2cdd3080105b687a8c2d025f113c708594c2fda1e530b619cf82f9d316eb04f582cac19560cfb06838fec42e0544e98f0199da411ce091905ac8326c2d360b2b06558256c11b61fdb0f429dda62c2a0d250b7c59da611ce0bb13db4da8243ccd5b698522825143ece08e70f338246417624e6122b48780c16b2169b065587f6c815145698600945a41a82172b043c87cac14b55169843c8316c14b6165b059587cac19560c9b0b9582bec3f5620191482569a69b520cbd1fd8833ec15f609fb059587cac135616eb064d82f6c3c361eab0b0a93ea4148a09450fb38239c3cce0bb12730877c459020a050aac53ea6b75277a985a08200414aa4b2919a185a02b7530c0106a085884c1520c29063687fc44e12334328b08799a9b5379a905959aaa2ab53176d044985774180579a98bb68326c3c0e175905ac85c0c17ba56a90473830042e320d412d5485caaad53176d0f748227415f65aa98bb18d8c2d5530c0106958586c19f60a07271485a6c3d360cab0b5587f6c1a0e15eb0b81902a4da520c2930548350466865f28b054c7ec411cd40a985228c5a43ecd5f29840082d042d021e55259482914128a1f670473939843ccd4b2993848de34650a16950f338779c169a3984b694c5ab43f920c6d060187fc42aba57510f33564a6c45276290595834ac19f63fb106418341c19566e298b4d938a6520a08e6bb14c781c3e060c831fd885cf415f61f2b0b038300c2d5a29a2b114dc0a416561e0706418fec415f616fb0f95832ac14b61d9b066c82ee4123208e6b814c30042eda0d2b0acd8316c19f60cd927048fec417721dfd107583464113a0d0706a0832ac3dd2169b0bac50f2613ea0cf92ce45772610020a010fd4945845d861658b2e4c200444aa2c2b0b405672693922301132a527261802176d3ea489b042ca2096b0ab5875ac16d6176b12ca82cac3e560cab0b55826ac4c9a1f1b0acd8316c12b608db0add8221c11d6087b053d820ec3ef617072324833642c2a1f032b2482ee42ffa089d0fce85e7412260d2504b6875b42df21fc90466877d43b861f0d0ac285cc43d023f9abea4d1924ac923ac10503859442ed609ab0b8387c0cb293176306015a52610021e4b05a58214c16a61df30ea985a0458561e55200485cdaac93176d056e9f7428c9329c106415e92612860b22ad24c5ffc3ffe1dff0ed3820dc2d1e0c9f054f8237c2cfe1e7f0f7f823fce5120cbf234482624b51208f51c009e0241802176d0bff878d42f865089059582cec19760cfb0b1a822742aba0add0f6e827742ab20a9b0b4d87a6c13361f2b065585aac2b561e6b0eb587f6c2bd61ffb0b0a834942e4a0c6f265082914806240d10428879dc2f820808a344d6a242f866a88ad44d8fc4f7e16a89847a94a2295135f110bf65ca262dea4ff0a944c5db4a1120b2b069582eac17d60cfb0b24822742aba1edd04ee855642d360cab0eb591022a113176d064d857ec2ab209dd0b5e5bc262d420d40a784d5c24a811770984c98cd8aae13176d0fff87ef43efe09f50bc989b04836173098f018240c18021fff04289d82419b24ca10f40820842f824e090ecc826942c2a0d25048987ebc14260a45370494d44137d6e098efa87c329c131da50fdc5d826180217113204835041a320ad8ad04c2514d4130a55138495d44106a09c316958eb9af8130b6d0bf682da43c9608530459550264d823fb0b204c5c942e714409b40483002f01317ff2c04c269415dd6809842882c44f4e20d40a804ceb9c68565160a004ceb9c10697ff184658270c19b96ff184e18348a9fe3176d13608227413ba47f19a8085562f7e326c135f856fc617060b22b5f8c5ffc7f620a3eb9f8c57343b9a096cb1f8c5ffc13ea0a3ebef8c5db417521e59363887ef4bee209031aca517c618e615cb051c855941a4549f1840087e4c3c9616810eca943c2fde31eb30ab9858643d714ef1860487a8c159a09cd066b87edc136a160b32788782ae5e30c090f51827142b8a17970ae785adc18720c730539993c610a60a530fc982fcca2c168f18b0587e2ce1e3082d0eda543c616da17ed3d588210c7cad5f71860085db42ffe1fff0f1a877fc3b4e08370b478327c11be167f0f3f85bfc11fe0a3f293882cac1a560bab059d832ec19f61635044e8557415ba1edd3c98832fc11ea4e7106a0929c4f4e14e718600878d411d21fc12f3087df2f4e3162138d885682d4e317ad0f36529c62ffe0c4d051f549c63c6a096b0403821441a721f7cb638c30042eda17ff0f1a9774416560d2b05d582fac12b608db059d832ec19f63801355893ac4a5620ae906a08588483621dff0ed3820dc2d1e0c9f046f859fc2dfe1eff044e858d42aba0add0f6e828fcf26215a1065f823d4189a71b18bff91ac4b3c21e76a0d8c5db47f6209f5043e9f7429d6317ff0fff87dfc7f6208fea358c251486217ab185b6902442fd96ab18bff829fc7f621e7ea958c5db42ffe1e3525e88fec4113a1dff0ed3820dc2d1e0c9f054f8237c2cfe1e7f0b7f831bc2aba1f3d056e85b743dba16f90b1a828fc148a0c4d060085ffce4621e493c98832fcd2621e7724f09d4c41a8230c505775d4c618021e810fe08bd3410a179318b7a82dd2b26317a50b0a5a4c616da1ea3047a98844b6225f110bf68310c16461e9304c982d8c3f960c2b04298794c3be6165328b05c8c6180216493de88350418421fc10bff821443ad60cab04f582fec80621e7717ca820243eea16f52068832fa806317ff3be882dd4197e08f52ba85df462ffe1f750b7a95d44197d7bd18bff856843f620aeea5e8c5db42ffe087d0f7f827d4fba329c10f81577462ffe1fff0b35825ac2dd60b1b05ad82f6c18f61d7b0afd8781c3b0e4ed10f7f87dfc2f2609f5199053b46180217ff0fff9354413126751047f85cf47f620afb04fd87cac135617ab049d87aac700270d10be48594410a21ef50fe08350419aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3168a512c5ffcd41227090f3b8de343fe216950b7587bac3b7e0b2b0f95856ec10f67510ac12c5ffcf08a1e770ff8827ac19561fdb18b4831bc108a46c4a7e2c5ffcb01267c4abe2df7c4b49167c58bff96f14f78b5a090f3b56f162ffe53c5059585bacad8953c58bff8586c41d20c28bee2db714bb8b66c51ea45b7162ffe65c50f2282514b38965c58bff9a8248d8a59c58f3b82b3ced8a0aef0b75857ac165616ab06959bb1619f61e9b14825db162ffe56c5907487fc2cd8b1e452362c2db414aa27091dd88cf2c3d2a52c58ea98b4ac16a609c3192a57316e1a21758b662c5e4cd57271451ea4833e417ce7f053c228799cea8a6745206282cace2f140c5867d85db4868a158704d5877aca3d21ff0b3a2c5db43f921ff10b75877ac165609ab067d8561c868b0aa30b518350c113a15c304735d51616062731067d82cac2dd61d7b0ff887f242ad97145b0dc906e49a0a1d673f829e1143cce52451398833ec165616eb05ed875ec3fe24a458fe485f24d2f15245a53c9e214c88a744505958236c19f67384ba22c2f6c2d0e7478b222d4a141a8616a2bc22c2004181216610b229af04cdb21df305f987fcc1016085305298554c16a61e3306598782c146617b323dc87a22e70b0c090bb682274950a1e670b3085914d78266d90ef982fcc3fe6080b04298294c2aa60b530f198792c19661e0b051985ecc3d124fb90b148239c3b4a1771054c8570c91414a85bc4298a14a50b45790f4358a162eda0aa30b5185774142608130b0a85c0c107616ab05835e2162f921ff104f5877ac195609ab0bbd8561cc2f17f058604875342e9a1de70f33829542d2a16610b2282f543be61ff304298554c3c660a333e82c7a242c521ed10fb85341610020c09055e9a3e43cce6c050ea68779c14aa169505ea877cc17e61ff304298294c2aa61f930f1985ccc14663ae70f4487f342c521ed1203c87dc42d0216650b0887522d80b176d2f7c85a1c3d0e09870595832ac2d560d2b0b0d833ec140e1fdb0bbd8341c3d36175905ac9dfe6abf21e6d35fc8227417ba16130b815afe61802176d0ff687ba414ba0d410b81834642d420c0305d2830a2abf30c010bb685ab4105216150f0985c0c17ba089d060187ba41a320d40af7cc2a8c2d4662f904149abe489f2169b065587f6ca5f16af9867d82cac17b652f9850985852c5f35cf90595875ecc9f15cf9867d913e42d360cab0bbd993e618261e6ca27cc5db42eb2737905ac5a3e62eda174d253c9c5e416560d2b067d98de42bd61deb0b55826ac3d3615870bac82d64154616a339bcc5f743cba089cb1bcc30043fe208090be4876c41a820c210bac85a6c8af30cab3cbcc7f6c2ef669798b0a8244c3cd971798ebd85a1cc2f31e6d060985a8afcf30c5304a98294c2aa60b8b0f4596482ccf3595905d887fc2f4f308010b408d7ac3cc14a798fe4820a43fe209eb0ef5832ac13561fdb0ac39d1e62c2a0a130b51591e63af6177b0fbd82cac195616ab067d87a1c160e31cca03cc75343bce1eb10f68855c29f73080106049f6e4116e47b98b1485dc43ee20ad10b6885524129216810690916e2fb73080105b68fc7c566e16792cec85a02cb731eb10b40516e616da0a59062c879e42ed21e950b4e876d2c3730be720dcc27d42ca25eb984b5875ac2ed60b2b0655826ac19f61e870b838c732d5730801060487a8cc2720acd0b668273417ce09f5067c9e4e43f6e09452c9c877cc17e61ff304058214c14a6155305a987e4c1a161e0b051985ecc75ce165112ca82d3cba72168104ca85ad4a6730cc1046085964fa731f650fb8574e610021e55043a824843c420a590fb285dc2f2732f951326564e6c3b25ed935e0859846a4a0b4eb09cd39648db26bd92b1c9eda2dc7316150bad87cac2fb5563993849c8e47a921d67047382ec4b2b247e8b91cc200418120b6d16158f8ac2d021f930b298754c5a5608530f2982d4c15860c730699821cc16961e89047382694176247e9364c85de416ce0a2504889cc8410d24320b5ecc200416da09f5067c9db644c9a71d913848b0ac7c5669490b408b4ac6f1a09c319cd567662cb269d98b3485fb293b31e790bb45c766d4121736a8ecc78942c2961d984ca8318418697ed98fc182da2bdb308011d738d0ac2d0176d985cc9a824feb166d99615945828db31765043287914128a3d49206c9fd6411ce1d670f339656417621ff10ef882d34fcb20cd10ef382fcc2d2a17cd0bc18294c2b160a0ca06cddd64feb309f527ac8d4942e6d4f599cca89932eeb31ea304738759c3cce09a505d8965643fe27e5905a6877cc61a608532db487f2c1256176705b187b0c1a5a0afd0f89565662dd615eb24acc2cac2d560d2b067d87a6c41257e598ff882d345f1a1de6a72cc29f4c8b209e50ed282e94134a08e7352cc5db413ea165104b585dac165609ab050385c1c19061f03056e8300ac8b343c924cc831e472921d790bbc87914d132176705b399da44a560ac30473916643cce47e90b7582cac11b60b850ff49b6648732639999a19548287336bc1061a82654cb916d9984058895416a60a610bd9829628b3316613c0c9af04bb922254a4ccc2db43d465b190eb387914ced26899129582b0c11ce6c9923f4924643cce1e7d0f3c85984f0326bc10ef99772410a669493b745b2662dd609eb0595832ac12b608db0fed9dda42b09689985b687a8c2cfa0be304c982c8c2b960bcb04298554c3f261e4b0ff995484766e17ecad8cd57a42db26be9248c82914128a1f6704738799c3c4a0bb10ff885854169a0bdb186982cac18da39caa48cc7a8cced247e90f339686417c60993059182f2cb62215530f2a85e843fe60834ad0cc2db43d4617ff3c0c877cc17e61ff304298294c2aa61fcb056582f2c16c667e90abe5e06690321e550bd0820d290330b6d0f5196c44a2c2165335e08794c18c20c2b337482d8ccfd30a9d185d51fa63fe20b4d13618779ad7d316eb0af582cac2d560cfb0f4d8fec42eb20b590474833a4d54155e985b3825f4b252) (ReplayFast.packedGroup 6 0xad12186cabe42d017d0d8ea287d142d5d6d0d840082f2cb6221553050087fccbdb1790d85b687a8c3cfa097d3c0c97ba44855610d8bff958343dfe0c170bc9827d419f23f14ab06dfcd43f0a0be50ff287b942bca7bf52bfa92034e81a5c7537fa875145e7609f504735d0362ffe580d04fa879dc168a0aeeac06c799cd01b0b450473520362ffe400d050b82bd42bcd400d8bff827d42dea0cbeb7fac5ffc3ace09f5056755fd62ffe167f04fa82f9af7eb64f5049682ab4fbea51750fdb82314198a3946befadd3d499ea62750bb685ffc2bce0cbf0aa78a7042ca227090b30825ac2ad615e3059587cac16de33430acd8316c19f60b870aa282ebc58d6093f226a830b42e5e3ddb107583364ca4a219b0fdc533d6c4ea5274ba7ac302491ea1ea2b27ac30243d466c7538ba85b3491eb09cd0431834fc11ea5f750ea287dbabeeb0b4f3bba996d43f6d77758bff85984d78266d90ef987fcc101608530aa982d4c13a60d0b0f2585b2c146617b33edc974e417220875053a859543df96975842982e0cee117175b33a945d6dcea5e75066287514156d5e75b2da85cdadceb0b9932da82edcaceb08f52362599d6c4ea15e705b785514175e2c6b3c2a824faa4eb1d4505b7589d611ea6a08a13ac2b142d8a1736ae3ac23d4f0896c758bff82ed4b3ca0be7050b9e2d4173255b50b309c1d290eb1e35365a5c1d62f8627093fda8239a80eb2f7d0f195fed63c6a15450fb39ae5458d644d50bb387ff4ad6a1f05043c8316c14b61e5b059587cac135615fb0f0385cec1376293caadac799ccb6b08c51ca3516d618121fc51e378c99c13661db30f4982a9410a61e530f1987bcc3d121629057255ad63c6a1ffd06148586c3c360d1b059587cac2d5615fb0f0385cec3d76293cb65ac2cec1976163526aa552d6116609b30bb483162f16b1d672c5ac751411cd68b58f198bdf41a4570b58f608f4ac106560b58ebd973543ef57f358bff9ce94eaaa0be7050b8579c2f260aad057a934d43c8a3d490eb390cd487aa1e66a19ac311411ce1f6704d294b529a6b1e352d6a831e413ca3d490ebc85de42ece0b673e1a82cac2c361e3b059d832ec2c6a7234a71ac2db43f261d53042982d4c13660b4b159b928d6fa4217ecb91ac239c94ca62358eba8ee342ee97c358ebd9e0d412d96c35840082db43f261e4b16f585a02886b099905c25e0d62bc60c2d0ef385a54c7320c0935ea878443f5230c31af187b043ba21e88abeac5a54d7aa47d58ae8878443f523b0ab5eac8954c3294bd58400954842d0209950fea50f56dbaa29a3059594752dbab17c928ea82cac12d616eb0ebd877c43fe2096d0f0685d347ae551d58600878d43c760b3b065d833ec2c6a17751fd888ef43aea15fd1ca956b56c9aa6ad584d28239a95ab156d3d8a825b2a5ab0d250b0a82f6c10765cd5859585aac19f60b0711de553563c261f02b26ace68ccea944d58400859e4a0aa168128b08274418d222eb0b2c830642b662be70529822d43ea65820b3aac30042eda1e3506958586c3c760b3b065d858d411ce66652eaac300494ca0d40a6aac7ff42ee9755586049de94b62a179304fa833e4f2725895055685ab41052165105db834fc16d625950b558553c1076166118b4899542c2a0baf0fe785f143c261e791e3785ea4d4b209b3065c8214c73d61e3319795e1562ca20b6b0b5587dece0ab0c2d04b6541563ffe15551f8f8ed0c13660bb30f4a8214c2aa63185052582f2c6a6208acb5cac7e4c6686085304c987e0c66c54395840085a042f220c5305298574aeb2b080105b6986543d2a6995296285a02d32b15551f8f820643d62399ab0cac200416da3d23374a57a56c8f2156cb74aced0c566e7d211f3055a562eda1f1b04ad8236c2df21e850ac285f74133152958600878d41a820d2b0595859ac17b651d90b485525616d616ab041d87dec552958959360859443ad60b6b0bb5832ac2d5609ab053d87a1c3ef617070ab6825b4639a7b15861682332b62b17ff0b3f832fc2dea0aad20f28e0042eda1e352f0a8f5242ca259e504b587694174a0b2b059d832ec140e16350bba875d43bba0802af0ac30042ffe1e353c049679418f21de505bc855e42c5e0caf39f282cac2cd6096b05ad831ec3af60c510ab6825b42d221fc10be082d0444aa5fe50f3b82d343b7e40158b4a9ff9676863ea2aff2c5ffc14e216610466858342e0a0c6f1e378c99c17662bf11a985cf961802176d0f1a8586c3c760b3b065d830a42c6a17750eba877743d420ad4acf2c5db43c6a16511885825ac6a9a7064a0f2c5db43c6a0b9331728594412d60b6b059585aac16760cbb0503820ec3ef61635137458b962eda17ff0f1a827943bca3d4905bc858bca8ca1e770b3082bbc9aca0c290fd89c194180217ff0f1a859ac12d60b5b0ebd831442ada096d0b488753416821fc10be0876fc182616950b828f48c78de0c6ea6b2c30042eda1e350b0d8786c12360d1b059587cac195616ab0b35825ac2e760d3b0f5d831442c6a16913332c5dd43aea1e8127d2569962c3672652532c7ec4185172658bb6878d43c760b3b065d858d42eea1d75056e82b52a8cb176d0f1a85d342ada388b0ebd876c4e0cb0b2b0f1d82cec19767fa58b1a875d42eea4fa58eee82b52ef4b1e4504a28f524b74a17933fac56e962ffe0cbf0b7a8efa2e74b17ff05da823d4d98a167f050b8e004eb494da5948282bbaeb4b17ff219292a94e54a1e451ea482b3c148a0aef063782694660a7ca133528c5a2dd4b175905ac85ba415d22c80b352c5f6ce9421f2b0574879ac99414aa5be529ca962ffe49e13de258a962c2a0b2b05ed5f29616da1ea30bff85d9410ca1e451ea482b3caf8a0c9d04a2879dc169a1dbf0b4a8de343be61ff304298554c3c961fcb049582f2c2fda09c30b1185e0c16c60cfd069687c4a864b7dc527e2824b43f920829052a97714b24965258bb685e74173a0d12ac92c5db42ffe5825056795f142f3a1f9d15a2821b4944a09450522879dc18de1ff104f5832ac3fb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd130b9187af2eb7b1d7d32928320acb7b0c010bb6878d41a56095b046d87b6c16760cbb067d8221c2c6a162d259e8350415420b750ffe857f42f4a089d0ebe922f445860907068382c1c3e560cab0b5582e1c14f61f7b0689875b42e860d430466522f62eda27313292821742f3a1dc305c385e1cda7a1f2b065585be42ad61f5b052882d242e094b3d8600857041382633d85648286c3e56156b05285b4f618020ca1045087612aa7b5f9d2f2e594f62ffe7ddd063c827947a920b990f229bf74182e0a170ebc85de42ece0b67271a908f4155a15e7047a8cf2ccb92080b0fd482d4c2f661658a11ec239c1762683d3ac682cac18d61d7b0670855b4169a40ed13d65a0f618020b410ae088954f1ba0b4d0ef385a54c3296fdd867c884841a56172b059587cac3af61e1b29ee855b415e20c28a9eec5ffc155a5675065f5f7762ffe48dd060b8285c9dba51dd04149a774d1ba1e450eb35a7761a560b2b05ed902a2a3bb1e4504738759c134a68dd1d398a68a9dbb0c012f2e82ab4d5aa29a30595834ac90ea1767346e8759c2cf26fcd05a08570444aa08e705d89e374169a40150ef35e3762ada58dd94c285fc2d1bb5c5d0600523762ffe1e3510908238416c2745d0695822ac155616e50ed2820a4134a0b2b065585aac2cd6096b058d85e6c16b61d7b0f038766c3ab60a510ab6825b43df216910f788238c2c26267b056c85ce417d23d9b0577579762ffe585d212e820a4f8ba2121069582cac3af61e070ab68238c7f4249e1065f50976e8ba7c5db42e8579ab8bb1d610fb08350298bb174d2f4a5d1763c6a212105b0834ac16565aacac2ec2edcd0bb08f51f2d5217614a2705d84e085a42a0bb0b450b6282314198a2d3aafcec2004180217ff0538922347002536d0fc282f943dca79ed0af3832fcda3a092d0b5687f24ed3a53ed0595834ac1a822da705a08553c16de154505d79ae544e122c6b0b408555476861e9518c25da76180216210ab0832842a9e7f1d05088294412d60b2b062d8256c11b6088705b785db42e8a154505d785be4d72a2709163585e1489aa1dc30b9785774c4417f1d840082dbc2a8a0baf35ca89c2458d6168125ea9135413a209551175960843c321753042985acaba3b0a5304195b4761802598d240e858843d021561065082284eb1a154f061482cac3c36091b04b587cac19560a510aad82b6c14220b6f0400830242a8a0baf0b7c85e1415862d2b0b4082744b04217530fa98214c14a61e33041987a242c521f70a40ec3004a7da0b2b06758586ceb1a0c2904e0829443ad60b6b065585aac14f61f7b04b6821c42e8a7b14a9f6c30043c6a0c6b0b35825ac3c0e0a5104e085a4415c2095912e55e7b62ffe0aad38f69a8b43dfd71ed8600903b4b9da66ed04e09e3b418d6096b0528962d42dc166ed86009bf341a820b2b0f55831ac3c0e09ab0570827ec12b222c2ae76c30042ffe0a1738768270414a2096b3c76c2cac19d6161b2b26998b2e1db6fcd35b682cac18d540ed8600878d411420aa106148786c1a361f2b0b5585cec3d76364cb5b6c5ffc15c2736d8ea282bbaa6db1e35316694ab4155a16ad0fe4820a4117e15e7067c9f9b42ac22da70bb09beb41a560b2b0b35825ace5597e6d86008553c2c8a57ad37d68585494da0b2b0635825ac62ce0ae0a536c30041a5615bb18b4835044caa1df505098244c175e0b410ae08270417821fcf05288f1bc2ad63d230f9585a5410f61f0d049f5beb618020bdb20c6820eaaf5b0c010bb6878d43d020ca13d5682cac12b608db067d8221cad5a16150bed87f6c10761f2b065585aac3cd61e8705b582c1c14a231cd0b4885df419061f0305b782b74ed5b1dc305c255ab61a4a16f90f4282dbaf55b1e352d56c59ac12d60bdb3956d723414a152ad86009d2b413ca0cf9047c8305cce5a15e6ba56d18b4d45a44acb256d4b1416d944ad860093cb42bce40ad05959d634138254950528502b61802096b052882704c5194f2d8600914b4e65a672da59682cac18d616e10f4087b82965b564d04735ccb61802752d04b6875ec3ef60b2b0b5595a34df99752d860099a34c99a562ca296d82d412da6e2d16d39cb34e25b0d2b0f5582cac13561e072f16c27ec45856e2d8473959341656562d85ed8ca52cc5b08710614518b6134a6a2d25168239ad45b75cd045f528b616de0c0123e69bf3416560c6b0ebd8781c2d0e096d0b098320ce59a0ae1055093734905b1e35057d85bec3e560cab055d87cec6c996fcd8600878d41a560b3b065d96b328f9b0c0104e08294412d61d6b0bb582cac195609ab067d87a1c2e0e4dcd98e692732eb9b176d043e831f4664217750f0382cac197549cd8600878d48d9a0b2b0f1d82cec197616352766c5dd43aea15fd055082b528d9b0c7b0ebd92b52b59b0d410b1a82a843ae972cd96d3882047f6162cd8bff87bfc142e0cbf05569c934128a70cd26c65933616560ceb0b0d9d63418521e8104385c3362ffe0c7904f2877947a920b790fbc855e42c5e0caf271a916d415de0c6f2b2682cac16360b5b063d875ec2ada096d04668300416da0bf50f06858342e0a2709282a82ea43b824bd50b2c877a412aa09b3064e9393610a6764d8f2585fb2ac9b176d0f1a8586c3c760b3b065d92994ff49724d860085ffcdb1a0c7904f28f52416f215790b22858bc195e0aef2bea876fc3a9a6c8d0ab68e22c18de1d7b0bbd822843f8a3c6f0bd482cac195609b30ad99c9943d0e0853052985a8c16e60cf30ec182be417f16d8d8bff93636ed1a0aeebac6c30041a56161b06a0822841851598d8600855b471161d7b0fbd82284831b0b2b0b55834ac16d64e8d98b383502ed1b09a5334655a3616d63166b346c3004a92a0a5104e09ca341656628cb946c34ac2c365d54b146c78d42cd60bdb2e46c99542d216c8d8ea682d0c2ada1d7b0bbd82cac19565a650f4385a8a911b0c09047a9af04a0121df30ff98214c2aa61e33051987a242c52094539865ec361a560b2b0f038cc84634d730d840094c363ee2) (ReplayFast.packedGroup 6 0x435384aa85fb2faa71f1305b15754e146a7552b6a9c7a8c5ce60d22baa9c302416da1ea30fff82554d3c617ed0f3e876742b6a15490bf1820b2fca708010f258552c85c608530f2987e8413660c730f658572c10e63c6f3e90829647e3e1721046c87f54106a1695059a85cd4107215650b129e922d0a70c090f5185ffcd4260acd0b6687b341a1e1e5f0b3f8242417460be73f4987edc2cc24b92b5c9d8e4c10014b9384009364c10a663938fc98762c2d025d938f588555413194d9385b6826cc3d9615cb1e379f48414b217ed046e87d743faa09230b4a8250afd270a711d2382d343d7e16952489954843f2608530ee98262c3fea080d052187f42c52764ad1d9887a543cfa086905c187672e9271f930b298214c3ca615cb0b15830ac912764ad1d98879f42c4a0b8304c987f8abe27176d0f1a82cec197616510b1a88b0c2ad61d6b151887cac19561fad05c382fec3e4a6525044e857f46589751385b687a8c5a563aa305b182c4c2d867622a489c2db43faa3d2304aa928d282275f9d30865f84e10020b6d0ef98202c10a60b530fc98792c2f66552125215a84eb1c643a2a509c29641a426212a909cd03c3d1162138bb89084e14526012be09c20c45ecd5c13840083024802609b305d98214c2aa61f930f19828cc2d02340f157c9804e2c521e88a009c200418120b6d3e90829642fda0a1904aa87d74566e16810fea87e4c2ca61695059a85cd410a61e533f3c831cc1a6608730b58823643d1259e38512820e2d3c70b6d0530878443f521fd50b2c82554136615b30bf68214c14a61e7d060587d4c3c161f4b0ece828d43d8217f50ada50b8e10021e4b05a58214c16a609b30ea9954842d021fa90b2c5638e10026d630f258552c169608530f2982d4c13660c730ae5821cc18561d531d98954842c4a097d0b2c87ea42d023b431f8f85cd411b20838b6b1c2db4f4c609950530878443f521fd50b2c82554136615b305d985fb410a60a530aa9879f43f960a7305e5828e42c4a3b30bd31c200416da44630ae582f2c5e4608530aa987a542baa1f9305d985fb42d020a19052c5118e10020b6d23d1954842d023b430f4a85fb4143209c3052c8348c13660993042987f2c766147a385b691f0cc95a33430aea87db410d20b83284850e8e16da3e2b24d187e4cc95a3343042987db43d2a086905c18572ca12149a38400954842d021555041a5068e10020b6d0b30830d4106a1e95361a8214c13660a59046e85c8495114aa3847a9f90c3b4216612a9087e4c18a6095304298294c2aa61df305c587a2c814670a30fdb91b12e1470b4d23628be343d7d40a386009148c82461f170afb8343c161e1d810ab382cdc556227c53c91832c46dd60b2b05f5829546f1a16490b4a8fdc42bea092d04c65148e3cbe46c4bc91c78d42cd6096b0b75875ec3ca224250b485048e2ffe46c50b3f82f9c748e1fb6bb11c5fb410860b22b311db70cb446685d0fe75688e2ffe1fff0f3c9f90c2e7e15e7065f822a419f2179338119c70ae84727093ff25508e17d61feb0595832ac3c0e16870b7d8c732e0476023069282ebac04758430f515008e18020beb0ff582cac1956096b045593a342ca147c385b687e4c3aa62d2b042982d4c13660b4b3e9082964bb871f5d0bf65b70e3ffe45c30f3c9f90c901a173ea2e1c5ffc3ffe0c2f05b3827d42c5d71c3b0e19470eacea1fceb0e1c7ffc3cf27e43069385d5c181e1f9f0b5f82cfc183e173f045f8579cf1860bb705b79510cdb064b430b9787a942c2a083b362185aac12c22d00bc61c2dbca88647430b9787a942c2a0bdb041d82cac2d56159b062d82dac19b243030b2851d0ed77a4e353bde9410cb2854b438b6482624aa7a7554b1a1c30043af61f7b059585aac1a560beb05b5835042c920b1105285650e181227091a079ce0ca0aa1e892ec190e52fc87080105b6823d4d7827c430ef98202c10a60b530f2585ecc94877d21052c859642fda1fa91b905f10e10023be710955b10e17b620bb27415d10e2fc60b22aa21c7a8c16de154505d79610e64ce09a32f815210e2d92098930865410e1002169523ea85a0444aa3f1f0fea826cc17661d5504298554cd86a0bcb043490242e7070c0913849d6548707340f0f449760e2c523af8b6c1c29c4710e0b4d049f89c242d2a1fd530ca825543f52165904d982ecc10a615530f2582f2cf5614e8384008300416da0bdb041d82cac2d560d2b05f582dac1a821e5105a082c44810608f535e085a0477ce1df304058214c16a61e4b0bd99f48414b20a190bf65020e167e0c1f0b2457c0e16da3c6f1933826cc17662abb0f498214c2aa60c430f2582f2c2fda16c3069150c0e3d4a161505dc83264df594d038f8182b74190555038ae082b22ca071f1105285140ec4ea0b6ebc81c32b4c7fa4e030f0382c1c165616ab05f5820ec2c921f250b0a5380ee006161505ed85f6c3fb6083b061d82cac3e560cab0b55826ac17d6171b0bad858ec10f60b870535829ec17f60b6b047d859243c9250fcb801c30043c6a1f250b928592417d60b2b0b35825ac90b957fd8b0a82f6c2fb60b2b0f9582fac170e16490b168344ac7fb0c010bb6878d42dca42fd0b2482fac2fd61feb040d82cac3e560cab0b55859ac12d6179b0afd8781c2d0e0abb0b7d82e6c1176163518e68cb143ffa15fd056c8227414a23d9b382e50bf63c9265bd0595831ac12d60b1b05ad828ec3f760c7b0ebd857ec3c0e1d87287ec30042eda0a5105088270416920cc90f8882b847b761d6d065082a84f2fa1ffd0f818220c173a467d044e82bec2df61f2b06558296c3b360cd90bdc5e5f6eb7a1de9233e976f488fa0a7d0409822dc3e6e17050b3c832dc2f521fc51e618f1ba8cfb1e350afe87c0c11060813059e823343e1a1df50edd82eec3e560cab055d87cec2c6a7930a23ed76f414fa08130b82981f4139e2a5b0497581f618126bbd1a0787a241a6674213bdec78cc1a6608530f29826cc2a967db8b5dec7f4c146608530aa987e4c3c960bb33edc576f61906)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x882a08dc3024b036621b29095b86e2eda0beb04ad8236c19f616490f42822742df209250fa1875f4aff9621b840082db43c660d3304298794c136616530aa582964fa4262aaac0dc2004181209110512858a42ee21f710aa487b44f9d66deb04d98214c3f2665b8a3f5c300411a20b970acb85514fbd60d05059582d6a87d71f2b0bad5f7ae3e3608db221a5b7ae10020b6d0f51829641a4216810fc98314c2ca60953271a8214c14a61e530aa9831cc3d660b8b0439830ac3d161e19046c857d416aa1f5d041c87a3412fa0d2d05b15f3ae100254eb052c834848f861680aa75c5ffc3ffe09b30ad9876cc10a60a530f298302c2be61e0b0445828d419ea09b50f3e986aaaed70801060485ffc3ffe0bb5273597eac136615b30ed98214c14a61e530fc9878cc18160a730af98782c11161681051a833d4474e1e89048882894c3561e7d0434828e29cd717ff0fff878443f52165904d9856cc3b66085305298794c3c660c0b0f058212c11160a35067a9760cc8d70801060487ffc3d120a290fb885b042ba21eb50b5a825f410595fab84008302416da0a593e9090eac2d020a19069088e9c2fda17710aa5858a4638543ab860485ffc3ffe1f930b298214c3ca609f30b0587c2c1a660a0b067a828d4a42661ab8604824442c521f710aa487b442f2a16b4ab55c200416da1fd305198214c2aa61f930f2582ecc948562ab9b9085fb285570801060482db4b8160bb5399583204150215510ea887c2411121dd7051b82dc43fa60a330b198214c2aa60b530f2582ecc3fe617cb052c9f4842fda1f5d27195ccae10020c0905b693b2c122a0d15058a82fb413de0a5f05af82b7c16020aed04f687f543be60bf30bf987fcc1016085305298794c2aa60b530f1985acc12e616cb0fe5829cc3c1609cb0f79828cc179617b3052c8596478de702b0f6c827642b6a340f0f44858a49ae5702b860485ffcb79651cb0488857643d120a293ae585dc42dfa1ec904e49c72ab7970c090f51825f43bb20b633ae587a242c521f710f688250c617575cb860487a8c145216a50bb882b943d92171338e5c5ae43c3151cb8604820e412ca0a250bb885ac43d114ecb84008302416da5b0b2c6582aa43d5216f70f0785964136615b305d98214c14a615530f19829cc1466521304888289417b158cb860482db43d46628b2da59cd2c3c221fa90b2c856cc14a60a730fec82f642b7a09c5366956d2e3d461d630fdf9b34ae6970801060487a8c849609c5058f8782416127e1320d19592c3faa1e950b4a82cd42e6a568b3f998214c14b21f930f198792c2d020a1912605592ef4960a593e909322af49709b30ad98214c14a66c350539879f47f81424b840082db43d466cd30ade823b43b46604b264582964136608530fc9878ccac161680b025c2004ad1608530fc9878cc2d02798b0419828cc2c660a530aa982d4c14e609cb05d987fcc2f963c6f041a87f542e6a1695041c8250c2aca0b22bcc5c2004181223a70f4482444144a1629041c85dc414e60d210529856cc14b1568b8ee987f4c18e61df3041a87f542e6a16952979820e2c5170c0905b687a8c2b8a17bd36695322e10020c0905b687a8c11ba1721217185a042fda2f410fc98594c2b7a17bd04298794c3fa60c7306998d03c3d1209112cf156c2e16da1ea30ef685a0c3d06620b1fa29742afa17340f1d005742e10021f930b409f02c14b23c6f1f8f87fa414de0aaf0b77855143ffa1ea5043c8316c16560bdb0f03953542c29560b84008302416421721052c82ecc2aa60a3311d398fcac4171fa90b2c9f02e77e20bb2ae05c2db43d467df30af6877b42cc61e63051b82afc11ea400b1f15977244bd61df2a005c200418120a55041a877cc3fe6080b04298554c16a61f930f19828cc2f664a130b4058fce3d1216290bb85f7ce10020b6d32d9963ccb9e609b30ad982ecc2f66085305298554c16a61f9305e9829cc1466080b3e79823d4f8860c351f1582aa43d521695297985f64196a0bd8a979c25943f8a0a2537195f3ce101e77b2ae79c200416da0a590b2c8f1bcfa4216a90fd4965cab1e70801060482db4122a0d15058a827bc14be179f0fea823d43be60bf30ff98214c14a615530f198342c3c160a333ab987a24122216290b5a935ce2a921f70bab9c3024145217710f648572410e95973840082db43d4677b3047a9f90cd29215bd0ede82ef42f7a09630ed19c1cc2e4216810fc98594c10a61e530ee987f4c18e61df30fc5834cc186a16953c3982444f82622c0bc39c7ffc8f6608390512820b2e0e70801041a877cc10a61f93068585a0412420c74bbd9c207c3e7e0d3f2d1151ece10020b6d0f51823742e421681217187e4c2fda08530ade82ef43e7e160b047a826d2cb670801060482db419020a810aa8875443bae0b5705b8823d43fa60a3304298554c3c960bb30ff982964fa420835046e85fb2e5670801060485ffcd9a615e105f082a24108e1d47041387a9c3b4e16010680858241a1264330b309e8ccd66540b3852a820d2fe6715b305d98294c2aa60bd30539828cc107209650fe29b8cad6670b6d13849c8cc2fda095504e187f54106a1695059a938cc3b960bcb0be58294c2aa60b5305e9829cc17661633041c8f1bc12ca6e33841887dc29c676d53069187f2c1326085326c95e8ce3cfa08693e908b30c3fb172338f258552c10a61e5306398572c18563b310b12825f4107164338f238e91c169a0b270b4a89c246f1a092733e998b4c3c96154b04298794c2b960c2b1f7159f4e2eda155d04aa8270c3faa3f490ed089b04113a56d30ae58772c1796085305298554c11960a7305d99fb4c10b21fd9060c829f42d8e1ffd3ee85fb4e2eda1f99066e823f4538238c4ab69c7ffc6a626d5304158294c2fa6164b0456856c43b1962d385b685fb43cfa086928785b34e95467e133f299a14c132a0a610f0887ea43faa165904d9856cc10a60a53060587d4c3c16084b0fa591d4c3d8167538bae9b54a8ea70c0905b687a8cbaa60acd04e6856d43cfa) (ReplayFast.packedGroup 6 0x6f9b3fd35e19e3c0e0d073433c2cac19560d2b067d85a6c5b4e3744bfd3c302416da1ea33ed39929c159a09cd0b5a8582c3c16085305298792c17e617ed041e98762fb4f0b6d0f5185ffc3ffe0a830b4187a0c2b0608670f1b8563c3dbe15ff0eff833fc2c2e78bb0bc9827d43fba0c830f038341c16560cab0695833ec2d362da71ba287d1414de1fc504e882fe43d820af30aa98234ac94f0b6d0f519fc9c10a61e4b0fe585fb416c6083d0b619e382fe4f0c0905b687f4c3be661d9041e85fb4c976154abd93c5ffc188e09f505d352c9e10020c0905b687a8c2ffe1fff04e285714178e085704fb857bc123e171f064f85a7c3d3e0ce7040f827d42f2608f52b4d85a04132a78270fee820f4190617ed0f038341c3c960b2b06558214c1a560cfb0b4d85d4c5b4e1ec11ba2827443e8a1eaebc13c30d4b6220bf3052987d4c14e609cb0f6082f642ba209d104729e922ef8f0c0905b687a8caff655c704e285714163e169f040f830e411ea0c7339788214c2c7a083d3b265571e10020b6d0f519481cd98e0bbd0bde8258c3e7e08f53163831cc14e616730f398214c14a6155305a987e4c3c66083306258242cc8d61680b163c30e43cca1fd8be63c214c3be65afab663c302416da1ea3218382654c30e40c705668273412fe671b0ada858f4877540c78f519f91cc28e15a3055f823d4da8e45470fe9820cc2c660853052982d4c3f660a730be59cc842aca5a06b6a3c28a419ca1f652d038c7c489354547860487dc42ba251470429878cca42551478fff9a3c2c28f0b6d19e89311afc8f0c090fff8792c2a9608530f2985d4c18e6160b0fc5834cc10e60a0b0f6087a24e64215d126c385894e1e14c47abc38214c3fa60c730ef98572c3faa0c35047a9811c12ca70a0b023c5dc4681e3f81059982d4c1456168d36a955e1e18121f930f1987ecc181649f10f449361ca2c25f9b05f9828d414a61e0b0f5a5361e3ffe08f51a07828d410660a5305398782c109673212c43856d2c30f0c0905b687ffc3dda083d338d9ec1c10a61e330fd98302c3f961e893443823d4146a340f04198294c3ea60a730f058212c3d8273210ada85744b10f162504165a21e3d465bdb2d8882fccdaa60a530b61829cc16c6162539905dc1e3fd623c10655822ac5b4d7b0785b6877cc2b961fd50bae917c411ca0d22a183c200416da16810fc98594c3aa608530f2982d4c3ba61fd3063985d2c2b960873061582d2ce6421565297985a54b40e771b0bf6820f4ce367512ad03c2db43d4616830f418788aa40f080105b687a8c144a5007051c830e414f217bd046c87ecc10e608530f2987f4c2ca677faa803c200418e60a7304298294c3f2608333bfdd760c2d0157fb84008302416da1ea326bd8782412121629347d9a7ec177a08ed0f9f98dec11ea08530fc985a04132a5d8337dd87ad2d3f7080105b69abec19da0abf31bd823d410a61f930b4082654bb060a330aa987fccb5f70a550bea5abee10020c0932cd85a043f26165304298794c3fa615cb0b1598dec18561f710b1e85524912568fb840082db42dda1eed0fb6820f4c6f608530fc987f2c2d0209952ec1828cc2c66155305a987fcc2f9667530fea58dee3fa608b32ec187dc42da20b68a6bdd74ec10020c090f51919ec138a15c5058f85a7c103e08f52b4d85a041582156917a08792c10a61fd306399076a8cf70b6d0f5187ffc9f760bbd04b18768c3e7e08f5223d8214c2c161f8b0f5a826d42d2a082ca23dc200418121f930f1985a043d1209950560828a43d6a1f7137ddd74743c154fbb860482db43d465dbb05668273412fe0d3f338d823d42c7a09b521ddc5fb45386160aaeddc200418120b6d0f5187ffcb17616830f418260c2b460abf047a98aec10a61f930f1985a043d1209950560828a43ee2083305298782c2b16084b0eda83034105962bb8400830243fa615cb0f11833943ee20ac13e85592ee3ca60d3329095e2eeb6220922ac5dc200418120b6d32cd85a043f2616530ea98214c3ca60b530ee987f4c2b960d33061582d2c3d1217ed0514858f412d21f713a89820c2ba77080105b685bb43dda1f6d29ed8207c1a7e7edb041e96f6c8476168104ca82b043faa175d391d8214c3c661fcb1fc09b54c145217cb0fb882d4c2c65723b8fe98572c7ca61f70a11dc2db43d461f930b298754c5a5608530f2982d4c2d86175d0ee987f4c116615cb0b15830ac16961fd53a8982d8c132a0d3529798264cfdb21fe2adedc2db4a2c208350bae8b4aaa7b70801060487a8c11ea72db04e285714107a569b28b085a0417e61ff305608294c2aa60a7305199076efa720838bf6dc200418121df30ff98214c2aa61f930f19828cc2d021e8905608bd9ae5b708010604820f4ad36671b28b085a043be61ff305608214c2aa61e33051993a6ad1b708010f5185ffc3ffe1f4f04638325c159e0a4f0ba79bfd42a9e0b4f05c78313c112e08cf0b6785e4c11ea569b0b4087844132a7e5b041e85954da1a51613c868fbc43be608530fe59b54c2d860b630ef19d10afcb70c0905b69966cdf365f9b053e879f4f21a17ed0fee8792c2a960c8304298794c3c0e09070ba9834cc16561f2b0f6087a2417d60b8704e8857442d921f8f0ea7859242c5a1f25394857e6ef636779ab7cdc2b44e16a5d82bbcdc2db43ffe5d9b0bf6858f4da1a5161284882fcc17060a530f058212ce1e15d9b8fff8792ca14208530b129a3c2cb370801060482db4158215690bf68792c2a9608530f2987f4c1a665d83274dc7dc414521e88ab4dc2db43aa66bc105a9820f42c7a3254a54dc5adc14ee0977048b82edc116e17370f9b834f414f21e4525515926e3cf242aaa24dc200418121ea30629824cc14e61e0b0b4087f64132a15c50eda82b343d11771b8b1e8210c3b39671b869f823d49de17b1b840082db48a36163d0bf68792c169650a1042982d4c12ca1fd30ea99546e3ee2651b8ae885a028a375f1128785e46e9a06176cac8dc58b43e4a75bca48dc2a441591711b8bb68277417ba))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc090f5182b34139a1fbf043f82d3c2f5e1f45313389494c62e0a7d0f288792c142208530b05856d413aa09b4bd27c7a8cc62e0a430f258552c10a61e530ae5858ac1856584f0f1187b0c16c617cd3d475113e3e8e690f0f235613e5ce61ea2b427c2d3cd21e1fb6b827c300416220cc906a08c66c12d95f8f847e8220adf1f0b6d0f51857b414c66a8eb3c7c754c8f1f0b5305a598c5ab71f63171b308eb9a971f154504275ce3e14fa4648a9c7c5dac1356698ea1c7d963c2ca17d8f85b985dcc10a61e530fe9834cc931d658f8bb58965413560b8f34c7c5c1c4b95498fbb0787dc2e31f161904dc5463e3a8a166eb0c7c7d146a49418f864593a3c2d155e8f8f258552c9d1f08530f2987f4c1a66760f0bb85ea3e12fa1fe2ad47c7b0c16c56a8f85b687a8c2ffe1fff0ef682a0c2d061e8304c18560c2cc61e630bd38219c3c6e158f04cf87b7c3afe15ff0676877fc19fe16170bc9822a419f209f53287858fa8e1f0801060487ac42d621e890f19834cc10a61e530fe98594caa356d0f8b778551414dd750f843082e842d01650fa487825dcd21e0d3d0b675a43e11c23e22a487c29c4128a560ea887cd4945b4e1eab04d5978b2bc1f0d3d0b67875142ddd760fa10983022ac1f0801069e85b3c82ee45f7053787d14f0ce6267053e9603c14020c613a079303e5b4e3524ba07c7aac135609fb0bbe88b0c9a6d580fb2fb9ffdc3fa608530fc98d494dfee2da6bffbc20048fee430cb7fbc7aac135609fb11619bedc157d47f786048594c3ca60d331a928b69c3d5609ab04fd88b0c2efa1e2f269b941dc474e32f2b2fbc76846a4945f7b73b99bdccaee1ed51d7387e4c18a608530529823cce8ee0b8b0fe285fe43ce2158cb37bc200418020c090fe9820cc2c660853052982d4c2dde1f930f19825cc19e617cb0ea285a043c4678670b10829942aca08e5044185fe417f208fd0b6882ea43d1216c935bb8b69c1a8233051e4988d22d6ef0d2b0f5582cac13560c9b04fd8756441d622c30ff482abc682e0abeb2bbc200418121f710b688abe4fa154977840087e4c3c6658770b40505de18120a290b14971dadcef0c6104e8949dc10661633052982d4c19e617cb0bfc855943c455277860487dc4bb060a292e3bc33943d1240752d035d1de116608f30ae5875a486ce1e22ac3bc3024474e1f710b6887a22a0ef1f932ddb8214c2aca15cb2d035bede100216810f2a8abe43d621fd3189885632b76f1f930b298214c3ca608b30639821cc16d27320aedbd56dcb36e154f05a79e6daab6f1fff05df85cfcf36f63173504566dec62e6eb730db8229cad6e0be6b0dbdfadcd4120d26bf5bd5adcd41215e6b75bc5ffc2cfe6a09065f55ade2f2609f5355b855fcd41216beb55bd4adc2dae6a090bab54adefa6e4cb73c5b8343c3cbe5939069f532de2eda091d068e87ef49e126266bc5bda2dcd4121f9eb45bdd44c966e60b735048303ac16f0c0911e08f34c54f66a09059f9210c2c921e49041887a242d620a290eb852cde3d4667c105b199ba4188630babe9bc75143ede4502b69bcf3c412d94d3785b687a8c2ffe1fff284b900dc3b7a0bbd04b18558c134e16ff04ff85dfc102e1f3f051785e4c13ea0cf9047a9c8dcf32e08cf251bc34f4c935723784008302412221e110b4087e4c18a6165304298294c3ca61fd30585834cc3d120a290bb8857243d920a74a01bc200418120b6d0f5185ffc3ffe435705418598c3cc608670f1b8563c133e1edf0ebf857fc19da1eed0ad1877fc19fe1617055f878bc2f2609f5067c823d4d4ce1fdd069e9c25cfc2e09110f0885a043f260c530b298754c10a60a530f2982d4c3fa60c730ae5834cc10e60b4b2d0387a2414ca15650472833942d921771065887b242dde1d453eb39e19c14fa0883047e9fbc411b20aaf0bec824643bfa1ea505d4875645b7a6e1aa9abc5a04132a5afaa1abc5ffc3ffe52570fba823d41a4e16bf0b9f8207c1a7e1fcf0af3832fc19f21793332b9b95cf32e649b384b5b95e10021f350f089d24c2d0166578400834f4c62e70973f0b82d2c3c2235c0a92bc200418127797069e98c5c7a9270970f258552c1696431704298794c16a662970fe9834cc3aa616810b0887844118215cf274d5de5e100217ff0fff97c44b32e0bc7048f8327c3d3e0ce70ae78207c13ea1793067c95a6c2d021e113ccb9926c189d799785cc90c5ab32f080106049325c17323d49218b98a5c952e1df30ff98214c2aa61f930f19828cc2d025d83046093a6a952f0b6d061a96f6c673562978400834fc105e569b0f0885a02992f0c090f519c25ccc4616cd04e685c2410c67775069f5c25e7a9268daa84bc200418120b6d0aa8875443bae0a3705ab82dc411ea1fd305198214c2aa61e4b0ff997704c62f2bd105b650c5e10027e170f178573c145e082f0fe7823d4ad36168104ca989d416da163d041e85fb4f98e1e4abf0bc2db43d4677c70ade829f412fa1e7d327385ffc3ffe78170433878dc2b1e1edf0eff833fc2c2e0abf0bc9827d411ea6a670fee9899af02f08010bff87ffce9ce7de705e38215c13ee15ef048f85c7c193e1e9f06738207c13ea17932b4d85a043cd21eaf0fa29899ce59a3524bef3df39c132a45e730ec820f49dce0be732cd5179e18121ea305f987fcc14a615530f05828ccbb067edb0566827342d694ee78bff87ffc3fba083d32cd8229c2dae0d0f0f2f82efc2cfe57f50bc99899af9cf080105b685a049ace2e60ba73c5ffc3ffe68e6b273c5ffc3ffe4b273db39a39e3eea08f5069385afc2e7e1757045f8579c181e1f9f065f85e4cc4ce4767b96695022f6cf0801323385a043aa60b5305a59f59ca2cd43678ab282fe2facf0b6d3ab385fb49acf083d23335d59e2ffe1fff0433878dc2b1e1edf0eff833fc2f264166a8b3c585cad3615e6a0b3c2db42ffe46670fee820f42fda1dff04fa9899a8ccf6a672b4d834fccdd16a6785b687a8c2d061e833c5d5899e190642678f0385c1c165609ab069585daca8cf2da70b285919e132a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b0f95832ac13560beb059d832ec19f61f9b05fd85c1c2c9216350f889fd0465894eff93608a7042ca2096b059582fac2ca216490ab59cbfe2c5a3ddb0f9582e1a85ff096d0ab6828b411996cff852882cac3e222de2aa7fc2cac3c0d64ff84b582cac823d78ff996082942b1ff16c904c49044a91ff1e7939595c3fe2ffe1fff047f833e43fcd7f7f8bff8311c19f20ba6a7bfc2cac1a562da6abbfc5ffc18ae5a7f054f5edfe3fa60a330b198214c2aa60b530f2587f2c3fe617cb2c2787f5416460d230f4a82acc2f6645deacbfc26cca96a1e79052c5c5feec1e261b306f585fe3c96154b05a58214c3ca60b530fe9834cc3aa6467fbb079e9fe90fe0800ad3fc2db43d46607f0b4187a0c2cc64177363f87f74d51d6c7f84008248c2b9617cb042982d4c3f261e330b19921fec2be430cb83fc34f4cbbd507f96d38f34ac0ff0c090f519067cabbe0acd0b6687b34139a09090b8482e8c10c60be72cf79f6fc1a7a0b4f21dfde19ccdbd7dbf85b693f7cf73e0b4f29f785b64dd7e1fd305198214c2aa61e4b35c987fcc907e09550bf6859a4c0bd6ebf840085ffcb17e1e4b05a597c4410a60b5304d9877cc2c160ccb0ae58754c97aa16810b6a992fc2afa53390ada592fe2cd2613f0fb285962b17f0b6d231f8214c3f2616b30ec59ae4c132a6b3f25ea87a34101609c305a985fb42f661669331f5acfe10020b6d04aa85fb42cd2663f0ad982ecc14a615530f0582f2cc27e0ce5069182c8c2d1a0a9d05b8823042b69613f840082db43ee21771046085a342b6a0a9d0491598fefb72579ea31fc2db413661df30b058572cc7de1f2f0ffe920fc18aa095518cb85fb414221e950ada82a742d3a0b23047285962907f0b6d25ea87f5418a61e95052985fb417162b04a7efc200416da0a012ec985554d7260b8b04298294c3fa61df30ae58252c55f21fd5067287a5486420d22aaefd6e7ccbbf69df39af5177e16da1ea33c8f85fb2d3bf0b6d0aaa87ac47ef25e8f20c787a542d2a17ed0afa8270c7e92158cb36fd1d9ca21d46df860482db4a63e60df157c87f4c14666bbd04298554c19a609d30ec587fcc3faa1e950b4a85fb42bea0a192ec987c843b921f90b06fc2db43eca760f0f198214c13661df3052c87f541432339abdafc214c2aa61e3305199857ae6bf080105b69097c2d0209951fbc8255482be08530f198792c3f9617ed2c279857c2c660b530be59897ac2bf438306045057e18120b6d0fe98572cbb06340f0f44834cc16661e5305a98552c145617ed2c279897eb7e23b30a12fc7e4cc95a697519a15b17e1812605f2ec18d03c3d121e3304999def410a60a5304d987accaf3d605f8fe9828ccd77a08530aa985acc1766579f8f0c83162cf3f0b5304ca8b702f73f47672ccf56e7e10020c0928cf98c5c3c96154b05a597a3c10a61e5305a985ac43fa60d330ea99dfec3d11599fbc339899ca21e177d21ab5467ec62e1eb12f475067e18021fe106088311c114e0a5104b5875ac2ed60b2b0655826ac19760cfb05fd85c1cc93e1fdd318b9047ca71e5e8f0f58934dac93f08010604989d41a4e22c31fd88231c658a1ffd0af187b1c66866bbd3bde8d03cec1e530d0f4451c7e16da0a3d049e85fb2d63f1d7b343385deae63f0ce50bb854c7e11ea6bc1268f50c7e145a0b25044882cc415914d1f847a99b64b8ea1ff32c3088e9af23f16c30fae82d8c14b20c590fc192762c23f1e351f265047e19f622c2bf0fc20043ffe0b8f0bc7829e4107a63170f258252c2a960b4b2f478214c14a61e5305a987f4c18e6160b0fc5855cc1a66087305058754cec1e0a350fb89dfbc2d025d830ae887844cb366bef2c439cc82efdf08012f37834843c427a6f0fd287ae2d7df09950f08856d2e7df0d3d0eb354fbec936082eb1f7c5b4c1366160b05b68acdc2cf217ed0b2c856742d3a16692910567be10020d3f047a95a6c81de43570b4085b64132a72ef0fee834f4c62e0b4f0f259899c10a60a7d0b0582ad2e5df080105b685ffcda1a500905f987fcc14a615530f0582b2c146616b5055a823042afa1f71054e83394164540ef840082db43caa456f368694024eeea1df30ff982d3c10a615533c338342c3c960a33151087ed410ea1e950f1085fb42ee21d5d1f29515be3fba0d3d318b82d3c1296786705298220c161608fd0fda579be3c96154b04298794c3fa60d333b07961daf4df08010fff9073cf05e1da124179babc2ac22da731339e19c1a56172b045587aac11060b2b0f95832ac135608fd04b582f6c3af6097b0ff5827ec458620eb28d785dfc194e09d705df822bcc62e09450b1e855342efa094b201b97a3c185e0a53050082ac41a421e21053c926842ae60aa50f5c546be835e2fd51808506be2c920a511e789c13add5f0c09044b8233c169e1f470fc796cbc2db209450aa698c5c3c96154b05a597a3c10a61e5305a987f4c1a661d533b97922bc2c921e492909522be17d61feb0595832ac3c0e16fb116190d5c2c424022bb97c2004181216c90f449760ccb715b2f85c794e3ce65d4b2fb28185922e65f09450aa698c5c3c96154b05a597a3c10a61e5305a987f4c3ae616f30699830ac3aa6760f2c278294410020c090f8885c44e45e1e892ec18213c2d021621294a9008c945f09a50b245c8be181217ff0b64827243d921649057282fac12f20b2b28178781cbf1d782fbaa79bb3c871e482fbe8692e3c3f1d502f840083024128a083d0aa698c5c3c96094b0aa582d2c10a60a530f2982d4c3fa61eb30ab9834cc10e61d533b0787d6475ce177134e785a04bb061e8904e49c63ad39f08010b1083484a52a08a504dc5073e2eda1fbd31338333add9f080106049b33c2bc20be10fa385a9c2c026267053e858f4107a63173e048792c70220c38b667d933cf19e089730c78265ac99f08cf30c7821baf19f0801060496e3c128a163d041e98c5c2a9a1e4b0aa582d2c10a61e5305a987f4c11660c730699821cc3aa6738f26a79cc8412221e110f4488e9c2d014d4fb2cd82da2ea9f) (ReplayFast.packedGroup 6 0xb8d0edbad6861a7a585cead0c3005b6029601208f8972c16560a5104e0a8303b34391a10ffe8972d694208b70f9b82e343b6e16797d5064686176ebaa14f50876dd7e421f370f3cbba85f5419ea1e15083003dd430c01585082dec3ef61f2b0b55858ec10f60b6b0f268204da94217b6fd50c34f4d9a5baa185c6af2843b4282410f9b876dc3cf208f53669828f4127a1ed50eea91483854385410b2487a056181bca18edbafc841a7a6622f650e64843b42f4a0e650d06bd1943098950607d2862c9af8a0da50e9c056141d4a1851698d0c3d023dbb052882d241119f8a1e450aa285d14298a18be1adc83d143bf2159606a287a58258fee450e1c854e42f0a1f820a2403614316130eb67428618121f930b298214c3ca61fd306999f4137e43538f706092cbb3e43080106049d83c3d121f7111d39946b6e430bb56d80a9c04e25a8f80d390fc1058e43425f5d9061c863cf2177d0be76ec8616daad213b07bb4843fa60a330b198214c2aa60b530fe582ecc2f96584f052c9b54c6a620b230faea6903da43f84104006b48616da1e3305998214c16a609b30ae5828ac14b26d531d989613c3eba3ab1059166487048296017090b248760421d5305a982d2c2c9a8901212f784862c9aa121d960bf883824308012f37ab103fc4317cf0f3cbc1056c4289012b558d03b9c430c0142a087a059281b621c48083024ad56411b0fd49760c51d61658fd10c5ffc3ffe177f0fbf823fc19fe0ca705538275c2bae170f048f8557c177e1fe7601085f942e521e290694831dc2c920beb0ff5b830416560cab06178326c3c0e08ab0b7d82514190622c31075822bc14f2a0210fa7a40843fbdb021ba8782003a043425f0b40640861a7a154d72a0680865b4ecc40e010c7ffd3982098947e0bbf04128a0c76f7e0c7ffcd21e1e450fa763f063ffecac1063b9a43c3e9ef1c14120830bc3fbe29c10fff8220d2c02cdc12a9087e4c2ca61d5304298794c16a6174b0ae5830ac1696471f56e0bb7053b833aa70fd77b706118ae5c0d6e0c2e34c525cdc1ece082494118ae5c105c6834f4e385e5c1a5288bb342dd60c930595879ec1759d9c18fff87ebd13820b8d069e8ea9b13830d3d3f107c7063ffe1da1109082d841a560aab0fef82cac2d56096b058d82d6c3c0e1d5b06418972c14fa0c2f0409bd8043cf20a510508823241692d5410fd78b05c482e8e01063972b07c5828ac1d260bcb06149a55ded960d988da583f041238f64b06542e0c00f160e930475ce1d5305a982d2c2a9a6317212f673063ffec4c10fa79a43c18ee0945526085534abbe1da174a0693063ffe1fdee260c30043ffef7410f40b03043b4209610f22831dc3fbef0c185269c1fb61830beb706082cad4181e0c1c0a082fab41831e355700703063ffec9410b64a58042e7e1e4551a087ffc18ee8f41d2a09e4e3ee831e450fffa2d0418eea54165a0876844242712d0fef85cfd36830c4d047a834f47cb5cb41bc9ca150316831fff41a0a15042d9296010b9fa8d075a8216610fef60d063ffe1da17ca085cfd5a8216c942a06b5063ffe1fdf46a0c2934c2fe471f2e3a75506160a99410b82795062cc27df2d2a0c7b942bca505cc2a0d008c2c91f9418600b6c04e25a4e8ccca0c55143df1e9419a92aa5063a8a08eee4a0c78d42c920beb0595859ac12d61e070f2890a0419058141aa7f8972bfc830c9b05ac6f9063c2616130b0a825b410523cf0e720c5a1c3d0e09870595832ac2d560cfb068387a6d0c83cc4106417e9062ce21e710f6891c3b34830b6d0f518792c3f9617ed05c182d8b64830801060485b4413a23a00d120c2db469721ea2c120ca7044b95fc418699882e42fd9dc4186729d83c80ea0b22d620c27442d01cc418bb682d642eb2711b052e822732883425f04008d78cec1ed8417c20c5dc4c2be65b8ec20c7f4c2c66085305a987f2c2f963ee2f820c20043c96154b05a597a3c10a61e5305a987ac43fa60d330ea99857c2d01af8184f39cfbccbbd8f81fdc08972de6021e0704b682cac155a0beb768092cbbf703ed01494082d0535020c830441829f411fa1ffd2a33bca0410020c090bff87ffdf502aa8140c085f3c129e15570b1f82f7c107e1e796b00878f512021e4b0aa582d2cbd1e08530f2982d4c3fa609f30b0587c2c1a660a0b0ea9833d4146a168130d5b060615621e88c0c0f7a04112e4a37054b77a071d020d3d37c78233c169e7e1ec740eda04a7de0b4edb40c2db43d46a6010b4187a0c2b060a6370007ea062b9e17ef6d40d28dc189d9a8186008c59c5381aa818bfb875dc946e1776f940c593c3b3e4a370ee764a061802176d0f1a8350414a216510550ac2043c0e09070683af80416561f2b06558332411920b3b065d833ec170e0a7b0eb6858d4119a79310afe822743afa174306896c2063c6a411f064182cac2cd60a3b0fdd831ec2d223dbb04098332416921d6d046687c343bea17bb0b5587bec4585a7018ebd87dec165616ab05839047bb603096b0bb582cac13561707208f62c06c62e65def980d4e3c4b961e07068382cac19560d2b05f5829ad8202e5012a33bb4062e2e085704a88795c2dae17d70f1ba5406abbe1d56f280c30042c5ad1010ac087e05fc01b9018479833cc10a60a530f19820cc931d890185b6830f43c7a17ece880c592453820aad19579bf3382030c010ff082943fc030ae10b286f8063c6a09070f95879aceb01ae018b35825aceb018e0194e191c7bec03176d052e877a3ac0356ab2bb565806538264ff0b2869806cbbe0a2f0467879e4e655ba018600878d55002ac011398833ec15f616fb136082cac3e560cab04b5824ec15761f3b3281858d42c920aad27666b00618021e3512e594e3c3c0e29c10595878ec16760cbb0b1a9940c2c920aad308f82a84c469a80185f587fac16560cab0f0385bec4e6225caf000d69fc82ee09230ae585f2c10a60b530b199b43cdcee4976b3ffc300413825502bdffc5db42efa32c53c8d87ff4113a0ad91ecd50ffe3c6a096b0ab5875ac2ed6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e794418690c61802176d0f1a8317417820854ec18ec0843aa6425f05a982d2d12018831e818bc0c6189a09e6d818c553413cdd031f0189cfbc13cde031dbe88279ce5665a23049482ca42c920beb0ff582cac19561e070b7d88b0b6fa397d139598279b2fa31f290f338598413cdc7d18462820230fa30c010454b8e450b2209510ba88234410ae16d70bebb51442c8acc516490a1d442b2eddd17ee8e24042c9af040eee8c2db42c9a90d14968a4745d5a289d10fe9820cc2c660853052982d4c3c961fcb065985f2cb09e6d530591826748bbd89d18bb88200484be65b8e8e8c2394164591d1fa28b0743c3a31f710f68a7c8383a3080175688596418b21e790b4bbb7842ada092d73688214c3fa617710690b4083cda308010fc98322c3b1616810afa834842e42098cf568c26cc176608530aa987e4c3c660a33769064b4610020a016268af34413667b5f05d96f3462cb20c590472ad34484be615f362f8270cd169b4d185b6858cc16a6605f0be58e03b89a3080105d487ea4158216970fb887894d77a0b970f4b855143d4a6e390b026434616da0ce50fb29d83db8821e3306998214c3ca609b30ae58552c2cb20a59069182674bb859751840082db43f261e4b315561d47fca2d35104e8859341002b951212fbc105764216810fb28cbe3a6a3164d5c809f63c15f2b9510fb882594ec1edc410efc878cc1a660b330621831a410a61e5305a9822cc1366723b0aa5828ac8bbdb95185b687a8c3fa61633042982d4c3c961fcb0be59613ccf826d530591b054616c616c310f87f94610020c0944808792c2a961d4b05a58214c3ca6155305a987f4c11e60d330fb98754cec1e0af97128a49443ee20c230ffc85fe418d2082560c085a0324a309716090789462c9a5e8ed128c5ffc2c160ccb0abe876d378a31da10b2877147e082db11052a91c7c1069cc5185c6ad1452a01f451f820abd8368a316610eab7514610020d1759c882e34169ad391046b8755c2eae1e45069e85a5484be27091fb99548476861fd5061a85a0418aacb910acb82315df22d7a10b4b7be462eda1e3512e5878943c0e0907059587cac16760cbb067d85d6c2c6a09050b0287975d723089d0afe82dd397230a43195185f445585b391d8c88adeba7230b8d52c88755bc723164705e38229c134ec10105b585dadb60216ab04d58349c3ef617070641ac284171a1e2752c8c23d41a7a66c4c2c8f4644171ae9910b22829351021e991e4c8bc644122dc991f8c887915f921f1918f228e91b632308451d237464616da1ea34c48a72443c8a88117e48b0f852fc282910ade876f4177a1f3f05178e91c11ea1e7905a6856fc1a7a1695052a8de343be60bf304058214c14a60b530fc98782c2f6655210f5a829643c227072c148e40454fc1fc918b5b829dc3f6e86e0ce48c30243e1208890aab8775c122e97e105ab823d43c8a3a4705a687d5c1a7a1695052a8809331230801060482db414e216454408859853142b7110aa8875443bae0b5705b8823d43fa60a3304298554c3c961ff3238f977036e231ea369888258c2ac61f3f047a834f5f6230a55041ab6c463be61ff304298554c3f261e330519acc46ec1eed20e988c30243d46a7e10b4487824161217a306318207c11eac8110b6c94e3d0482f6e176f0834f4d7827c430ef982fcc3fe6080b04298294c2aa60b5304e985acc1a160c8b0f2585b2c3da61e0b042582b2c146617b33edc8200416da17ff0fff829555422082d0afab50443d2a09950bf6855f42d020d1135c982864136a17b53ff86a84610020c0105b685ffc2d2ad41105e6825b4125a0a5104e0835042c42168105c8857442cea1f710f7e87d9416ba0a58ea08c294418020b6d0bff8284413823ef106a0855f42c421f6d0b4e998fb9023da810ae7620462fde155705ef820fd0dc190118b5bb0f842b9e1e794bf08207c2fde8fe118a38fbecfc861da11efd63f86169a0d3d050f9f84c5f1997e1b896884852c01a7e1860487a8d0dc20acd0b66827341212170905d18218d7bc21fb71d2382e3417be0d3d7ef0b0f870482f6e110907f787af42082edef0c29c51bc20a4d05ef7b7863ef616ab05838972b1bc317ff5b7085b6504821da105efa62841a7e08f53bba91c7c127a1e4b042985b4c2c160ccb0abe82ad4136a099506887878611ea7775238f8792c12960b4b04298294c16a61df305c58754d4dc1f6e1c0a0834ab6dc3082f0f3c82f7c1a7a5b4ad370c2004bb265356c370e71843c0e0907068382c1c2e0e0b2b0f95832ac2d5609ab069582fac2b360c5b04ad833ec110e1e6b047585c6c3f36175b05c3829ec3d0e083b0fbd85dad7cc20a714c708a705f4c21da105c6a628331c3cf610eb68a7043b42e0e13c7fac38618021e3504c492173c1c34b2f5fb0830b4149a084d0eef6fd8751420c2d78208777d5ec389014a2073d861802176d05c6859443b42a12125978262551429d610466bc1051202c7210b3c82cbc3b4a0a5104e083504eb1a0ca10fd6821e42efa17250efe8344c2e86089cceb0c75352ac21fad041485df42e4a16150f918344b2ac30c0104b685d8c122616130609ba58413821dc1045c7a5862eda1f313ac687b943b4a09a5065182b643df20bc30b9c899ec3fda0be8df30ca70418021da11090876dd34c2fa6105c6a99841312d10118b3af8034cc34b2f0f9b879e5f541fa618eb6855b4155a3640cd30c2edc11eadc610eb68300414a20c2d052a827042f6e0d410bc685884b0ba0a3d5ed077186171ab5a0ce30c320c1106e7a105388e91c171a0b4d44308848416c20d2b0b959c4b44b960b2b0f95875ec12f68ca11e788fe8310c30c094120a58052f42ce210f24bde842bbe1ddf67d087a241a6635e30f298552d1201cfa185968c42459e1f7a1869e9470daf431e79366965e8613128f40f3d0fb285b34209896ad0a2e8504821f370edb879e4189acba1869e9cacb17431da146d08972d61421d7b0595833ec41d61db7062692a6b7b4308012c2e91c7c127a0b4b33cf914831b43) (ReplayFast.packedGroup 6 0x340f61a485a04132a615f1f61a9a2386930c090fc98594da14208530f2987b2c2b960d3377849d83c3d12792104a16552618121fd50b4a82655f492340f572492f543f260c530b298214c14a61e530459826cc3d660d333b0787a243ee216d12cbf85da53c931e190b3c859635c931eb1157cb8c2416e21f650b14b710410a61dd304d9a4c241061fa49840087f4c10a61f93064585a042bea16210f589ae4dc612092d0b649c9948046634305958592418f642fece24c20041812a0490aa8875443e12088905eb858dc3c0296710fee8293416e21fd30b198214c16a61fcb0be5bc123109308f520597c1266a627b7f2c278255534820b22d024f6e243fba471f0f258552c169608530f2982d4c3fa60d330ea9829341812340f7dc487824121216293d3f7ee264e42284143e876e2618121ea35f0485a243c120b090bd18318c149a8f097144826550711c3898f3c9f84b0713080153448214c3f261e330b598302c3c96e18925ea87fcc1016155305a9828cc179617b33edca26243ee20ac10b2c998fc11ca6ff0c4c4c33943eca0d23052c8270c3c31e189852a82554146a24c10b349817c3ffe663f359f856cc17660a530aa98212c1796082d0421bbc234d1308010fe9826cc3be615cb0feabca242cb20ac1391d85a3416e1f2898fb2823942ee2168d069178a2610021fff0b4087e4c18a616530ea98214c14a61e5305a985b4c3fa61df30b0587e2c2b96164b06998282c1696bbf1051a822b5611216950f4a8b21412aa2f40d844c2db43ffe1fd52489825541a2224c1778482a741086082d0ada7bc2612460b230b469cc7b1e130801050087ac42aaa95090b4a87a55ba12e30904298774c3fa609b30ae58abe416e20ce50fb2820c4164693098afc85963c6131fff06458762c149615f5045682633ba1308f534a48ef9c5e821df304e18214c19161d8b2c906542616da3b4317918f48c3be61ff304298554c14662af9067287d9416460a590b2c826752ea191098ebd87dec165616ab05f582dac965dbe09860487a8d20120acd0b6687b34139a087f0abf824242e120ba3043182934a7de16d97904b8784d7260d3f042987f4c9fbe6ebef904c200416da0a0104cab87841a7e6ebf0fe9820cc1466163335de8214c14a6155305a987cbc3f261e4b0f0582ecc3fe617cb0ffe92f5418aa095518cb85fb4142216690ada85964153ad1d0e804c2c94fcc1900985269977bc0130aad0ab6875ec3ef62d61059585aacdf9a0b6b06008c59c5ac18ff18bff877fc17fe0837064f8237c2cfe16ff0f7faafc597e1bbf1847a9af03b7e30beb0595875ec5215abf185c69577b97e3f0f10526b4b04100258ff577885e6566e208530fe9822cc3be6160b70f89068c11eab5f10b909c5fc55f1b5f184008302416da16810b298754c3ca60b5306998282c1696760f051a85dc43ee216b159209704dd6e23100f0f8c200416da09950560859a43faa1f71046ebf104ec1daef1840082db575e20a0104cab6c443faa08dd302f9b17c6402615efd78c5844df35baf18400a2bc41a4217212f479063c8dbd8af1840082db42ffe16810fc98314c2ca6095304298294c3ca615530fe9826cc3d660b8b069987a2c2cb2760f0b3c85dc43ee2340f7d20a35043c3215f5065f87d7411ba1e8d0496ac5c3e1e3fe710526acdc410a61fd30459826cc2c16d2c104008302416da0a590f3c87d943ee20ac1157c85a042ca61e5306998282c681e8d410f44ac904146aeb718aa4825242ed21e950b4e856d366e31f930f198322c3b161e4b3b0791c7cb1fec5710afa82db42ffedb1119e5832fd62e2092d2ec99ae4c97aa166921a9715c610020b6d0b4ab8744146615530ff987f542aaa095534ec85a0362e30c010ab6875ec5ac26343059587a04df99fe718526bc1048e3e0c5904d982ecc10a615530fc9878cc1466467ecb38c200416daf0716cd882aa42d52154705a385c5c12ce08a90bfb8791524e20b8d0526b91c324e394716138b11c41a6dc271e1f0a5f84169a177704078283c3cf208f5052a834f42d2a0859176182f5328e3a4717238fc6441a6da4718538b11c62cc298a10407823d41a7a0c590bd982d4c14aa080b041a7c1c610020b6d048a83454162a1fc706138295c3cae09ef052f82d7c2dce08a90ecf879141a7ae7b15cd885535a761e7b185c6b4ec4136e97e105a685e7c10be378d0ef987fcc10a615530fe582f2c7dc5d3b18604829c42cc298a10fea85e7c3be60bf30ff9823d410a60a530aa9878cc1a161e0b05199d83ceae61f710f44825242a9216b4dcd8ce91c136dd9b18400830254562170104f08322415120847052385a9c2f4e08a90b13b3ac43c8aeeb10526b5ac5dd633a470f236bac611ea3dc0e758c2e343c8ad2b10f23b5ac62cc286b0cb58c23d4b5f5e6b18b5a824b4179a096cc358c34f56562538f7060aaac4d0ba0926d558c972c3c0e0b2b3281b4403656348ff066374ac787c20cc70f3cb2e8345630b6d0f51a7cc42d061e830ac18298c2cc61e630433828dc3c6e15a30b0b822a42c7eb0b105c69be3c3c8ac8b104bba5f84157e33431d0d722c614e216617858c5f0dc001b0b1ef98829c42c8a166105269be3d31420abf047abec43be63f19104bb67cc70fa20a670b338339c17ce081706238791528620b677060bdb85dbc29b315d98c24a416521648cd98f38c4171a1e3504f3a24c43bce169539f789eb44e123f733a119097c4b963b431f158781c120e4bd565c882cac3e560c550fb382cec19760cfb05c3878942c6a99310fd6ac4c33263176d0bbe8344c3e86eb90c498c2d355c621e66d898c78d43bce169539f789eb484be270912e5954843faa1e07062a885335c631661383f738c66f761d6d0ab6b18c43cce164d04f3859855f01c6318538bc0c564620a2d04f3859254a821fc90ff89cfbde4631da17a186c8c63bce09e70b4aa88c3c46309891b20688c6180273ef3406ad0c43b42f4310fa485fc411420d4105a09d08be8637ddd0b246d0c6908624250b24650c62db2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46c4c34cc34ac11560b2b065582f6c3fd64a2f0b0a72a66190a267ac54cc34f48d89f2998595aca6612d616eb34c864a67f4421fdd77e0a52643b4297a17a4cb3265bc3208c518149294399331fff05c6ad263e933a5411c7d6d2663fbe425f2a90652663ffe1fdf0fffa9c64171a6d210462ac264124a425f1384aa465d2329e1906176c2663ffee099342e85cfbc13338fb0f1a8848416c20961069585cac11560b2b0f95832ac12760abb0ff587cec2c921635668c69c663ffe1e357a8ca950471f6212105b0825841a56172b045582cac3e560cab049d82aec3fd61f3b0626859242c6a6d211384a21242e7ecd19e594820a4c469f5198fff82625bc320c4d212f89c255232e919061787c44dc4225d706957a4663cf258e2d48ccf8ac9345c9198ef987fcc10a615530f2587f2c1796584f36a982c8c754608432b74778663ffe9dc0cf0cc28c4e5821f11630c8594442420d2b05958306c2f361e07550c718662ad6176b0f95826ac14361f9b0b83aa86615927f410b0987c0be43317ff0fff829c42c8a87e9050a82055d032177f047f833fc15fe0ca704eb85c3c3e1e091f068f8557c3abe0bbf0bdf87f9d3032fa210feea5fa43fbd98198fffaf9a3d03317ff04548299c12ce1567067382b9c2dce1ee705f385f9c102e0c17050b8585c3c2e08477bf48279c2cc29ba8fbf4e59c43fba09e74bf4c59852011e7e98fff8311c11520aa6c3f4ecfa413c2164705a382f1c184e08a704d38219d73521e26d9f4c2004181217ff0fffbc5a42e021f010440857843bc217e1064482a24108e0a470ea38771c104e1f27065385a9c3d4e1da70bd387e9c19f2179304fab66c43fbab1e90b308589b63d3a1e90b13855342e4afee8d0f4e7da4171abee97f74ecac42c4dbee9cd748228c3a9a1627323c82c9d740216950493a212411ea1df305f98214c14a60d0b0f05b9ac55d619ae993848589d109209276c74bd3a487fe6cff4974c78d42f3615fb0f039940c2c9217eb0ff58206c3e560cab0b55a8da319d3177d0f817d3a6155ae4e90595875ece0a9e4e986009c9943d026fcd2cf282694138dd8e98f1a82c9c119a1695063d829ec3faa0b2b06558315417d60b3b065d875ac2c6a4b2f6fb4c2ab43ae99f69dab48589c2a9ab2b15bb4b75a4164db7698b4a878d44e12378d0493b802487fef5697d3082fac2fd61feb040d82cac3e560cab0b5585e6c2bf61e0751b4c2aec2df60b9b045d858d4f7fddd699384a2124124ee00921ff8a42dead36cff0ebd6d5a64e621627067d85bec149a0b2b0655875ec3fd6156d7d30824b4124eaeb115e0a2123e2d31fff473485dfc19fe09d70b878247c2abe0bbf67346f9a63eea1ef50fef85cfc2cc2eda8e734f248515818e69ed348333415ae090f0b0f8597c18fe1d7f5d34859842fbdba69f96085f7bb4d3e2690f0a8595c3bee15ef0f2f87d7c3dbec9214934fcb04173de269e63487b143f2e1ef70ef78787c3e3e099f6490bcb043fddcc69ec34832a4162e09f705fb8343c151e158f6490a11a62c9af869f820a2c043fedd8698bffbdea412a21717042b8795c2dae17d70feb830dc3c6e09370b3385e4c13ea0cf94b3887f742c9a425f58109977c3aadf7a9e5d48299c12ce0ce70b7382f9c102e16176490bf745201209e6cdd4c7dd4901aeda904f372ea62ffeada90fba98fc4afea480d04fa859843bfe08370b478327c11be16ff76d4c2935b8a1ada98bffb66a42f261dff041b85a3c193e08df0b3f85bfc2ffe0a3f5cd4c5985e181d9a9e11485fdc2c9a86a97f5482a0c2c6e1e9f0b6f855fc13fed830d0d4c2db43d4667c160a87faa62aae0bdf0ecfac0842fde17ff051f820fc2c7ec6a90fee9097b2d5317ff0eff85bfc84bdc6a9867ca72a30d5317ff7a5487f7595520cf90eff820dda551caa98bffbb2a4df1ec2a96954c327c11be167f0b7fbc28385539ca90f4f85b7c2afe09ff7850672a6187e9670f654c5ffc17ae08370b1ba59c3e953e229067c8555c3b3e163f0600a54a42fde0bdf041f878fc187e8811699487a05445208010be1a43456a521daf0eb7855157e52bd2905976fca62eda1ea5064cb2ca41656159b062d8236c19f60887043c82ee415ba17fd050183364113a1e250bce95ff43f6276ace594c2f6c2c2a1e250492a8303a6530c01511482d041a8292c11d8060ca62c920cc9369b6f4a62cf26bbd0fb882b042cb209b30429878ccc2bdb52984e8ae5443ee1952984008280417be17ef041f82005fc520a190690a43442ee21fd30b198214c16a61fcb0be59613cdaa60b230f61a6903fc539e294868ab8a59c519e298f3c95aad2451ae29dca88cbe39c53f0410f58b1c842ee208e50fe9820cc1466163304298294c2aa60b530fe5832cc176617cb1d988316416460b830bb4648a63cf2411af114c5ffc147da229e81082003845317ff0b30b60a416f21579067c877fc106e168f064f8237c2cfe16ff0b17832bc149ad2c135de938d4ef7ab310ec14c200416da17ff5be482aa42d5216f70f078223c191e168f04c7a59c43fba0c5904d982ecc10a615530fe582f2c149a15e31d986df2610020b6d47f8aa724122a0d15052b827bc14be0b5f0baf82b7c2dbe0901058082bb413daf0710fee829343faa1df305f987fcc1016085305298554c16a61e330b5987f2c19660a3305e585eccec1e1f71794085b64b09e0b237ba4857e42ed1a9c985b687a8ddd920a830b4187a0c2b060a630b318798c146e15ff4b3887f74149af0b0f764c2db43d469c4904de856f43b7a0bbd0bde8258c2ac61dd704ff823b42dda1da30fd1a59c43fba0801060487ffc149adb11442487cfc2f86a6010b6ca55242aaa8b490fe9820cc1466163304298294c2aa60b530fc98274c3c6616b304b98782c109609cb05d985f2c2d0209955ba485b241412f7490660856d4179a082d05fa90ffd22120a510eb687c44119a16491890831ebee939e49062c6dd26181217910f44bebc42c220c690ada87f3412860b230532823942d721e19052c62d261002) (ReplayFast.packedGroup 6 0x92b3ea9600161312d7f8fffcfbfe413d60cab0bbd8d1ebdff32425040487dec169216ab05b587943aff30b9f0f22a9fe3cff30b450ab769fe767f20b7b0f95821ec1a7a8bf90b16b2fe42f1a0c5ee5fcc58c416198bf9c884b5e84179db3f98eb6828b419920c5f0b4a8e75c16560beb7d3087e7c2f1a08f5052a8eec39bf31f6346fcc30042ffe9f790520827843fc2081106088212418920c470b2382d1c178e0c2704538269c174e086704c085e043b12c1010bc9a7cc412d6156b0eb582dac2ed61fdd059587cac195616ab04d58256c3c760cbb067d823ac3f36175b05c3827ac10761f7b0b838789c3c8a8cf905c682d342e4e169576ac8de3484bea919748c8349c158e62350b92a6ae319f31d6d061685c9dd1f216950f26bb5642c2609130ed087ce4186ae91905637a3e62eda161304898304cf236089d042ea83e4168a15c6d07cc585410121ff1045887814190a1ef8cfbcce005cef28779062b82e2415ce1e4552a08ceec54f5e7798f6b85f9c6e7673f0c3bcc5ffd46720a670b338259c19ce16e705f38205c142e16170423ac1652ce21fdd58bc82d3552f20c4d0f229097caa42dbf15abc85925d2f24842dabcc58c4145a1d6d0ebd82dec16561f2b0add8286c3bea431f12dd7a5e74a82f430d4bcc3135a671c979847aa9a6312f31e3533ff9246b62f31de70b4a85e35a672c7390f22bb5657b724843443cbe9e42bce08f5673cdf10c3f2616530ea98214c3ca60b530ae5830ac16967512fd3ccfdcc84be74231da192f54aa42a91905a0b2e4412aa1f6704628789570f21ff12528b1f4557721649066882cac10362ee30bcd875ec3c0e16ab0508ac28417361f030f9c87ff415b1b8798b75827ac16560cab05f585dedf4c1887993d68fdcc84be74231da192f5552320b4165c8831543ece08c50f12bf6e5cf72bbb9067d82cac3af615fb0ec3a7ae3cf731e070b8382cac1356abb936606eee7c7722b0359dcb0ee557730c010695835042f6208e6d9dcc2dec3e560b874d5c78ee6706272ff05bd70ee616561d876d5c7f6e78a7208e6dedcc78d43b421fd5061a8315411ea15e71fb99d08c7686acb965c887bc42be21f670f12baae416561d7b0afd8781c3b0e9eb97a1885fac3fd6081b0f95832ac2d560abb0b7d822ed3572364ccf5cc78d5b5720afb0b7d920b43e560cab0fd682aec3e761635196285df4b23615fd2ede76ae670629ab98fd68f76bd573176d0f1a82cec19760cfb0b1a82dd43aea15fd0fd68227410ba179d329285c142f0e0cab0fad6b2e618023f733a118ed0c1682cb910fb3823143c4ae0b90518a22e416560d2b05f583505f4c208a12c6e622e618020c6b0b7583384114217f0f05cc78d5e8620beb040d82cac2d56166b0bcd82f6c3af61e0705cd832442c2ab0a10f9c87c0c2b720ad8e39cc5d342d8a2731323c9508c98ba0cfb0eb682cac2dd690597118bc8c3a6730b670f3c87914d9a5a339e4ecac1650072ca39649ca98e3ba738d390b7d9cb0419561feb113d634e7cb323e91113db94e42fd595398b168cfc3ca731f2b04bd8f3c38a730c010b24a1a6417d60d41059585ec412d63d72e49cc9b043c8a97a13910b966460c191398f1a85794168a16f104f88594467e2096b0eb582c4416560cab059d832ec17f616351f4d825d46589a6398bff877fc3b4e08370b478327c11be167f0b7fbc8e39473174d0b62bfe63e47317ff0f1a879141a7a0c4d4bd0a5aa44e12552119e5aa464197ee91916b0858bc2ca2096b0ab582cac3e560beb059d832ec143616497d30858d43e220b4d0edf85a54e8463f731da187f5597220c550637828c4694980398bff8768412c22121069585cac11561eab059587cac195609ab060d875ec3c0e1d87049d82aec12f61feb0f9d827edf3b21dff0ed3820dc2d1e0c9f046f859fc2dfe1e45069e831352d52270919e5aa464197ee9197d30858bc3de215f17a1882624164a1f111b1082b23f3b33b411fd08791479e2098952a0ab66393b30c010bb685ffc12a217510fa882344148e1717042b8795c2dae17d7061b878dc3f0217896a28ace443fba0b8d05a685d35a7221d57046b85d5c2d2a1e4576ac9097c7ee63b433a118f8ac97aacb91748c831542b2e1697046287895a9b20b2b05ad857ec3c0e09050bce87af42efa791aea6cc78d43e3608db0f6d82cec19760cfb0443858d521b24d550aba85d8c2bfa09990ee187614172d90d98bb6832b416ea15fd0ffe8227413321dc3042e85e743b0a17a523f563d662ffe0d370f3b821dc3d6e15b70abb826dc12ee16b7048b829dc3f6e0947068b8799c3c8e1793582c827d52ce21fdd6a2c8768514b20c4d4f2c879159ab2f858f6acc2db592321ea2e6acc9c2510920bb774ac8592487fef56905f582cad25d215e50b729e40cac5a096cf4acc3005c0120aad70ac875ec16566fcd0f409c993c2b30c0104b6b79641656611f05509c993bcb30c7b3d8a679664e620cfb0b7d82cac1956166b04b582f6c3fd61649552c87e14108a0cb7055b826942c2a1e2558706a967f0b2ba012c2e6296613121e450626be1643e22ec596e2c89c2510920bb721ff82943b8b308a32f5c82943d8b317c31384a2124176e43ff7ab48d1eba8b31e45622c82624189ab858e22cc313490863060fc2cf5e843e6db859a12f89c255232e9190f9b82c949dfd88598f94822a43ccdb0598edba816413cd905992128c86c3fe1a0598bff98fc5df320a3effcccdcec4782227b4fcccd7ec3ad9ef998bc9a3e643c7ef190c7ccc5d343c7e1e4546cc8848412c215f1069585cac11561eab059587cac195609ab05ed875ec3c0e1d87049d82aec12f616070ff587cec13f63b4116d0a76675b3209891e786b6662c9208293a2e636672f42959918306d6662c2a0c850b0265666e582e59994e08ab0416565f131d788fa43733317ff0fff85dfc11fe0cff057f8329c154e09d70aeb85c3c123e0d1f0aaf8757c177e17bf0ff3831dc2e5238010fffa4a643eea1ef50fef85cfc1a7aa6998f22b1a66189a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe40e932c79ec12f60b2b0f9582f6df98a172b16d36f196180217510fa885f5db0ca0d1706628238453821df10b75857ac165616ab067d87a6c7f628640ec32c29c4128afb24f432de19d4e4ae9c54432d9b7d1b49f065e832a4a94187dd0658fffa01955f4a15d76f528755b00cb17ff0fff8311c154e0ba75e528789b5f4b17ff0fffa2e95bd4a177f047f87c3c1a3e1d5f0bdf87f9d974aeba50f7abe5142e7deba5fd9282855f441cba58feeb6713174ba4c11c0085ffdc74a0cdf74d278e96173e1fef0befaf694c7e209e6ded2c7fdc13ce08a95662b56959b4ba72546d2c5944e59a770758d2756963a8a1d6ecad2c792c2a9608530f298572c185667c11d98766962c9242210b7d7a696142e08a931f8bd313134b82417b708b69b634b2da70bb0855841a56172b7b7082cac3e56097b665077a962ffe8ea50b7f8285c1152f2a4c752ef2942cce1567057387b9c2fce08170f0baea94b16adaa4dd52fc8643acddaa5847cbca95766255df0ed0a2a96792608e6f952f5295f28a480ce952fc864dfe992a58bff87ffc3dfe1f7f5e528305bf94b1fff5d926f296115209f56a5267296165616ab37626b2962eb29f4505ac632963ffe177f04fa8205ba94b17ff0fffbec94137a09a70beb82a3c3ebe0c7f0b7f827fc2efe0817067c85e4d0e4a154d566287cfd014a1d45067760296d63ea7255e28b6c4510921fdd3133859445b4e0d2b0b9582cac3e560bdb766269c9612d64f7f12ca61c97e43208cefd92ce005b649bb25f90c87d3bb64b17ff0fffb8c9417fe0cdf0f7f823fc142ed2050fbcbd313c64b1fff4892bc8642e9e0c9706678793c7a921f4f0f6782ddc2d9e0a4d0be1ae094abbe3ae70fc98594c3aa608530f2982d4c905e15cb061582d2cb09e63170691a86a416459125847c85f0c2a9af2250ea2855bd7c4b0b6d0f5187ffdf38a0a830b4187a0c2b0608670f1b8563c3afe15ff067f8585d598a0abf047aa28942f426a670fee9be3b144b5e0f70007c8963ffe8c25052487714178a17c7062b857dc17de0d1f044f8567c15ce577f0ed088b4b184b1fff6c128599c2ace1ee70bf387f9c182e16170f0bae097738a5a7eec12fa0943dbef9c4f412f7f143fbabfc558128563db389b025c812878ddb3899025d01282a0db389a025a3b38cc84996e4f7f0f036ff1610ced9c4efe2c30043ffe8bc505208590418920aa70ad38319d82025a7f04b5875ac2ed61da10595832ac13560cfb0b4d85c1d0c818bc58fffa0f143dae0b0f0bdf829fc16fe6b1f39f860f170b8addc50f1bbe713bb8b0c010bb6b5714135215a90ac79577c3b4247f0eae2c5db5f44262670fde997dcb4fd85c58541be716abbeb9c5adc7b6716abbe425f1d737a71654f60bdb1d39941fb138b37c10b9682d8b638b1e350b2482fac1656166b04b58326c3ca21759069c85a433d8b72cd067d82bec2df64843059587cac1956096b0ebd825ec3fd683290f287eb1675ce0c610bd087e4c2ca61d5304298794c16a61dd30fe9877cc2b960d33061582d2cbb6dfcc5864db310415f61f2b7662c25ed7c81acc5a3b3b6c04e25a5466fa62c5ffc3bfe1da705d3820dc186e168f0f478327c153e08df0b3f879fc2dfe0a17650282e64d21e1e7757a282e34128ae2292aef8eb9c3aa6478f4b5467d162dd20ae935506bd162ffe0a3f04a285535768a156d0ebd87dec165616ab069582daca8cdbb4584969577c3b423ae715a287b552d518b458bff9cdb3e68b0a711d236cd162edad945058e85c7415061fa70b1b8263c3d3e16df0abf827fc3c2ee0090b5fb95156a8b1ecf6aa2fc8659bf28f58f2a2f50142aee164d0f1fbe516128a9a452aef765162ffe17c35a228299c12ce1567067385b9c3dce0be7040b8285c2c2e08474622ba9143ada156d147d82ab43f9215e704f3831350c8a68dd0ff89ce943fba37bac322c799c128a09e7303fa6916b71e6274f522c75ec2ef61f7b0595832ac2d560d2b067d85a6c160e3fb10641b31043b4268dd0f338279c128a154d303f631163acef21959026d1163c6a82850ab6875ec16f6177b0fbd823ec16561f2b065585aac13560d2b0f1d82cec19760a070f3585a6c16d60b07061db1615fb0a163579c2829c5a40af21904a282ddc3e8e16cf04678225c189e1d770b27b80242a9e094f0aa6969fc3b423ae733c79ce93e70b0c010bb6a0e141082161d056ab7da5d60983859b9da6c13fb0b0c010bb6878543e2a089504138595c3bee15ef0f2f87d7c3dbedf694b0287e7b8b0b0c010bb685ffda80ac6850f0a87c54112a08270b2b877dc2bde1e5f0faf8337c3dbe0b81050e856ddbed209457d0287e7c2c2aa6850f2890d44173e17590aa687f74c4e9a6858ed0a49a38d0b0c010bb69519c195209a90ad48751c162e09f705fb8343c151e158f059b85564128a1da1423460a162ffe0aad7042877fc3b4e08370b4787a3c193e08df066f859fc2dfeca0549029a43c3b7e1e770fc682515110a16510ed09577c147d888585b585aac10761f7b1dbd875b3c10b89055e82bac1445f69b05790c825142a9e1f470b678233c112e0c4f0ebb8593c169e164d5d828e0343fba627504a76ec163b4255df04a766c171eb21736f582c32a413ee0bf7068782a3c181e0b77790c87914166e94050ed0a6d043fedbd05860085db5a80ae9050654826a42b521d47058b827dc17ee0d0f05478563c166e09450b2691fc43b42f868f482dac7c3ada28fb2607624163c2a08270b2b877dc2bde1e5f0faf87b7c3f3e96056a02856dc128a164d5b028e0343fba627505cf6d8163b4255df05cf658163c9e1e4505cfb181611ea86058626a2a63f40b1e353e108769414a20c03467485a43940b17ff0567b4815640b8df947ac748162ffeb404c902c20a4185a1d6d05bd87dec11f61f2b0b55826ac3cd60b6b061d859444caab0e0da02fc864159dd4058470a50166dd627c4f202c75b42ada0d3d5c02b25e43f3db8058556859246c420beb065582cad61420bfb0f038320c2f861ebcf002c7a8c3f96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0705c3827ac2d36083b0b2485fa42ab209195e9a829e41a5dbd35fffc82d3418be0cc30b4a8290ddab22c6b1fb9a5694d72a378d0fcf858b43aea092d0af187c9527ca1615068985a1414fa1df10668828357c6a0a39287887cd41386095511c46f8d79c6a0800ef1ac5b25a80a2c6b05a68317b9c6b1e6904b485a054482155504d88cb23cc6ba5d505a68317c2d2aec350ad782914148629c106418220c6a020a7d047e82d642eb21fe905d4bf0d42efa0bcefe1ac7f14f49e38fd4ad2943c3d86b843514e08320c1106350105ac8eb0446021f1b0ecc876e46fa98435c5ea8320c1106350105ac85d641232081367eaac71455820bb104d282cac62160beb0b0d8236c140e55a91c0685614776a69e0e7eac24941462dbd50b0a85f6c3fb61f2b065585d6c13d609050542877c3b7ab16850442877c4120a43eb0f7562f563c6a0907068382c1c2e0e1f2b065585aac13561e6b0b4d820ec2ed60b590bac879443ed2169104c482494709216850b0a69757542afff958e28592452420c82eceafde542b6d99d58f51878cc3f9689c57002627563f0a0cc57832856dba3ab0c010bff87ffd05aa164104f08311c2c8e0b4705e38309c114e0aa704d382e9c18cec1010bc9825ac3ad6176b0595832ac13560cfb0b4d85c1c7f620c830f13b8b543f0a0cc571928251bc5abcc417a2a82384128d82d58bff878d47002f055462a8299c2cce09670ab38339c15ce16e705f385f9c102e0a170b0b8785c108e09e7762aa715554aa68dd5aaa87f74157a3fb12421833ec15f616fb752282cac3e560cab04b585bac18360c9b05ed82bac13b60abb04bd87fac3e76b4310b24858d472860cf155aa8f3c44021ab558600bf5542f620d4106008d8843e4a1615056485a143f821558feaac300418e21ea1241682dd4694a0cad0ffe82324b261b555e720be5543c0e0d070595832ac19f66e28fcaac320c1106e6550595825ac19360bdb0ebd82d6598820afb0b7d87cac195609db0ff589885f98a17630ffe8784c2c26161504b6820a42c9217a50b428e50bccab1e7b067d9047d988227b10b4d832add48a1fdb5f206a9561a56172b0f5582cac3e5609ab05ed875ec3c0e097b04fd8fec4e25abe41064167157e8aa1e66f62ac7e14198ae3250f33631563ec6b454fa2ac29c5cec9b455fa62b4c5417be16270bfb85fbc2aae163f0ecf8755c2fbe1fef0ffb9a43def2a1db6f82ac7ffc19fe0aff06538275c2bae170f0f878247c1a3e155f05df85efc3fce690f063bbde56128aafa4dbcac30042ffe0b8d754abda55572a09410ba387a3c3b1e15670bc9a3a53572b17ff7eca82ffc174e0c37054f8337c3cfe0a173487859343cedfd958bc9b9654144e095705f78257c3dce0b9f6aca829342b6dd5958662823850e29e595e8ca8311c18cec10104b582dac2ed60b2b0b55826ac19f61f7b0b838fec44c41d195f818a3a5415c616e3049bafa542c9a1576df4ac331411c2d4051b9d88f053f321648c74af4c55d629f6958fff82bfc154e15d70f878347c3abe17bf0ff39a43c18ee0a4d52607aa563ffeef15594abf295e52bb9990fa76ca57d92a17935e4a8289c12ae0bef04afa32543dcdbc95eaa28759c118edf14f64ac5ffc17fe0cdf6502632561802176d6f8a878542e2a0c9504138595c3bee15ef0f2f87d7c3dbe09df040e828743c9ef2190adba0014173ee4050ebd82cac17d616495f8af9fe55429df15eaa287b3df629ef15860085ffc3ffe09410ba387c3c3d1e1d8f0ab385e4da62a1ff6c38aea8552fc9fb15eaa28325dcdca164d0b9b7ac563fde17df0eab87fdcd21e164d0edb74c573a2a1ec5042b827dc2c3ebd156aa28313b7a2bacc528c7b36933a2ba5150f2b82fdc3bde165f728aab3159b4a1d4504b779457aa8a164ed28ac2005022a0c8104a882c5c3f2e0ad7608a9a43c122e154d04a2ab314a12e1da11a92875143b2dc115eaa28225b022b0c010bb6b0f94195209a90ad4876a43a8e1f170afb8343c161e0a8f0ac782104183a161d0626bcf9416eed7e50ed0a2853542b16c904c4acd13142b17c30f22834f5c42a685d060778857902a425f1384aa465d2321f77460a82fac165615fb660ac7af44b958c158f1a8972c3d7a15fb0efd82cac3e561e3b059d832ec3f360ad50b1ab7da56fca1648e40ac78d43c0e0907059587cac17d61e3b059d832ec3f361635056a9097c4e12df69548c85925d2321f775bf2c5df5a011d7e594e0b9f932fcbfff9183079f962f861e45069ea2f943d7a0c83212f89c255232e9190bbe87ddb17cb250105fd7cf9747ca0cc5047091fc327cb0c731fa1829cb47cbe765059b70f9610020c097f7287c043bc217e105448291c3b8e1f270b5385e9d03ca0b99222785534128ab9e50ea28271b73cb43bf3c33a9c94124e08f50b2887684e59a0883047e8f96c14aa63171810831d303cbd5450fa37fb974ecad5450467875dc169e174f05278325d0dca0b8d7372829353609e6e59f7dbcd14148a1f8ec372e5d9414e2f7657e7287e143dca15e505a294175e68a09890af88b584604629c10b16a44e412d9fce5d872a639442420961069585cac11561eab059587cac195609ab0f038761c12760abb0ff587cec13f63b40cc72de4e5ff3226c11d6082fadcb32227ad872f8394f272dd397fcc7839642420d2b0b95822ac16561f2b0655875ec3c0e097b0ff5a76647f41f765a13a9ec344242ca38cbb2e6c15cecb0945719269d961732f3650b8b8243d598a476745b29e19cd63eea65313362d963a8a0cf6f9b2c31357acad565062b8787c48f61eb76a5287e15d0c9bd65866687b5c18fe73f1358f85f0c3f0a0cc55f12821dbaacb0c090f51b99942d9a09cd0b6b87efc12fe684f348782515598a0d3f047ab5995134ac16540b2823f484ce0882e0b2c7685f5898165ab4d90d5c3caa1fb5068582c2c10a60a530ef98252cc62e5008eb32c7f753d8a3fb0f332ef194d21eda650fc287515794a0ab6ed32de19d4e4a8864f532f49946a4a2da7069582cac17b6) (ReplayFast.packedGroup 6 0x3958c0e6c300416b217590b50a7b36ea620d40f766c30042ffe08090ff8830c4b3c20d40eb66c30042eda17ff57a6b53342c920beb059585bac193608090ff8ab3343fba57c5042e855642d420d4105a0878c418de0a4576ac82f54186a1e553d3c6b33618020b590bac85a8418420d40ea66c5ffc2d9273a50fee98c5c3c96154b04298794c13160d331690883cc18de9f4d0f75827ac2bd61f2b065585aac3cd61d6b0f4d943442eb19f4d8ff887f24c6f1af4d8600834ac11560b2b0655825ac2dd61feb040487fc42c9217c9042885f04c5199b4d8bff879dda40a094504a687de55f49b34d8bff830ddaa1a1666f1a6c5ffd671ad50d0eff8769c106e168f064f8237c2cfe16ff42a6879dda40a09450fbcbc195821a154d31f861537d09a0b990fbc82384d21e16f531f8ad135029a0d2b045582cac195616eb0ff59db142c91814d860085db5f49a850d040487fc4189a0beb049882cac1a820c9b0b5082d642ab21fdd042e95f13f49b16eb0f75827ac16561f2b065582fac2b761e6b043d875ac3fb6177b0b24a64343c6a086d0414877d42c2a265504288284c2d2209310b866d13613120a2d0b18820242dd609eb0595832ac3cf6177b1e78879b3d09b17ff056787915c09a09eb065585dedb71a290af026c78d52f1a212142868202417d61631049882cac2cd6096b6dc6af03418a20b790b4865e361a5608ab0595832ac3af61feb55c6b6e363eea480d430298fc3571b17ff7d30832fd8c0a0a3ed9c6c5ffc14ce0967067385b9c17ce0817050b8585c108ee98d0538ac6356e1a8d8d847c8fec5821a16fb04fd8780c12060cab04d59f3a43fd61eab346ea1433d31b1e675d528251411f2b03178326c63614e2b70d047cb043415eab68d0b75857ac165616ab0695833ec3d3668dd271463a362eda77f90b246da361802ea8d346e820243fe2850d049882fac1a820b2b0b50bf903d51b0d2b0b95822ac15560b2b0f95832ac2d560c9b05ed828ec3f761d7b0f03825ec2c0e1feb0bddae23413120a2d0b18879b4101217ad0649877d42e06a43165fc6e2362c92cf0d0fb0b22341052990ce446c5db43c6a16150bb1830b43c260a130b81877d41a1a085504ae8239c3fda1d59048c8300b9e1b1ff10be487f24f2f1b70d8eb3879158e1adb0cf386c3135d232a918e386c7dd4901a09e739f7b1a63b61bbc0d0ef285de4185a1d6d0ebd82dec2ef60b2b0f95832ac1a560beb0f358286c13d6850d0ed08279ce7deb50d0b2483134ca79b50d8b18a25e3aa1b0cf904fab0433ca1b7f7f3d93b04338a1b0a4d783261436d2420c00fc86c5f0410a1b90d8fff9ec9c154d990d8616879b3d21b08090fa48ff243cd9890df6acb39e3e21b0b4d13d66c4362ffe1fff0f7f87dfc13ea0c16e086c5db42ffe1fff5e0687874123a0d1d04de87b8c13c61ea70ad382f5c3fae0c8f0b8f85d7c10fe1eff0fbf8305c2f2608a919908781c16560d2b61068333de432167710908a703841b690f0b3bbd154187dbc0d8fffaffd4142ae7e96c0682bfc2bae1f0f068f8757c2f7e1fe7647abe8849d621e290694b6693b01b17ff045487ca510b20a6704b38339c2dce0be7050b8585c108e09e70aa6825151d49bff5dbcab89d591eaca757dbaabdd42f26cbf553fa857dc17ded545052769fd777ea9bf504abacfd43dcdbbf58f8bacfd42acd9bf5eaa2a3114192eb3f4e5fac2c3c12bed5450ba76cfd751ea0c010bb6ac9d43c2a17150f8a82254192a08270b2b877dc2bde1e5f0faf87b7c103a0a1d0f2782e7df9ea1da14d7aaebd42e9a0b4d0f788317c3c8a0d3d76ac85a5484be3f7319e5aa464768674230fcfba46597220bcf0ad787895cdea1f111ceb82cac19761d750fd698cf3cdeb164905f582cac2bf61e07660a6ebd7000a28f1720266bd62d92bf15060482d3418be1e45069e89c242d2a35e30fea9d08db1ea1e88fe7ac3025cff288f5550a85b24169a0c5f0f22834f44e121695212f8d78c768674232a9087a2497aad8f58ee88584412aa2ee2d47ae7dd5c1e9c8f5fe52b55d311eb1fff67baa7dd5c1eafca5063b783d794eafb7557baa6c142f26f2190f27ac9d33eeb0b77790c82cdb5eeba775060073dd618020a716abab29d5f6ea17935dbaa9dd62c821e416aa28231bf6eb17ff42ba6edd76aea1e1504138595c3bee15ef0f2f87d7c3c9e0b9f72ba856bc108a30617ffc82d3418be1695069e89c24e8463f731f158ed0d9721b575d93abd313aaeb1fff0f87bca53caeb17ff653abe5d50aeb1e8f764a7e5d61802176d593a878543e2a089504138595c3bee15ef0f2f87d7c3dbe1e4f05cfa69d43c4a30617ffc828c43e220b4d0f288cfc418be096b0fd6879141a7a0b2b76ac9097c197633cb0eba87e7b34eb0bcf0f3c87915f541ca758bb682c742e3ab544d93af4c543feed54504a7789d61802176d0bff87ffc1732d1d50f0a87c54112a1f1d04138289c2cae09570efb857bc17de1e5f04af8757c3ebe0cdf0f6f8277c17020c41040e828743dce179344eab675411c20b9f731a87f74157a98b50ab7aa6d43aca1765043285995136a09890f24824941462e9b505e7859442ad61d6b05b585dac3e560cab0b55826ac2eb609eb041d85c1c3be216150642b2a642c0a090519f882ea43b0608130af1828443e0608fd5cda8214c18e615cb051c8588c3cfaa240dcdac7a8c3f965a8f4cea7a6d63e229538d4dac9c25036a89b58b28825ac16d60b2b0b5582fac107621a30b24606d61312fff90492828c4169a0c5f0b4a8de343f3e165105b6825ac2ad61d6b05b582cac3e560cab0b55832ec2eb609eb0b4d820ec3aea1df10b0a824b43f5a0cb10b428321467e21559048287c442bc60ba90ec182f3d496a1f6d0f3e94244a1e229c30ae5692d616daa24119648248c12aa4e4d0ae5662d62b5e0a456f1a855bdee6a165104b5855ac16d60b2b0f9585aac17d6159b0fcd820ec2c920b250b0a87a9415b2b7e4fb9ac2f3c3f8a165104b5855ac3ad60b6b059587cac195616ab05f5832ec2e36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcd1f6077177d8ba1fdd14117b177f43a8c5d45528592318bbfa1d0b649aae4c62e1e4b0aa58214c3ca6098b06998fb0441e61f67582e85a6c19561fdb10d18239b60bbfa1d37528239b20bb0c090bffbe8743bfe1da7041b85a3c193e0a9f046f879fc2dfe0a17051f876fc11c21695778ea527493c21fdd0b1e98c5c3c96154b05a58214c3ca60b530ef98262c1a661d534b58b56741a5608ab0595832ac19361feb0b2485b243d1220f306379ba9415ddd59dd8ce82cac17d6d69d0b2487bac13d615eb0f95832ac2d561e6b0eb587a6ddd3a1758d8cec5ffdf43a166b04b58326c2eb2ee9d0b2487fac195616fb26d27ba76181217ff0b64943443d1220f3063775a76181217ff7d0e82fac2c9216c90f44883cc3f9a0c6f565285ffc1536169b0f95832ac3cd61d6b614e883a43be1c29d840083005f43a0cd10f18828341a824ca10bc1858842db216810ba0a8943293b17ff7d0e8291415de0c6f6f8e8cc14dd4a0c9b054d87a6c16561f2b0b5582fac3cd615eb0b2482ec4134a1df13e50878c49941df1dfd0e87f74f949ef1d8bb685ffdf43a831d052282bbc18de0a310492bac74dd4a1fdd2be285e7410bacfd50aac7ac77f43a0c9b054d87a6c16561f2b0b55834ac143615eb2ae082b23063b176d0bffbe87493c21fdd318b8792c3a9608530aa9823cc3ee60aef057ca04741a561eab0595826ac193609fb0bac82d64dd4a0ba90f8c831bda23b089d052182fe419d21fc522e160477f43a9e1d0b75a72942bd59e1d8bffbe87415de55c1198282143ec3b38015a0e6d8762ffe1e774576b4a93cc3b08150454b0434182eda1cfd0ec7ffd21da1d5eed0ec5ffdc43aeb6d045487ca4afea0a6704b38339c2dcec36cf10ec7ffc19fe0aff06538275c2e1e091f0aaf82efc3fcec8f5526085ca555d9b41d8bff87ffd65da177f0fbf823fc19fe0aff065382a9c13ae15d70b8787c3c123e0d1f0aaf8757c177e17bf0ff39c3fd91eaa4c1608687bd42e7ef2ed5576823850fda0a45047787ebcccf259591e49929442c9187edcb76b77b41a5608ab0f5582cac195609ab0b35825ac2dd60c9b05ed87fac13f61ff10b248fec42f925cc4eef6c3005d3da16eb0f75827ac2bd66be9059587cac195616ab067d879ac3ad61e9b1fd885d64d3424ca0f4f6c300410121ff10626b3bb5599a0c9b054d85a6c16561f2b065582fac3cd61d6b0b2495085f21a4ca0e776c7ffc3fba8d8d04df85a55675996ed8fffaca6416560d2b047783004b2b208090ff8830c44c0daaed8fff831dd15db094562867cbb63ffea940d976c5ffdca1ab34d75b6a43b581da1f8505f2b0435621a57f54676b54343cfe94ecc676f53b43cce58b56952753b614e2a96cca76c5ffdaa1a1dff0ed3820dc2d1e1e8f064f82a7c11be16ff6876879dc198af56d0567743b7168ad204c876c5ffc19bed50d0f73703b62ffec76d05338259c2ace0ce7057385b9c17ce17e7040b8305c142e16170423a19b5d319c76d8bffb54343d1e0a9f0f7faf5b516d9eb6d8bff82ffdaa1a1e16c5b6c5ffdba5a0a6704b38339c2dce0be761b6c285c2c2e084774c66f5b62ffe0a7154b6b543417fe1e8f066fb74b3eadb17ff42b6876fd105abc0d060a82f95ba59856d8bff82bbc168ae34d060ab6e358219a96d8bff8299c12ce1567067382b9c2dce1ee705f385f9c102e0c17050b8585c3c2e08470bc9a19b43f0a0be50662b0434dfea1f752406a181560b1866df1a68779dc4dabc0d1ea485de43c8a0b670fc68279c1a7ac3894936d097dce19e26d8fba9203415ea09e70f2685a55df9a3d490eb3b26b41312f06d64369a3741a56172b059587cac2dd60bdb0ebd825ec2fe21f490ba4880a43cd9c86d8ff89656411cdf06d8600bc6b5a75abbad0595833ac3cf60cfb1fd8a3eb4101215eb2cac85aac3d362058c7d6c5d25599a169b0f4d832ac2d561fdb0bbd857add21a1614ddd6c5bac193608092528ab3343ece1fdd0522aceb7dab2378ce9d6c5db41a56172b0f5582cac3e5609ab0b758326c17b61d7b0f038276c13f608091fd887d242e920b590f36858542d2616850bd282c643b72089d0ebe85c0b935bcead58d6bc6b63b42ecacd8d6ebab42c920beb0ff582cac195616eb064d822ac2df608091fd8ab3335d5b6679047373ab7a55a1ff10b75827ac2bd60b2b065585aac1a560beb0b0d833ec140e1fdb0bbd8341c3d363fb105aca3a342eb1d2adb46e87d841a560b2b0fb585bac2fe208b10692a1a6411cdecad8600823c41142c72d0fba9203415ea09e70f2685a55df9a3d490eb39a3741a56172b045582cac3e560cab05ad82f6c3af6097b0ff5a02b4948a1648c056c2625ee5a0a45047387d9c124a1615654c85694d4e1f72dcb9698c5ddab20c34cb96c792c10a61df34b5871cb7781a3d49047c87915265a0d2b045582cac19561d7b0ff587e35f4c227acc996c30041a8209e705a0879342d2a0d3d3a11774b62ffed50d0eff8769c106e168f064f8237c2cfe1e7f0b7fb8d343b7e9b4d0538a40b413ca1de51ea482de42af21f790f22858bd105a9e2d0ed0828fc3c9a1695069eb0e25d2320c34cf16f50b5345a1e356d168592417d60b2b0b35825ac2dd608097d1685a4418a1fa2d860085f0418a1da2d8bff883a3345b0c010bff878d43fe216eb0f75827ac16561f2b0655879ac2eb61d6b0bbd875b418260c510b4887a043f8217c10b8295a5415ddd42ddc16827ac19561d6b0bbd875b419920c50dc16c2024484a0b490fbd85aac16d60c50c416c7dd4901a63f10f26abf33205b17ff608687dd4901a63f10f2685a559f9a0acf77e6c79155f9b0d3d448673f36173208e16b6682625cf9af299069579f361802eecd0b7587bac13d615eb059587cac195616ab0f6d833ec3b561d6b0fed85dec3d36e9cd6ee682d642eb2e5cd4f66777361802176d0fee95f1410ba155972e68350449320c311cac797362e320d19042882324199216150f3685a4c2f49e9cd860085db5039a1fdd2be2821742ab216a106a0830c41622) (ReplayFast.packedGroup 5 0x7e1349367f6f62ffed73d608687dd5621ab90d455e87e142fca1fe55a0e82e35837ac8f56952a6c14901a57f505a682ed44f5a63f16a86877fc3b4e08370b478327c11be16ff59ee706f63ffee73d0662b5af419fe0ca704eb85c3c123e155f05dfbc19418edd6bd8bff95fd50d7ad50d6876879db0d7be73d05338259c19ce16e70b0b8211de0ca1e66c55ec5ffc3ffee73d5c5e8299c12ce0ce70b7382f9c3fce0a170b0b8211dcc3af61d057a82e35897ae98d739ebdcf4169a174d6eee712f7ae7ad2a57886a6c13717b17ff6b9ea7cf591eae61d240695fd4c7e2d50d7b0e877fc3b4e08370b478327c11be16ff05c6acf733e7be73d6b9ebdcf41732da1d639e7dcf63ffeb34d0aeb75cf63ffe83dd0f8779cf63ffeeb6d057f71cf63ffe17c36beea3295aa1a1ef5067f8329c13ae170f048f8347c2abe0bbf0bdf87f7d55da08e1062683005f43ac43d4b1e87f741a064eb10481832f42e7a1e033e74833ec15f616fb0f7d9f7c416561f2b065585aac2cd6096b064d85e6c17b61fbb044d8296c3fd61d9b0bdd85565ec7a16493730821443be20b1137847d8f7f43a16c904c49cc232c7b38017d0ead074658659591e49a3f74660acfdd0600be8742c920bb10ef8b08f42eb20b59061085c641a81c23d864d82a6c16561f2b0f3d879ac170efa1d0fa6824c43c1a090d26508e954ecc209ad1045710f63ffefa1d069585cac3d560b2b0f95826ac19361e070b03827ec70023fb10bac82d6411de176d7d0e87c641232089d052e965242e05cfddaae0821431fbbfa1d063d925642cf5d7dd8bff87ffc3bfe1da7041b85a3c193e08df0b3f823fcc7e2f61d5b0e82e34169adddcd9eec5ffda40a9b05056782d35df9a1dbec1eec5ffc3d1ed50d0ab3777762ffe0b991ea4b04343eeab10d240695fd42cda0a6d063682ed573ba1e8f04fa8559b73bbfa1d482ea329413ea0a6704b38339c15ce16e70bf38585c108e09e70ef385a5519ba1da1346e82bc43de296b1069585cac11561df3059587cac195608530b358306c2f360b5b05ed8786c3fd61d9b0f2598c5c7cb60a45047387d9d05ba164904d2830a305bb09250b0aa25e43d4a1f69056c85c1410261738c66efe8754cba8f5d069587aac165609ab064d827ec7f62175905ac82ea5e1ba0a4504739ba943ecdf0dd8bb6be874504663170f258752c10a61553047987dcc11ce0af9375287c65a23a1f66c7aec2005f43aa95d141187f742c7a63170f258552c3a9608530f298554c116608f30ef98262c2b96162b061587dcd2d62584f047382be4b2b2e55d0fb38290c3c46a2410be683094f51e0a0d05fc87d043ad1e55d8600be87414620925582e877c42f628e5d05748350352bb0c017d0e8291411ce1f672cac828c4124a1df10bd88350415d28e5d0bac855647f6216853152833eb1cbb0a9b0b4d87cac1956175b0fedad6634cbbfa1d6e2e8239cb2b23c930b2485b24d5720bb1318b8288c3be21e4b0aa58334410a61e5304c5834cc141a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa170b0b8211c2ef20b6751de8279bef7b17ff7ede831e4102a0c151ea49c3fd683a0b8d6a8682de43bfe1da7041b85a3c193e08df0b3f85bfc2c5e0a3f51dec79141a7a) (ReplayFast.packedGroup 0 0xbffbf6f418f20815060a8f525683a0b8d7bde8299c12ce0ce70b7382f9c102e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| neg 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 16 : Nat) ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214 ||| 2 ^ 251 ||| 2 ^ 253).testBit k = false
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
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h54, h65, h77, h87, h121, h142, h155, h193, h200, h214, h251, h253]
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
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b43 b60 b71 b77 b96 b100 b107 b125 b126
