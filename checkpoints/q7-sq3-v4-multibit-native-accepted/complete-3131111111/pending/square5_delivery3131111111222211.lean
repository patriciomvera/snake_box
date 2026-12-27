import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 96217938911367) (.fork (leaf 113811198828687) (leaf 120295719893919480815894662)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)) (.fork (leaf 114910844559503) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894308389))) (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 130303739076749))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 105015105872015)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 125907571875973) (leaf 136617030286625992909299906)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127008023060679) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 137221566956385805480247430) (leaf 1646665))) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 42336231399437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 65426780905495)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 122610110881991)) (.fork (leaf 135804653084887) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (leaf 123709622395033)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718491165) (.fork (leaf 139103322218653) (leaf 143871470702081848601379020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 123709890961617) (leaf 141302345441489))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15772475619) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419314385) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 64328208916533))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 139104664461493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 70926621139033) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4309353))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4260223) (leaf 4432411))) (.fork (leaf 4465183) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055)))) (.fork (.fork (leaf 4538823) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 10201292824)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff32df229fc0a80123463d6b906112dc568b27c823ff8cb7c8a7f02a0048d18f5ae41844b715a2cc3e0d716cac061e245771879cc3d6658e4503814f814fc6418458d196c4cafb85becabe096e050f196940ff20e5f075d03c381f2e07da03f7176043b8c3ff87604baf632cba9ce9c3e00ffb039a01d841e2c0f9f07dd83fd8c7023b9e1ffe655f039c039d81cfe074103a481c68bb021cea1ffc0fff32af99584caf60738073b039fc0e82074403a321d210e92071a321c991c1164f8806b9840b27b3bd0ffe32af99584cad0616f721c8ec0975ec273a70f8191c11ff6073403b083c581f3e0fbb07fb02c6b23ad90c8cabe656032b0825b8cabc8541c86362051d7764741e1f63650ff564816e59187c00af8057a03fc8397c1d740f0e07cb81f300fb407ee07ef03f1d0fd4e3b7423002c78c86464b8328fa2eec18342697460b817a40bcc0c16176b037fd0e008701438129cd01ad606b606b7035bc0d720d7a06cf836ac0dc20dc706e781af00d9c06d8036f036380da80e2706db825e951c0e43204738aa890a9c05492c968ca2c55dd943114f41012465f81c490e2a8d6b035c01b040d920d9f037d01b2012fee4e5420022b1808a20b3fa68364323274abfd429fc64951b211941108a2952e080088f7445b814a0119ee22145b3231d9c8640d9f4368a35ac1adc06d906dd837fc0e0c61ea43848275812ce04b00280217115ce20c5b08dd060e83e0370b0c9c264ce1edd08f74200211700828233ec9aa8a3b022908c651b3e86d046b581ad80db20dba04eb825184f3d90c846328d9f46b581b1411ee845c29ef0b06031d215240c3822112fc1b03f51a7c86a04350a331c199c0668069b01ab00d60069a21a202bec18cc8aff4312120bb21901418141e07c047b72bfd429fc6432324aa2eec18342697460b817a4182c0dff438021c054e680d6b035b035b80d720d7a06cf836ac0dc20dc706e781af00db006d40713825e9492aa382c8643642118ca40480da086d1435b035b80d940dba03729920d147604310229015090908d770119f6432124a88f787ff03fec0e680761078b03e7c1f760fe603fc29ce9c8e08b27c87f0ffec4d70ffe07ff83c5dc3e039de1ffc0fff32191906114fc0540080921988c3c4871247132389d0e2a8ffb039a01d841e2c0f1707cf81f401f760fe607f383fd81fee074846b581ad81adc06b8139d22bdc0af206b903608367c0d7807010364190fd163c08d6423538d3c1e6ce22245dd8f0a4c48623de1ffc0ee76e61214280b22096ebb030fff32190150414fe049530f123a3f218d8e007db43ff81ffe642671b28125409283af6039c039d81cfe0741c6b30fff03fc81fe81cbe0eba078703e5c0fb407ee03a3385bdb9a0892704b763b787ff03ffcc75a0fee07f781fe10ff207fa072f81cc01d740ebb078703c3c1f2e07cc03ed03ed80fdc0fde03a331eb4c2dedcd070f1225b80af407ea71da18eddc794040045b3231d9c7ae86c14361236191b0eaf0b06b581ad81adc0d6f0362837fc0dc406be037281c240da408f748f0025fd12fc8946041301290110c85c4448b82ed80a84860e4653052182002235908d4e3cc31112367d0da28d6b06b701b140d7d883a4d2ea2380e0308e731e2a305c182c2ed62847572e46b5835dc1bfe0b664a11a361d1ade06d204bfa25f94cd284a416eb297083b8a14280b237606140e0a1e050b8286c0ee287c06d2d8f6eb0f718814c6ca638031be2281c14f661e270f38ebd87604e39107ff03ffc0e700e76073f81d041d1c074843a481c6815ec0e8671c901ce9b96f730a08c18d1e1ffc61f0139d23fec0e680761078b03c5c1f3e07d007dd83fd8c7020ee7450f18d2c79b569e2cecc3ff81ffe07de70f8074287ff03ffcc6d60738073b039dc1cfe074003a081d100e8a0e8e074781d210e92071a3193e20187ff187c01e2e07d007fb98d5b1b0c3ff81ffe07fe70f8074a87ff03ffcc5660738073b039fc0e82074403a421d240e3588061ffc046031a3b87c00ffc0f1703ef62b387ff18d2d141c08a60f73627830dca150014f78ace1ffc0fff039c039d81cee0e7f03a001d040e84074403a283a381d1e074843a481d280e3406623193a281c14f60a1e028601438c3c4bafa473f21cf915dc3b026c4aa2f1abaec3ffcc60e61b9491a213900a120e7b718618a3d1ffe631b458f631987ff98c341d0c9799420021b151b1c8d6b06b701b041bb40701046b240e0c55c3fff15b589e91ad607121fed250946fdc3ffc76048af6074322c78c4d41234039e38b5916cc8c76456315cb91ad606f406f7037fc0afc11e0316d023590d848d8646c3abc2c0d6c0d6e06b781b280e0a07090369025f912fea5580252017110bb80bb605dd016250c1c85ac05fba3298242588890da48d6f06c39423b1652117011ee86c546c7235ac1adc06c106cf81c0411ac91e0c445046a4360a1b091b0c8d875785835ac0d6c0d6e06b781b141bfe07050372837ec0e1206d208f0025f9c3f025fe178c5f4d045d8e7e87ff187c01ff6073403b083c581f3e0fbb07f303f9c1fec620c4230189d5246889c70284989e0c51830fb047ba1b150d8c8d6b035b035e80d8206fc035e023590b608400420501048110e8b470881046a4360b53c06c34239cc4f48d6b06bb98a1408d4d4ef1b0d04004a11a3619b2c80d6e035f037ec0b6289060443a108022041b040df84b1e7604a73a458f626987ff1878915dc3b02457b815e44e748b1e02a4989a01e6c850905e361e884b7188cd11ce0b664a11a1b050d848d8646c3a35ac0d6c0d6e06b7835dc1b8c0dff035d01af80dca0dfb03691893c12fc897f71276236b1208b668200231d9084209660258822190904090602a122d79196c14b216cce23b45dd8d6411734097a4228810c49394100116cc897e44bfa21184cd284a416eb044087ff1888011ee86c546b581b041b3e08d6711122eec114c07b94507964b40ab48abb42a7328b8200210504bfc3ff8090a36b345dd903f51a7c86a04663833381a6c067408a0254700f72e2106e5c8d8782352245994e423dd091387b21ffc0ee76ceca14280b20096e04e75d4887ff03ffc0ec4e1f00e730fff039d373110a14096e04e797605c3c48591ba930b66447bacb9009480b5e42e237d48176c183a09d00afac3c547a5202ce1e282090886a02c8730836c836eddb0d64b6cb2c3ff81ffe0ff747f7a2be8747c2d9918ec8ffe07ff986e50b8005c102e1017b80c940c9603990399c1d7c076003c483e6c0fb807f007fba3fe81fde8e8f43310125422a0e1bd03cd35a2c1dccce41458d016545b80050903f2a2f1acab45314b4720ee66f5d07e587ff986510a82560530d401fe81d760f0f03e603ed81fbc074670b7b34bd4d2e849002495d2687ff03ffc092a04942c4c21ce01cec0e7f03a081d080e88074843a481d280e345cc46d1c83a190b22050ab98f605f30ab185bdc2b2615e70b101988c2fa6188477f01f18b4883c9a1ffe618330c023ab8c2f41d0a1ffe074e30bd0e77ad22168b91d3f85ea0f0c07d92d220f2f8200385c108180400440d17f58b4885fc42f61a16570add85970b7571c70aed8564c2bce1622cef21988ad1607942feb1858f0adc1dd9ad163b3aa56b28a20800881e040f9691039143ffb0ae43c3effac3c5eff541e04b4881e5616cc8b8605c3da458200225b81034040047ff03ffcc252881e0215011e408f40e36438e038fc1c9c072a072f01cc11ccc0e6a4737921650cc40d7a435f235f91afe8d6b06b7035bc0d700dff038901b440dfc0e1608f001845a98a8592039632371140e0a1e2e258e3b87ff03ffcc0fe608f707701ce00e720e76073b839fc0e80074103a201d141d1c074843a481d280e345a390743383c8c1e8e10745dd847811bfe87016d1c035ac1adc06c106c702c9e7bb41001c200870946b7036180da224df12ff0611707ba35ac1b3e06fc246e21c051adc0e27c1eb07122d1c02c9ea62c3ffcbd741cea1ffe0a07050f1712c39d42d9918ec8ffe304fa18480c2c0c2e0324019240e6c0ec703b283c680fa40fbf07f501ff00b7c0b7f0322032380ffce0d2706a816487e7c2aacbd740b271dd5601207753833915577aea1f9e85ec0c1e94c3d0a140d6b0383054ac0b6285b048a601841c1528a76050d8285c1eec8f86705d1420047bc2418111c8d7b435f326540d6c0d6e07a7a1b580da206ee02b0215c40c1084a1025f213644cf57d3c11ee89060447235ed0d7c86b606b701c140da24a9ab61cda392feb01f881cae078007c703abc1f9c07d403ac03f181f1e07810a62981803b743ffc0ff207fa072f83ae81d760f0e078783e5c0f9807da03f703f780e8c94c53030077187ff829f82024dc7a03892389d1ad60d6e06bd0367c0e0260710787971c03a343ff81ffe066207fd81cd00ec20762078b03c5c1f3e07d007dd83f981fce07484a6283b9d0a15752208008ffe07ff82c68bff0e0107029210440e400f1743c7039dd0cc580461ffc0fff301e81ff81cd4076203e801f781fce07486d872531420248ee743892389d0b220d6b06b7037680e03744a08008b664331180c10a8c0a8e072b03ab80f8c07d903f082c78ba6c3eaa1ffe601e423c811e81c6c8e6f242ca35e91afc8d7f46b5835bc0d700dff038901bf81c2c11e0a98b0fff300c81d28b4720b1e1d0d0c767008a19200c9207653009016407754287ac1d57f5afeec3ff81ffe07f843fd0397c0e600eba075d83c381e1e0f9703e601f681f6c07ee07ef01d19298a07716ffca4049aa4e5e091f8f0591b9a13d472ffa171c4b0681e621ffe5fea433117fb91cac5fe70e850fff2d2201cf10e457f961ffc07fe03ef59dd820022068b488079c2feb169101e5e0f2603caa3a7ed27568e4b9ac5cd903ac01e04298a05900edd08d7431d22aacbf6a84720289028980a280ea603aa01df81f0e07ca03e897f11298a5fc342c88ed7ad2207928a62909c81dae850a2fb4a286c0f648b0621600227c867a89df457dac3f0344c16c9bef48a860543815140e500eab03ab03bfc0f8a0fae07d783edc1f7c5f7b44b7109c88690850a02c896c441f568aef2fb4a286c142e0f6743de37e0d177647d1079fa1464bf1c8456048f0eb85113e5f561a6f3ae1444f834d90d388cc706670339819dc103d61398217e17ac18e90ab4869046932331c0cd00d5e06adc7dfad220f27846bb7d4d111e0448022481128112c0e9a075383adcbea894c5213903a590b22050a2fae04b4825981509022337d8111ce5cdb45dd817a604cc23dd09180917099337bd850d81d4575c2c33d469ba14c80cca0670118d5a441d3d3d47be970c764563019485fbc121411cf6932b858117b76e308d76f65a101410ac085702160216808e20e37039301cb80e620e6b2f66225b884e4434642c881428bdd48a6f053b0286c142e07256f89131fc08008e5a457797c811c1e8709470b235ac1adc06b806cb0366c0de80dee0368835feed6418450be80549030e015a50d2886954663819941a7c0d5e06ad103f4868831aa18ec8bbb08f0217a489000dff4380a39691ad60d6e0577835e80df80e17038b036381c4e088e4223323c80e488b060310815240c381aa842ce02d7d091805a4047ba325d10cc06544723217d00a3204e104cb29c2c2b4c18e98902405a16e083919b9b68bbb08f0217a40bcc0dff438029f644e680d6b035b01c9153bc8d9f0707013840be805f604bd2307d129e05fc0304226ad0caa9c22b4881c86bd725a4403cc83bac1e5c0f2f079303a7ef60473f8b49a8a0f0f215ebb6f5ea281deb8c2c9cb3ac73aab3bc850ab89705b244b717971092c092e0497812601d360efb078381e100f1814c503b3216440a145e8e45dd847810bd20dff4380a35ac1adc0d7a06c702239088cd51e042f010d00ef0de8f450d8285c0ef48ef7452317a4408643bba09c2051928a12734508347d10777379d11af48d7f4990a35ac0d700a1b050b837fc0e240e1603bd23bdd0c228610428c817d00bf81daa03bc21384148c04c948cf89aa844722178b9b68a1b050b81de91dee85192f310187013bc8689468b2331c0cd40698069d02bedd70c313808b204fc468ba331c113f0bf2163c5e562f26a3e582a245e090ed9059603f889d2d83708c5f050382878142e5c3f0ee108d7431d37881165e059802cc81d701fbe07f421a1b09c80a145b1103f422bbcbc4647d12de0904f9bc5a854e02fe018411c2c86b806bf81119932884341e14a15b9223303f67fd8413e42a702b6d1a5c8d2f4663819940d200d3fb9790bbb2ec3aeb7a0db5766084e414c52efe22eec23c0c48006ffa1c010e028d6b035b035b81af406bc06c702239088cc8f22f0517821bc121dd20ee4850ab95f3c292ec3a1101140e0a76050d8285c160c5b86041783b592f081026b9b68a0705378285cb976077403b903b59b8585b10076f22bbcbbb286fc437f235ac1ade06c0036281ba40de80dee0383035f80e14088e4223218410afc48f202fe0b9c40a9207696d9fddc3aedba35e91afe8d6b035c01b000dd206f406f7037fc0e0c0712070b015f80c22861042a4817f03b542e7103b4b76e80800840a045f856c00812858c42a7010d80b425cd218ec88e702d2ce508200376991c1e870946b5835b81b2c0d9b037a037b80da2088e42233767d091804891b32b9d38308a17d00a92088e422322178bb3c04319a733c294246103f516be8d3e42ce4d9a82002225c08980ebf0475976201d2e8a1e09160233d0d828d8746b5835bc1bfe06d2b45f050ab91b0bbb08f0217a44e6827d91e14a74585b323ff81ffe5d7442e08399c1fee8fef4747a198815f45a392e6087e5820023ff81ffe5d672ea4210401d768762439ca198815f45a392e650758820023ff81ffe081e040f8216c085c0479023d038d90e608e6a6b02901640cc4044546bd235f91afe8d6b06b781ae01bfe0712037f0385823c054c542c9172ec39642bd87434100116cc8ffe07ff974d50a8c0a8e03e301f641f6c87de43a122be8092a06622e9b9731c7d5416480bd953ce1ffc0fff2e9523c3d1e2e8e77457d012540cc45a392e578781ae9222aacb9940feeb78f08f75134870187ff9742914fc0541080921c491c4e8d6b06b7035e81b3e0dda0380974490cc4074647e3a15f2e3843ff81ffe07f843a421f994e7405922d2e4ed787ff03ffcb9a0dcd62e8101d21092a273ab61d0fff2e6c973f41d0c8af6b4730495139d16c44b47207e42e7122eec23c085e906ffa1c051ad60d6e06bd03638111cc8f22e7416b994e6805a54e8b0a1b050b81ed11ef6c995021907a1ae6da286c142e07b447bdb1f44932a1e86251c1321b7950fff03a2b73447e343ff81ffe07d043a023e3d4e7568e61ffc0fff03fc21d191f8e857c97b90ffe2e6383fdade3c3ffcb9760e8eb78f0fff2b45873cab45bafa87ff03ffc1fee8fef6e5d8e8fa07ea803824a82beae57c35bc0da48c661ffe0a1b050b81cf9b4b639fa1ffe0fee457d0e8e82d9218e91ffc0fff2e46a16e40bdc0bde02f8039981d7e078a03e703ee80fe20ff643fe03fb91d1c84e803311723912dc427202c896c441fac8aef2e47a29d814360a17b76b1321b6ff568b0f330ffe2e2aa29f80a80101243892389d0e2a8d6b06b701ae01af40d9f038081b20b8f45c7747db219883ef43ff80ffc86620ff50fff2e37a19881e1e07466e3815a2c3cc49a5c94543ff81ffe0ffb073501d880fa00fe703a4367652074059103f637180b7a88bbb25151dab4663219990cd28cc70667019a80d5806b00351103f60f643ff81ffe5c4b03ff01f781fee07f843a436765139d6c3ab88e568b079b81646de3c25b8139e0c5f02c897095142e5c3f43f05bc782d9218e9b78e861206130309c0c2a0764078d83fac1ff407f943e13086cb85a8425203322eee1a0d0a2a41ec33190cd28cc7033501ab00d4440fd60c30c7647ff9706d0a2c0a2e077f01f181f3c0fa70a85074087ff970600e936f1e0800881a2df622eec0bd205e62df696f48b81c87f6561f5c0c43b25bc7ade4170211ff441d91fdf11e0602d112044e6812d21657237fd0e00a7d91573a11190be80d6b035b010e85b820489060fa367c0d9c097a425b3115c0ff207ea43d222bbddab439bade3c1001b7ba881e0733839bc90b28d7a435f235fd1ad60d6e035c037fc0da20e16922f5bd743c303f790fe407f620dc274b820036f20102f6f4e8f2519e2b7a28f1bb78f0b66463b334bd251c406242f904b482a124378088d06122d6b103f48e303d670ed591e84204c76ad198c86664334a331c199c066a0348034d80d5806b0035141f7858316ca4b65a5b8646bd21af91afc8d7f46b5835b81ade06b806ff81c180e2406d1037f0385823c04bcf0308a18410be81daa2dcc96b5881fa592db675040042d9218e90be00fd66dbd82bbc0a9205694567a21780b380b5f42d2016940c1091fb5fee8105025f416c90c74db7345ef017c01fac8aef02a496dec0ad2885e111d0694434aa331c0cca0cc60673019c03b5751b618ecdb3e45dd847810bd23c290223222391bfe87004380a10d010bc0d6b035b035b80df80e17038b01af01b1c0e270310923c811ee8440423e0241810cc082f05afaeebd822885a102d2076ad192e8cc669e301951198e07be63c1a1ea50be80d060577814640a92271d02708a858266412321bbd6b5881fa592d23e896ce08f43062e3b568cc6433325e10198e0cce03df234d80d5806b00577c1e483f881fa50f6cda5b1eff0c7645a396c45166e08ee064789d2d561e06fc437f235ac1ade06c006f7038681afc070a03082111915cc0602043b83178117e16328900487915a1c89087ff03ffc1ff60734073501d840ec40f16078b83e7c0fa00fbb07f303f9c1fec07486ceea53141dceda7d458d16b9d140e0a1b03dcb6ba5b4f007ec45a38f56416be859c058301524b5ac061c207e9aa887ff016483f34142ad6fc1bf016be8d7a1bd224515088c891720950ffe0583016480fcc85492d6b103f4b54a128eb5970d3e435021a89198e0cce03350337c0ce806692139876ae753c16c91ffc3c292c96823dd08f85ab42d5a81fb115de36642d402a00d4a4c0b67061b019912b749efc0de1819941aae313e168f1e561ffc059c048301204167c09070d5422239228a8c2f030e035ed25360d6b29e487b985b323ff8177635905e14964b40b8a0b9a05cb96a000fd88b471eac82d7d0b381aa8430e01ee5b5128d6b036281b6411ee903a42408241c1af6bfb79631040046bd01b700df41145444722cf80a3c04126dcd05b245778bb602ad43ff8b4be07e6428501646d3bc3ffad39c3ff87b4407ec6d37a286c142e07b96d2d87c1ad33a2eec6b2085c52d34a10963ca47bf029babb86251c429246fda1bf91adc0d6f0368835f894542aac4f98429445eb275b82c88ea9d81fa8d3e435021a89198e0cce03350337c0ce806690ed5c27aaaca429582301d4f85b3231d91ffe5a42430b030b8a1001d2a0f38d68b2ce5d94587ff03ffc18be5a2b073b81d080e90da2e6d1c26238555c9fb837e237ed0dfc8d6b06b7035bc1bfe06d103850478248bc3ffc0e78d68bb3b505a502d821bf11bf686fe46b5835b81ade0dee06ff81b441afc59fe2d0316825b3b2d68b028501dd80e420f3703cc83a780f240eeb07939420ca9f2079643caa16448e929dab61be36b382002103039e5677a08008b66454702a3c0f28d68b076da11702c54100116ccd9d72cfba2a38151e169f0b150400420602d991ffc508320dc022391ff6073403b083c581f3e0fbb07fb01fb11dcea55804bd225fd0bb00bbb02e222f580fcc85916d6759451d9f0ffe079b36764b33765161ffc568b1e6d169f7a5559cf4360a36191ad60d6e0389037edfed44b1d11ac86fe447fa270863b23ff81ffe599b4309019200c920736073783b1c0eca0f1a03e903efc1fd407fc032201ff90e94d895433102c9c158c59a70e17953190b6285b046b5816810d8a0df6447ba1ad809180d7b088d1a7102d8a1670120c59a145039ceb8e75a14300a1c0f8647bb22f18dfe41001102c0ffe07ff9663d14fc1012433101d880fa00fe72c34874887ff03ffcb306597c428903aa80fa087404593873f83a9e8a0e1ecd0fff03e501d154e968b271ea32281ce7943ff81ffe5955039c01ce41cec0e7f03a081d101d1c074843a481c68b12ad04045dd83ffc163c595a4284964b4b2ba0e8760003c9a8360a36191ad60d6e036281c481bf736ca20ac86fe5986462f87ff839e9138c05097b7b55bd9b510ffe0593965410ea84e6a0ec50ffe2c4ab39041fec3d28450392bc50a18050e03dca2f18d4d43ff81ffe07660773a1dc00ed80edb077503b680ee80ed7074b01dc81dbe0e3b074b81ce91c7406622c4aa2be81556504045ddd92b82d935b7831d564700a12591f458f163c510cc088e46bd235f91ad60d6f037f4dad858f0f0a4b22b63c616343c292c7ea281c14de58f16c89823dd3f5c1b1618ec88662c63a22391ad60d7b46bf235fd1bfe0712038c01ad81ade06b82c6a81b580dfc0e1605afa8304167c1d6e192f58c44284963c510cc088e46bd2c7a01ad606d906ff81c48b1ab63c29b4c1da216cc8c764433028f8111c8d7b46bf235fd0d6c0d6f035c01b581b74070c037301bf81c2c20c102a122d7db1320c1f459f012040ed48b9613498c9785ab82d9918ec85a4064bb36ad147e086602fc94f78111c85c446bfa5e5dff0435e8111c88669b570c76447ba1b151b1c8d8f43642f3e81ad60d6e06b781ae01af40dab037e038181c1e07160380836a80e2a05090223362a116ae05a4064bb36ad147e69a618ec8b5f5bf42451514dc0652060faff8013740bdb44c301da5337004e21ede8768858339d287ff81250092a1cea1ffc0fff2c4603b9d1dd4076e439d2198815ed4ada1ffc0fff2c3981d210e940e86433102bd80b2a52eb46ffa1c051ad60d6e028481b040df80d8e02d8a16c1b0eacaf144739b8289638639c23543ff84e74585e03ff03fd80fcc85952c34229f82024941e25c93d2847ff0281c0a18050e2578a1ee534e21a9a45ddd310833114e482930583a4503829bc14ec050c028712bc508f81a710dd7816c50b609d4f4483012040c240736076383efc1fd407fc07e7a3e191eec9b6f45dd822390d7c8d6e08c7836180ac0858808d11cf202d8af4a92844169f0e7608f787ff03ffc1fdc07f843fc81fe81cbe0730075d03aec1e1c0f9703e601f681f6c07ee07ef01d190ee289272c05229f820248712438aa35ac0d700d7a036081b20b01c07ea6c0803f1d0af8118c39950bc62bba580d82bd103a846b211a908a25e66ae208aee02be015e81f8e87ea6bb902f18aee857ff4503d766abdca1460afc208f74362a1b211ad606b8036081c5411ac889b058f031d9aee60c97451f814780f488f6e51622283822f68cc64667a331c0cd00cfa034481a22b8c431d9090a57ba058f15f4c192e871246b5835e80d8206e10235288cc453414860b648a3f028f01e911edca2c444e3028380938117b4213033190ccc90a521740331c199c0cfa068301a0409709dcb426422fac7ac21306163d5dce0a120c766bbd01509af4a8d6b0360811a9091408f7436421ae00e2a0b1e2bb98325d0c9808bb0abfabd843e0410010c748c76436281b640e2408f7452b812280a50091702950325d08d487c044eb83d6d0c9806c246c321388095006b606b7036e80d7c0886420902098086409e703d223db9093804b8467d2331c0d0a0d5e0ea823219086c0bfe2a8b0dc74372a35ac1adc06c506c3221a8284d76a832aa2f8847381426bb6431d90a5209fb0e688c97abb422f18ae44117badc70bc62bad214300a1c07c047b722c784588917b46632dea17d3c6ff1163c0b3a5f69572f2b9829595147604520360a1b091b0ca23206b581ad81adc0da7037a037b81bee06ca06fb01af80dca070902a1250ac0afc05492b9c01e91a28e0b1e1e4d215692b74854c0311058985630219809088886459fa17e4aada0986a10b5723ae490c17ae5b06c1284757232b92228ec08a42232058f0f34510cc2254a10b0b1e4519117b4663219990cd28cc70667019a80d5806b0035102c7a6a7427180a32049c2508a13b909708c370b5e04eaa697a2eec998e56f266d295c11994e8b1a0ed3040e01f8ed37322f74af1047ba73a90d8a8d8e458d035ac1adc0d7a0380840e01f8e917b516ba56e90c4814ce445d87c0ab7403f1d2070cda506ffa1c051ad60d6e06bd0363891ad5b480fd4d6e32b652239e653c16c90c748b1a28330f2690d208d264663819a01a7c0d5e06ad90d107b728c6a4a6e830d9771d5b25163456ca4473932990a1c568e46b59189a5789cea916221438ad3ad6aa451d15af0ad7e8d7a46b581b14e65513981c1e5693297f04520ed302198203e8c764563035ed1afe86b6035c01b280dac0df6070b0121141820b3f43290c1f83d22eec00f8088bb2b50840e9399486be422911bc8362a35ac1af41444299d568e46b5835e80d820e0f2b4a01e917760221c0f81046a422e022ecab3c07c05db88f5b836287329284c40ea16cc8c7647ff03ffc0a1056024247015040a72053c053f95814ac500fee07f781fe10ff207fa072f83ae81d760f0e078783e5c0f9807da07db01fb81fbc074642480124811ee86c54363236391b1e86c846b581ad81adc0d6f035c036ac1c1e06ce036c01b780e32070106d501c54aae44d2f45dd840e01f8e884e02c894eec458887ea6b2335920192e85f923fd0c1f8603816a0eb7416c9098407a46a65827187f4451471e4f83d6d79b80409423221f017710082f0fd8211508c188cfa467f21528198e0668069f0356c7b9e85bc43110174012d528ba1ffc0fff024a81244124c0738039c839d81cee0e7f03a001d040e84074403a283a381d1e074843a481d280e3408f746c7235b80e02560b457b0ec09aadc3a1a1ffe5040697582eec1d0c884ea9e90fff071b21254398410011ffc0fff2af0a2078103e042a023c811e81c6c871c071f839380e540e5e0398239981cce0e6a4737039bc80b247a5242ca1988a0808d7a45dd835ac1bfe52eb03962213aa8ec235d1ffc0fff2ac3a1010080a0406042b0216808e00471038d238dc1c7c0726039481cb81cbe8731039901cd11cd607360200813a00cc40afa27fea2eecab82884e295b0e57aacb22c68ab78059227ec8e5784c39455c0b648ffe0583016481cae85492ac6216c91ffc056c05a38ad0c8bf64496231781c9116be859c0d5421864186c05bc4f21a33ed0cca0695035482fb856b4181410f60c1f4222a17e413340866110788f7aac98395d4f9840e20b224fd944c3816c91ffc05492ac50396915df3fa6168e2b43231785b087ff03ffcaa2e0fee07f781fe10ff207fa075d03aec1e1c0f0f07cb81f300fb40fb603f703f780e8cc7ad2ab5a15f00af40fc743f52213a9ddc1345136c183a0800863a463b35470aa5a884e214823f1d198c86666a938331c199c101206830346c0ce806b02697b09cc8688103842f2837fd0e00870155a9035ac0d6c0d6e06bd01af00d9c06de06c701119111c885e2a8f03d6d09c4040a02190110112d407a442428245c09121015451b814d90a4c0a46064321f010c9805f6064ba772c18b64a2e1edd506407e3b549c20244d2f45ddd4f4820021c491c4e8d6b06b7035e81bb40701081c1826821e103382c8d062858d14dd09eda54f4682ac85e87ff03ffca9ec8596075b81e100f0c07ca07d781f640fe207f207f3a3fac0fec0745433102be809d0274b437e235ac1bfe54fc442703f190b2553e6a9f054f92a660fc6881c4ee6aa66016487e341001103553b60b214ae60abc8dda4377235ac1adc0dfb9b5b0c7647ff03ffca98e8512075383aa81df60efe03e283e580f9c0f9e03e823e981f4e08ea032301d018f520662057d153491634537402c9153287c7d53191ad60dff2a6403e3d109c0b1fa9950605a9930bc6a573087b137d103894513d47a9870ac6320d06116729861087ff03ffca954888f074d81d500eac075c075f81d800ec4876403b281ce50cc40afa02741410117764d5d02c813db4a95652b70ea504ec9d970ffe07ff94fb80e700e76073f81d040e880e8e074781d210e92074a033113574a920c85e469f21a810d448cc70667019a819be06740334d46d87ff951280e7cd46b2a4422c680b2450791d0d0fff2a41a2bd87604d3bb1d0d0fff283b151d81d0cd3bb02c8950ad09c804e6073da39e9719c47c008130fff2975a139009cc0e7b473d2ee04719c3b86213981642753d513ca8b08fff273f016388e220e7e6469028589b0484e004e301388a5d68e7a473da37fd14740a4f6bb90fff074322c6ca10284e00272013981cf6cbc61cf50fff057702bd87604d3ca1d0d0fff2a1703a1915ec063a47ff81648a0ec52eb42700139009cc0e7b473d214643eaab8ce067d219f9770c0cc70667109cc1abc068e21a213c3d3fbe14da1556542a29dd8ec0a841418e91ffe04e00272013981cf68e7a65d70ee040a321f55424e0e33819f48cfb433f2ee18198e06650667109cc19ac0cef034001a140d3c0d07034714ff49d06844e0840b08850812ced1058d811840952086a041fa14d9135c848842a7032b82d1418e9148c04a81b65214d9a0948b1b023094f850812c8f64435089ac0cac05a209110ffe29dca9ce975ec3b02457d021381ff60761078b03e7c1f760ff6a777046124832255a9ebc2d99172c0b9a1ae1213491c5e8d6f1b5d08d742270239919cc8ce746638199419f4068c04bb212e90a5c09da09f50b1b9cdd06b6036c836e9348c235d0cc886664332833380cf00674213982399148e045609110bc602c8bbad87ff14e550a8010124331032f80cc00712438aa3fec0ffc0761078b03e7c1f760fe607fb03fdc1ad606b806bd01bf00d905399458d016481ffc07e6442702f18775a103a0fd9088e48b5016b90b4a40cea498539202c8538d87ff01e241e2c8f1a29c00780a99334e150c240ec703e903efc1fd407fca6e90ffe29bfa3abd1d7c0761427452b687ff14ce8a698533d07ff14db4a64e0ffb07dd83f981fec42904663219990cd28cc70667019aa6dec3ff8a6ccd35a53e6213a01f760fe6a6c907e203ea10a41198c86664334a331c199c066a035601ac00d454d1a1ffc103807dd83f9885208cc64333219a5198e0cce033501ab00d6006a2a68b0ffe07cd83e7d1f1c84e813e652eba994a3ff8a6800ffb07fb4d4e84130484827409f3094174bae1fee87e542744a0ba99594cdd0b241f5285208cc64333219a5198e0cce033501ab00d6006a22995216487c7416483f1416480fc80fce9a9d04e8a60d0ffe298022eeca63084e5027401e991ff6076107cf83eec1fcc0ff6269b485e87ff14c108682530d07cf83eec1fcc0ff6a611183d85250d7a037e1074a98321f481f7e0fea03fe121799edb4156a080ca0b0fcb0ffe075f01d851d8f4102a56684e8297d23abd1d7c0ec7a56d52f643ee03efca56c1f52a5e4861207fd14ad87e754b58a5da0f8e03f101f92973d4ba894174ada207141020fa40fea03fe01025198c86644334a331c0cca066a0356019f00d4405b25830856e9a52c85d404afa138a2af54af0a5a2d2cf43e901ff295cc3e380fc94ae6a59a8f9ba56d52b942f71410120708dff4380a35ac1adc0d7a06c701119111cd04c021887ec011ee843c0f5d07f007f514ad83f153a949d96ce9284455040481c216493e643ff81ff6076107cf83eec1fcc0ff62752949f0a52ec76803e0b413012ec84ba4fd801380138c0a6a07af21e99a4de07b967491088508ca8cc704ed94dea943016c908128cc6433231c442b74c64f46638199416ce0cfa03560355c189e84ba42e41bc382d92edc012ec84ba453501025198c97ce466381720a6f54984a4da0464693ba13e524ed49d509c515820b6484094332256e90cca05d4a0cb0a3a050b42bf82d92337d0ce4b93a1dc08331c0cd40cf706af01ab812be85d47b7305b247ff012a40958083b23b403d79857c046443e0a271c0b7886716749019a00f728cfe050b08b440f4c8a3a857f0ffe055582138a46c84e504e3813a01ff60761078b03e7c1f760fe607fb01e991ebc859105e30ee04719c3b860ed2c77d82d923ff8a3dc8408024b024b8125e074c077d03c1c0f100789078b21e301e34080602dc14101177604ba467d233f919fe8cc70334019a819b60ce60342834780d540d5e03388356c1a4e427302c88235d18ec8ffe07ff8119508c8bdea68b50ee0c08b207824473210e01dee847c022701de97b72c88b48e32470014740a1603110193017fe51f102a12371d1ad60712038c38c582910293c135e1de20b64d06d68df22a18150e0eab07c383eb81f6e07dc07df03efc100e0b6b05b7940ad1776059102ae21a410d228d264693a331c0cca066803350339819ee0d5e033d019c41ab60cff21398119508c8c88844c390d107b728c6a68df812e912ee84f90271095f84ed893f82d9218e9a35e861206130309c0c7c0c7e063f83b181ff4504045dd81644a2af20f60b64863a68bf217b817bc05f00320019040ebc07fc02db1410117760b0628ab81644a314d1911b8c277088eb68fd66453a19c5168e2b4303341125819fc1fb00f5d069046932331c0cd00cc60673019c68c0546207fe6dc62a2fe51854577ce1882a8a347d0cca06640673909ce753c767466fc235da2ac844802248237811be0ebe076381008a0808bbb28b222c6c118e8cdf43392331c0cd40d5e035751698577bdfc88e011de586880a9e24860c6a82d921644888688c742b60337d0ce4c7794663819a81a3c0d5e03573dbb8593507885e30235d0c74d09c42390289c0a28051507cd811b011b60c7b02c894485a265451a138cf4ee08128cc64333219a5198e0cce03350337c0d2006ac033a01a880a92055c454f0417d186c0c67463522c1e341415240b64944c4a6d853540d208d264663819a00ce212904535814d018d4897644bba172274ad42dd164c0549288522bbc7fd815804204ad9e40d208d264693a1538198e06680335046e40d0a069e0338833fca1be0b46a14b07c845a394339a1aa8cc703428345c0d300d56057d94368a1be07aa43028e4c416be859c287a225589d2a84ac061b50e1a873015710d228d274332819a80cf40d37067f8eb849f5e8976425d230d916c4e2c5083c0550061b013e835380c4f18cf04e2099f012a40ab8883a09a90434043d81ea909c404a909a90cfa034801ab08d10855c430e020fa760c16c908128cc643322331c0cca0cfa034801ab0a17e8d1f02ae2227c0aa28baa9d8305b243481000d8cd6855c45d3834fd716415467b4407c845778ffb02b00b6790348234991a4e8cc70334019a81a5c069e0338833fc168c21a90204a1538637205b2512da15c109580ba620260976846ba18e9a1088b2e0597816600b3207f007f50236808dc0c7a282021644897c8987284401fa18f840b06a10f0aef75b307e845a3c4da851f24978583507a85a73da182c88eeb6416c16940b6086fc46b5837b82d3e2c5a0b223bad8fc1504048e4237fd0e028d6b06b701bf01b1c0e2702d82ff68d1e43ff81ff6076107cf83eec1fcc0ff6a0c90aef4235067c12bf059105e311e4808128cc643332331c199c0cdf033a109cc08c884656486919ba387434f90d4086a24663833380cd40cdf033a019a6753c33e984e93aba09748cfa467f2331c0cd00cc60673019c484e622b808c50fff281593ff50e3c0e3f074d839d9092a429503c021424a0648b1a02c8d02ea817a5264a05a1d9aa05a4e410ecd084e23e8c88b82d923ffc150c0a8702a201ca00e540eab03ab03e1c1f5c0741424a90a540fa8850905e31405c9ffc8591a0290b1a280a02c9c76d4235d109c4d8802ae23ead0d208691469322bbc198e06650334033981a5c06950338909cc7c7a04654473223e808fc15a23a9e3b6a11ae8fff27eaa101008540470038d238dc0e620e6b024a90a541caecfeb028493fb10b233f623a9e38ea163405099fb10abb434821a451a4c8cc70332819a01abc069503548356c868805694a6e831a9171c2fba8f82391a8fa20e4644e34da382d9218e91ffe4fad46130309c0c28063e063f031fc1cdc0ec603b201d25092a429507e733ef116344341028493ef8164e1dd2109c0b26907b4fae4284021380b22434126c4120f59bc60fda42d8a2bbc0b383ade02a48affa720877487ff93b540e700739073f81d101d1c0e36028483ffc9ede0e7a65ec137b89f388491049308f7a7c5a2c680b240fff0743215249f20884e27c79146c9198c7a18cdd0b270e754852270511af4283720b61ffe1d2902d8a16709ef8073a67c1324100b223a1a92080fff07432213891988aef9cf14f1c07ff924101d0cc51b27ba0f0a4258e23de1ffe050c0287039f937f81cfa130e09c69ecd4273433a233380ccc06a021481217a752d3d3516344f5f02c903ffc1d0ccf209e4b0fff024a01244124c073a447ba1b151b1c86c846b5835b80d700e0f038081c5428ac4cd002c90e8687ff93ce109280491049301ce911ee86c546c721b211ad60d6e035c037681c1e0701038a818450c20945626684f10a79113c701ffe4f24039d33cc09e50cee69e4d0fff0286014381cfc873e5dd8212709e31217a1ffe48d707433146e77ad34d89e33215a9e384f1907ff83a1990ac917522f70fff058f03a199dbb24121a7c86a24663819a819f4066904b7a2558204c769c743412700a324f01242f025dd9a988cfa433f21494198e0cce06af01a38868814da1a7c86a046638333819f40d06068d81ac012de84c961a20269c29b43ffc1d0cbe0b5e8921244124c08f74362a36390d908d6b06b701ae01c1e070195e506fc46fda1bf91ad60d6e06b7837fc0ddc070a91f106fc46fda35ac1adc0dff03770158192fc15860800849527348205e727418e9149c05250643213040bec13269d5c4ebd46638337c0d5804646760a20ec081290a58cf5476044bb230d814d431aa198c0ce6069f0357886884ea74338219c90cca066a033d01ab87b728c6a461b4717867d233f9198e06680663033980ce20465444f4d8782d9229ac0a6842736476233990ce88cc70667033e80d5806a004bba25d90c6885c879a505b24663034f9e4dc16c90c748cdf43392331c0cd40d3e06af01ab8868821c41edca31a9190c8c4623e51f55424e0146419f49e8219f7058e022c9234890bc4d835c9d31b682a4939c5177e05e2235ea8b090a9c4296423433545dd48abba46913828153446bd15754e3f39d1485946bd235f91afec8792178835ac1ade06b80723a1c480dfc0e1604e3018450c20ce5342c901cb19ca80b271c77050899a10c7642d8a44a82d842d7d0ca4501e852a4e3e458d139210a1005919c0308d76721a23781d2c85093a9f4e410284ce368e7f01424e8b42838ea7c18e99c604e340284938d99c6e86417ae14dfd9bf70ed703b94da1846ba23781d2c85097ae108d742d9214209c02884e26c4138710890044903af01d65118e8aef066fa19c5198e0668069f034988d7a844e9c06c7d103d2a271a66841524157686904348a3499198e066503340331819cc069503389361d16762b3e0d208d264663819a0198c0ce60338cbc3a6fdb1f46446c3e381d5e07e203f24dde876ba2c9ce97d37799be20edf4ea7a1654163407e245e311f449b4c3d1a9bd28591214a87e2837e21bf91ad60d6f03854c7ca3e883d19138c429503f122f19f8041bf91ade070a0308b3664308536a51c1e870a470b235ac1ade06b8036281bf81afe4dba55a1936b5163447d1214a822392066848526df01e85138c4d3a421210a413aa0866646638333819d606742139cd5284274c7d835601ac00d45353a8fa2429502232223920e48b1a26d5b369496c431d90b6285b045a701698825c16c10b4b1f3e0ed089c69b453d719b490bc61e9322719edec239e5ae535866d0c2f19f05d366c3b751f44852a076843b722718163c0bc67b7b111d15af06fc66cb235ae63e41bf11bf48dfb46b581ad81adc0dff038301c480e0a0e1f0ed50edd05ce231ba8f85361a775c235e0ad848792441c8c9a388816c99ade42732469a337d0ce286724663819a00cd40d5e067f01ab8868809765edca470018d485d4921905b24673233a9198e066a067d01ab00d6409765edca4719868805d408e58c6aa3e892c00852a4d4d6148233190ccc86694663833380cd406ac035801a880b21353a11aec2e80473228de53952179eb04164269ec235d093805190faaa698919f48cfb5c670ee18198e0665047321a001a0e085f45f74c7d03d0a27189a6d34de0800840a9799485e908906a0615f233380ce808d76429922c0852c3ff81ffe0fee07f781fe10ff20e5f039803ae81d760f0e07cb81f680fdc07466666a12380a72053c029f0249c0920049203b8a23dd0d8a86c646c721b2197b00d6b035b035b80d7007a446cf81b701bb40704070781b781c1c0db6038081c540a1406114308251583b543b7407adab9c409c248dc03cc333401f8e9da7458d1337590bc8d3e43512331c0cd40cdf067d019a4852004644232a8adc08a8089b07b7227b913d4893704eba25bd129e140a99b6842480090b6651622eec07f4404644232a1f0108a8089b0281323644f742aac178c0591960f4c074473811f0998accc7028507718a62814243cc532600ee294c503cc31f44996c0fc74218822391af48d7f46b581ae01c2c0594233712d825801328d22f68cc64333219a5198e0cce033501ab00d6006a2235e93290994a1d801edd050e28530b1a7ac14c9d451d8143828528b1a05e33cc887b73326516340bc63b010bc645194c4e263d22aac990207986139016448fa207a4664392c00827cc7926223103f586f285323c1d2b43202d304f91436479262230f6ea3e8931f956872c020b220bc67a430dff03894bcf87e3b2f700f30c7d10218926510f48888e44e3035e91af686be46bfa35ac0d6c0d6e035c01b641bfe071206dd01c140ddc0e160ed5018451eb69da75dba02c683b384c520204a12a412de8937024e03db9147608a7963106695c67219a80d45217a080088d742d922d9918ec8ac6260903f1d97b80798421211f440862040964ca21e91111c86644333219a50bf809c606bd235ed0d7c8d7f643c81994199c066a06b581ad81adc06b803f521a180ce806a206ff81c480e0a06ee070b023993b54061147ada149410dc09ae4255016f10b8a2aa502e222fdd0bb40652055fa10548fdc76ad198c86664334a331c199c066a035601ac00d44059183e94bdb03cc2531484e40771428512f711556059125f5276ad198c86664334a331c199c066a0348034d80d5806b00351103f460c207c0450b90dd80fd48aef83ef0400420511f44979887a465e681fa98316c794607eb111886f28532051b9e0ea4fd8fc78200225b808152f060d8a8d8e4364235ac1adc06b8070781c040e2a061164748610843d4843a4ca223dd0d8a8d6b070792c02574ce3387f843fa20204b09cc947d2dd00c208e0f4384a38591ad60d6e035c01b141b360dbb037481c480ddc0d7f047ba121496c24ba696bb0d5e43582331c199c0cfa033301a808d7a86a6080085b2431d231d98fa22b430447211190f4887ea4413810d0087809170244827181eb6cb7c45ff017f89602cb8011320325d0c980c8646af21ac1198e0cce067d019980d40040942de210900952093a12df0b66458702edc0ac22aaa9602caf042b0a2a9816344a170587025aa5a1c17f096788e0f4384a38591ad60d6e035c01b141b360dbb0374837b80e0c06ee06bf823dd090a4b5e45038142039941dc696b607716578b1af820022d998fa22b43084e02239088c87a443f52209c0868043c048b81224138c0f5b573892cfd0bb4096a05552158516344a17253303db92a8a4a2e0f810b17455f82c6a58b4184595ce47d103d232bf10a104b0003f532ba5090a4b140223235e91af686be46b581ad81adc06d906dd01c140ddc3b7425918158257842c68962c840045b33285c157e8f6e42e701058082a2aa5027b328604f743f1d15df2ace16cc8c76421e0123009124b0b5738a19600bb32bb6960c8d6b037a037b89df42139f31c10011af40dda04472209c157f2bc290f22a0b081d282b8a2b41dc595f28a0795e31cca58d781b2195d286b8243c8a82c0e2a515a14deed961f8e8aef02c8cab3870721ad80e000e26239508f765483cdf85b32176895bac7d103d22271895b48a0702840c6bc3b8c23dd79be8ae695210485255883f1d95a404466421835e923162aaa08008ae6021e0245c091207ea455522bbc0dd286ea46eba1bb11ad606b606b781ae01af406dc03708371c0e081031036d038981b7c0d9e0447210489452cab2458f82f199aa4e6403b8c10010aa44a5704472111910bc0827021a010f009180917024492a611ad606f406f701c180afc2e71058b22c680b284a1703b8b29947b74371c1bb40561458d01650942e077165428f6e847ba1b191b1c86c8435b035b80d7006bc038081c543b54110211ae8485021e03d6d94cc154e03e0228580a84851825362199419f64a714667019d019dc427304732227a17ac19980d400409642f01090fd84235d0cc80ce70204a239908490bd29464235e11ae8c7643628366c1b760dff03890455d11ee9daa032d012141eb6896a946b08d7463b235e90d7c8d6b06b701b141b2c0d9b06dd837fc0e0c07120377023dd92fc1daa02b0a12141eb6896a173881821163405850587816500cb40771448da142008684a1707b7328b80f8095454343328b50cca089e91e70a160a0506866166a19940848481626c6150a18ecc29544750191808008ac602c9054ac0b62996902d0222391bec8827035b0376c2b0c28584ebc2c680b280771444f81870941e049c028c84f08344b2191198e04243aa10c764325032580ec00fef48a8212541c1e870a470b235ac1ade06b8036281bf81afefeea08008b66463b23ffc12dc05ec24ec217080be40be60325032580ec00b7e07f7a3a3d22a084950707a1c251c2cc06246b5835b80d700a1706cd81b441afe2616025f21119084204b6421e49948200231d91ffe49b724d8a1f3111d40476032301d01092a040a02c9065a4111c844644130209c0ac28dda4377237791ad60d6e035c035dc1bf6070906d3123380c2084be426e044087ff81e181fbc8745424a9239d3a5c3ffc926e0fee03fc8397c1d740ebb078703c3c1f2e07da03f701d199340853e02480124a490453140ee2850a24bda285c143607c047b7216408fa207a4428cc98f83082383d1ad606c5103388f7844f818709310c8f1617a30ced08330be20a3248f1619da1158115e1d50648b2331c09f0068985ed0b66455302a582e25018985ac12d2202d05424259805f403d222239088c8610442f010d00bf84965458d125a5251a37fe91b89da746d321ae06ef446300b64863a463b223dd090a128c4993010f0122e0d6b07ada150909c2051806530ded1192e84ec118d219540b8a41ff1194810250b78895b15949250c190c8619059d124ed0ba2acca1abc86b14663819a00cf20d0603410c00117dc186416740c9e49540c66820022d991ffe4926424c812680e9c0e77424a812f91b3e86d146b5835b80d8a06be06fdbfba82002205c923084910493014f811ee86c546c7235ac1adc0d9f070781c0648bd239e48252370308c235d11cc9d5046752331c0cd406ac035910d106334227a14c416c90c748d3e06af016f10c30321a11ae844e2033059202d8a16c10b4805a523e7a44c51ad60d6e06ed0383c0e0206114ed3861086630345c2a0e102619ce239a73a040ce727448ec0232a2319115f0be214d642735ccb0c6a85b32554863b41bf11bf686fe46b5835b81ade0dff037701c280c22bf9a0c210b6644bf225fd7fba0b9e0b8905950e94811a9258e639a642e11920d44c2be43350116085742d1c0b2416c21ffe0e86628dc82da43f070cc911e06114308217d00bf80c07030292240913e4888046bb226c911648af03d0a1e551d5e0fce03f101f90138c484462d5c85e822a88e6a45623a797fcc1d42914e8bc621a081e641e5d150e914ac4be1e5d05b2431d32105184c0c27031f483d8223240e915ce18cf16bf08d7431d22898144e051503cf21ea9088c888e421a0217a1634541481d4383d1ad71fda0f24bfe60f3d07804775aff9877743c9d0fa88f3f44e302f19fcc41bf10dfc8d6b06b781c2a2b35139190e8070a46b781bfa375c35e91afe8d6b035c0385a2b350bc489c88e0f4384235ac0d6c06c506fb1216490ce103a4563011d02d041001167c081790b7068943452331c0cca0ce6033842c782d922ef80bc216f211ee887a3dd10400442d810b8222c3ffc1d0cc84a7b7b0a3785e90d3e435132125198e066a048f8337c0cd31ce286831af611ae86a0615f23338115c51c27f44feda568647f2088d482d43d2a1e65138cfdf28e92c21e0633a1ab10d5c8cc703350331819cc0672211081ee914360a16079ba8afc3e143ffc158c3c2923f803a1d160c0b4723e111cd514de4804039e313fd901c8e0f4385235ac1ade06c506ef81bc80e240718037f023dd0ac43fda6406a301c196e8b0e0ae9465089c90c764707a1c291ad60d6f038901bf8192e8b3e16bf0fff04b70286c142e3917439f239f9123c089f1c9d04659ff0018140b888986337106c522b3238590d70acfa1af48d6b8acd0b0623f6a83423ef51b058fc2054923d0842948cc40796450d875411ed48cc7044fc66b85a3c604a3c9470e90e23b678593109c87b4007965e90b1f300b6085b142d2044c51adc070108e4010c885e2223a0d8a07121fed08f7837e21bf979508d6b06b7835dc1bfe071203850e6b822042c99ed042719f05c3ff81ffe04e0091a31ed40e9084e504e3815240f4cc7ae1ebd0fff02740139009cc0e7a473da15247f8518321ffc0fff03fc213a03a343ff81ffe07d04274074087ff03ffc1c6c84e81cd508d742a49182d16760b3a22e2230d88d108cc70673035788ce6239a7ab22d7e11aec6ac0b6505b263b321540083c42be02de215288f048cdf43392331c0cd40d5e035710d118584ed763aec119184e68ce64663830da3444235d84e6114063a58465866fa19c50ce48cc70334019a81a7c0d5e069301ab88688055c4635218d10a940cf6067fc71784578e4e82324fb648ec2c27346732331df654760e3aac33e8723689c612ed0791450b0790820f020f808c885342139a59204bb4235d08ca8464420f015240ab8869046638339811cc88fa047dc2f382d9218e98e6a8c260613831f8843c474045ddc2b68633a356d0d5c86680335034980ce4473708c9129008134066420f3718863b23ffc8e16851605178393c1f2c08ea023b01d01399a8dc7437221b991ad606b606b781b141bfe06d60385054241e4c8bc6238ca66e08b283bad776f3fe51e7d47148e2505b2431d318f82de42a7c0a924a2608128cc65db02ea80a25410258cc4854a8c9f040047ff82c188d82885b0217038d91cbc081b0222a35e91afc8d7f46b5835bc0d7006e9037a037b81bfe0706038901bf81c2c46d602a491ba8214a467822f7a396d0b380b4716bf05b242a49182d0b380b3a05afb1711168e0b67061b0396d8d108aef108d0d9e4754e054e06638b56137869c06177640fd62b310bc40c208d3f615f2396d2b6041b442fe076a80cca0454057781078106e2e710697815c10b424efa89fa4657235831aea08bc16c9177e05e20b7908d7607ea34f90d40c2be46638333808aa0cdf033a3077a340a235d0b64c68f4577884686cf23b5b02a70a00d0d208d264663819a019cc0d3e06af019c484e63db94232a760c08c888e6441d820dc11f4047e14f3215280b788c4605d3278a82a49182d16760b3a22e2230d88cee0cdf034801ab00ab88c6a420f029ac232519e00a9245fb0ea82331c0d5804094333298bdeb042bbcf15c331c19cc0d5e082030d103b068c6a4339219a835742bbc42343ff32b0105b2466f81a400d5840034232a157114d60ba77a4f05b24204a33190cc8c64f46638199416ce0690068f815442ae415b0168e45b445dd9181d12dc453202a4c63882d9218e9198c86664334a56e9198e0cce0335019e419f406ac035801a88868805bc4635231180ba80c8644bb212e90c348b628c6cc5b98bf7461d2319af566318d13fd8c5e0b5f42ce45ef85b3231d90df88dfa46b581ad81b4e0dff038901b588b288b96060fa1814180e0986064ba28fccdc42d991ffe460f2309039ed0c0a0c1f45cb089e11ad606fc8c233d5905afa1672305c13888c18c55e770d04e28c111aa8461b018662e24fa29b9143ffc8bce073c42a48f56416be859c0d54230d80c3245c422f7a16c91a7c8d3f43502331c0cca0cce034801ab01a3e06b01edd855c8ece81a400ab885b24d54230d80b788ba7493b0c7647ff82b1871f0448108f022d7d1bfe870142ce035ac1adc06dc037d01c101c1e0e2702a486aa172ba0c2f039f31725190e0c0702d02eed5120e0481025009ee863b2325d23028b3e0242bb5082d9218e98b7205bc42a8015710d2095724663831181abc321a1a7cc2be4663810780d20157211aec5825c7c1120416be859c02a49168981fa8d3e435021a89198e0cce03350337c0ce806697f610fff1cae86aa10e7c8c2f22c92383d0e128d6b06b7037fc0da2459444a3897f85b32ff7c2e242d9918ec8ac60308b13908acc865206b581b700df4070402d022fdd120e048105cf09ee85b3231d9158c45320308a184189c805fc0302915188aca456646b581b700df406fc038202d7d76e8059c03290168117ee85490d542241c09020b9e76bf0dff8a893fe5079d21388770245510852810250b648cc643332331c199c0cfa035601ac03c86097761a2016f10b9031aa3f6084a9067d2331c19cc06800342909cc09800464441b89aba28da2f1a2a1c1c48a2b43c791e3e84e1207ea34fd0d44c2be4332819a80d0c06690204b1134107608372222229684d742b181c1e87084385238591ad606b606b781ae00d8a0da706ef81bc81bfe0712036b01b980dfc0d7f02b102d7d8a32903a07ff82f1839e42d9918ec8fff081d01cf10a92395d039f313fd147405426282a1814180e060204c30325d0b8885f90252899f913c215d90bf004a5048b841bc26943ffc7fca39ea11ae863a47ff82cb8165e059802cc8236808dc0c7a03a2311f10ad80b47223f912041e5cc4be44c39136885e244e44707a35ac0d8a40ea16cc8c764308a18410bf205f8060381808192eb7e30b890fff15a1912f5892c0f5a5dc087ec109c404a9067d233ed198e0665034001a1419b406950260010c0898285fc04d5226ad14bc083708c90c1f42fa0152456b4ff947a343ffc130e10a5224b03d69770204e22252217f0894e8cc7066d819b80d000685021c01300135684d6425402978116c11920cd80cfa034a448982d922d99183e8b96113c235ac1c0c0bdb42e8016f10a920c36057fa767469b42d99158c0605043d8307d72620b9602fc82d7d44f08d6b037d0edec2d0416c91ffe1e430271016f112ee85c905c7a26ca1bb2ad488f042eec178c43761e5d07e845778ffb0081285b242a7111846cf228035d6c81a411a4c8f2e4663819a080b40d2e069f019c422508adb42b721528106e05bc423222e98a8342eec178c40fd4797234fd80b406650308234bc0bf82b6e11ce05a502940dfa11ad606e9037a037b80e0c15b05cdb0d3e43502331c199c0cdf033a109ce10541fb8458f03f6881d110a0a15043611aec35c2218910c9140e4437450d8ed751ede07510392c3ba846ba3a780f32072121de0790a217443084c3c408878f30b8480fc235d251c12d221bb109c885ac15090447211198810085e03d221d400f4a0e4602850164481fa8d3e435021a89198e0cce03350337c0ce806690ed5903f13b0608e6423e42eb85b3231d90be4079a43dc2286e0314235d87f08856021601c850e620725450d901890be805e002ef103f553c60d3e48c10997a1f110f051d3c8eba43a8a286c25a44376044721d650a140591207ea217815de410d469f21564155c0cc708dc81a520e2c16c90c748bde05ef817c00be205b403cca3dbd84e40a1b096910dd8111c844647eb214280b22085e021a02bbc879041b4455710b0d22302b7a0a9c0ade46972331c0cf20d06217f0997846bb0df40f20c3ab4503828580f22c0fd42c8834f90d4086a24663833380cd40cdf033a019a484e61dab02322c9e613ac235d8600050a02f0103f50b220d3e435021a89198e0cce03350337c0cf20d06033a01a040d60066921ca024f845f6885f775d063a463b217d00bec061146432383d0e148e16432a835ac1ade06b8036281c480dcc0d7f064ba2239088c851e02a12245c819d0c021bcc19a50cd406a281fb050a86eb118c85d70489757f2b52842108d742f00177881fa8591069f21a810d44c2be4663833380cd40d06033a01a040cd2040944578115453c63b5d04733018910be05f445f708d7431d22cb80b320fdf03f803cb91ed68a1b203124b4881fa85f40447234f910bc0cc7034a02b59155e15aa1e4e94c51db507214a628e3a8a8a863a87972531476fc16c90c7485ba031f42b69d70a5c2a17b416c91ffc4328030e10c85198e0ce60687909cc118c8670433281a2885ec84f0427521718862a85d2178f0d4e46a7a331c0cd00ce60338909cc463416c91ffc0cdf0344835380d5808c64278229ac0b8c0c6642e88bc782d923ff819be86704338a19c9198e06650334019a81a2e068a06a781ab80c3804f042e302f1d0ba209fa452f8c66a07ea45d4ed5c16c90b8c24fa19be0d060463214d026443ffc2d5010a60c38277e167623fa10be091f044f42e685b3231d91af48d7f46b581ae216cc23dd264c140f6f7d08d7442f9019859d8119511fc86704332867685b3231d91af48d7f4990835ac0d700f1e46ff81c481c2c555280c492d2096605424111c84464267021984dda150a0d0a868646638199419be0ce721398465827084565233e265a0cf40d07049f0997850d90f88527c2b7869f21a81198e0cce066f819d084e611922044150a0b64863a47ff03ffc16ec061206130309c0c280615063f031fc1cd60e6e03b203c6c1f4c07e007f583fe816d40ffb43fca1d250cc40495027402be8851e42951f9d08d7422c022b880cc1648307a152b02d8243d42d8c1090204d0a2c0ee894c505e30f3782854271a140219d1199c066605e3108781e6e8464450b88ae03e142f181e6e8a17050d81f090f7488d761398119508c8844e022b08e68a368f4bc46bc287d90b42f181e6ec21e211e81ee91436406242fa1091484a68cdf4338219c9198e0665033501a000cf40d070357024f818cc8a66096604b48111c8446442f1080445f63d3a08c8c2440204a22bc0f849509096604b48111cb6420218823dd0a5005a56f7b1dab496604b48111c8446442f10804840c3d3a846e42224ed5a3319198e0d3675c308d7466fa19c10ce4c21b0663819940cd407c2467301a280d5c0a1706332299813be844e047321214253614fe246b089f08cb0cc6067310828204c235d123c091f841b0cdf43392331c0cd40cc6068b81ab808128c6644578297c4fbd01680c208c0728850a6b04732e65a01ac235d3b060465422708e68663307fd198e0a6603564035843309bb5186c33190ccc8cc70667019e41a0c0681049f22fba0fa307c81e5d07ce0fdc40fd7ac10fff207e907b17ac08e5e20f5074487ff03f99eb04198815f441e647f53d6082002205c839e41d91eb02235d0c748b2e0597816640f0a07d818d707e885b3231d90b8205c202f901928192c0b7b1e149016e0314285c143641cb07bf3d60a0e483dad830c235d0c74b06142cc3ae1a02d04b4880c486104223217d00bf80434056ba15c10b3805a105afa1bf125a037ee14363ae11ed705b2431d23ff81ffe410d20c5a2f7c0be006400320839981fec87fc07f723a391fac87a5433102be809d00aef20ce104507fcc1e6611ae885f0204a33190cc88666466381994199c0cdf0697819d011cc891e02322243c090c2b7e11ae85b2431d23ff81ffe413e4309031f818fe0e6e03b203c6c1f4c07e007f583fe816d40b6e031e03fed0ff2874947ed23d390cc40afa027402bbc80cc8bbb05e30ffc981f0885f0204a33190cc886664334a331c0cca0cce03350337c1a0c06ac033a01a040d44403544732297c14cc0a6a05358121408c88454022b012180f848a17203e301680be8061042fe09c8009820f5f4264a12c0180c0a4f049b825ed286cff5a1ffc0fff208c22bb815de0e5b07ed81fa90f9007e803d123a1d0fd884e803311045c825641141ff2bff282d9215980aca04094663219910ccc95ba466381994199c06900356035981a3e06b002ae2f5bc174e1546822c90a581fb10a52066c11384b740fca0870ffcc0b648abb5ffb9a3e9ff687e8846ba16c90890044903af03b180eb288c745778337d0ce28cc70334034f81a4c211348d885b2a07c03d380f4a3fee0f4505b2431d3015517bc05f402fb02fac8164893702d9218e91ffc0fff2067a309c0c2a0ffb43fca1d250cc40afa203322eec0c22c0624384a285c1adc07c2436881025097c8cc643322253c198e0665035601a30806a8a5f13ed40c920662ffb43e4416c90812c07922ed0ffe07ff82bb815de0e5b07ed81fa90f9207e903ad03f5c0f9007e80743a3c180fac07ec43311026080c48bbb02f48f2a959ec3ff81ffe402e204822bb815de0e5b07ed81fa90f9207e903ad03f5c1fb407e80743a3c180fac07ec43311026080c48bbb02f48f2a84e68acf6142e07be4204a16c90cd2afa743350177899fc16c90c7484094663219a5198e066a034481ab00d444074603e2286c80f205bc461301854806a87ba453309de82d9301e00b7885de80d30ffe07fda1fe50cc501c61ffe07491ff60e8782d923ff880d28bbb02ef016f11ff68afa80c540661ff601fa1770c16c90c748c260613be648308a1c251c2c8d6e035c01b441afe4a2a4e68ad125a52383e1ffc0fff071b22be8735500c44e2605b2431d3012d0be2270c04cba14c4265429a831a416c908128cc64333219a5198e0cce0335034181a8c06ac034081ac00d4422fb453301524806a3fe402de217787fc4f5820b64863a46130309c6335002c80588f9a03e88ffb83e4416c90c74c02242f803f5915de1d50466381a500a9215a67fc405b2431d300610c280b6a0ece819e41a6c3ae1127d05b24204a33190ccc86694663833380cd406ac035801a880b7885e07ac105b242db02db87fdc07c803f4017788000102619be06ac0a8304658663219990cd28cc70667019a80d5806b003513d6082d92102515748ba72b751d9d0d210796474f01e641e6e0aef0204a16c90cd2a11a4335017780bc04cfe178c09c67f3305e0061b05ca83f422bbd38d4ee4c5b342d1c0c0489e216cc85d805db0610863b216c10b6285a4225d0b66463b21b141b4e0daf036c836ec1bfe0712047ba130809bc89fe42e22181013ac8c97451d830fc17deee460b648ce6433a2331c199c0cfa033301a81e4ec1119111c859220e506b61b7508d75fd7a33e9198e0cc606730f520204c235d0b64897651688f370081284ac041d8760c0b78846443502247ca38c16c919be86714663819a0198c0d3e067f3c9d82c91da785558235d0b64be8142b60fdf1101c080f02240112411bc08df03af03b18118e8cdf4338a19c9198e06680335034f819fc0d260357025d945a205bc42ea3dcf846ba16c97e488a8605438151016ee0f8707d703edc1f7c080705b7815710d2086914349234991a4e8cc70332833380cd0066a0673033dc0d0006850355035781a0e06950347019c41ab60cff04bb225dd7e9084c502630131009828ad644d38fd3011cc891f7c7d063a448f014d9193455d611ae8ffe1f9d0fca910be098e0473224787e68046445ff8121808ac090e7e5708d7431d217d8131e0c86583ba235d0c74891e0527011910a6c84560243032b809ac257e132c8ad642990299808ca8afe18d508d742d92faac7e048496049783be81e0e080602dc025dd19f48cfb467f233fd198e06650334019a819cc0d1e0683819c41a4e3f0404732ee0c0aa20aba42ae215900aca132a10be0a3709913ec91f7ea18e90c840fdf7b7b08d7431d2fbb1144c0f9a1e9d8dc617de609765168bec4867d233ed198e06651c58a341c17d6445e0b64863a5edea2f780b683edf5f62025d919f48cc70663033987d1410267d948cc70663033980812bed64338a19a01a4cdc6211ae9d8304732217c146e091f04cb211911a0e883b0332833ec4bb41a41b8c4235d0b64863a428a817c5edec235d0b64863a45d5020f8214a040942de24164198c8664433322f780be20cc703328333819be0d06068f819d00aa2bb8304732217de95c16c90c748fff05bb03098184e0ffa03a4afa81198e06ac18cf0cc60204afa0812ec9f550fd80253c12ac07ba47afa1f09142c0605043d8293c137e8daf46b58371c0e080e0f1c310542846ba1078107c0976467f219a00ce21d837ccf11fd19fd05b2431d2f98d0b740b7606130309c18fc0c7f076303f6915de08d75f3282ae90d208d264693a331c0cd0066a0663033980ce20cff1e99040984732247c232415383df8319e7c403e571f2d233fd0cd40d271f2da2bbdf15c1e09f11c16c912ec892e7c7108d742d922a18150e054407c383eb81f56855c457781a410d228d264663819940cd00ce6069701a540ce23e3d04732217c123e0568423f0465846ba247808c884860487856e82d9218e97c468aef1e4f22f7c0be03e2a441f01025198c8cc703480152455dc2ae90d208cc70663034b80812841c15bd07c807eb01fa1e894235d0b64880e0407811200892075e03aca231d15de0cdf4338a331c0cd00d3e067f0349812eca2d1055d22ea82de4235d1ffc0fff1edea215808580471038d238f80e52073442008f6f9109c3dcc7bf70a9a157505b25ee90f79d1a7c8d3f43502331c0cca0cce067d01a400d580d1f0358025d97b7285d402a48157144ca2aee0b6485bc5eec0f76d0d208d274663819a81abc0cff1edca17504bb416c97b9e8ba76e3105b246ada19a019fc0d261eb9097682d9248587b90f4b67b728d5e4663bd7785f5824e845a2944e09950d3e43502331c199c0d06035601ac0238c851c02fb09969eb80e3a9e9d8f6dded841545174e063a4a8a8634869f24295198e0426067d025d9107cdc6211ae863a47ff03ffc7ad28b2f02cc01e140fb00fe643a22f5c41dbe884e7b2f0b471eac85b085a3816c10df886fe46b5835bc1bfe071203853d429ebba331c198c0d0f068b834ec0812bd881ec32356d0cd00549067f0157145a2e2c608b00a9f0b09054902ae2e2c50aa0083e020f02fac12740c3610560319d18d4a70642748297c27d416c919f422d104bb216f11754dc6208c00b273a9f3b6048e322fac0a380618065d8c9e9ea9a45ed198c86664663833380d5806b07ac104aa0b7905b2431d256e929ba0c86432b03119e93c1bf10dfc8d6b06b781b141afc40ea7a828cfa467f2331c0cd00d5b02a4853740ab89c32461b38b18ec1b0778206040087ff03ffc1fce9d4f0e8b11c828ad05b25168825d90b7884ac1e6e040982d921a411a4e8cc70335033181a7c0cff08bdbc9d84bb220ec08c8891e048f88e682de22a79b8c428dc4cb44b01298211aa635e50a6616016f21ffc0fff03d2239e979181e9a1ffc0fff1e688f4480f400eef072381e911cf487a647a781e89092a04e803313c8f87ff03ffc138c3c9e072d81d681e0c07d607ed81fa40f9207ea47eb83a1d0fd8849502740198879908a7605370f2a87968bc9f79e106c546c721b211ad60d6e035c0383c0e1c0701038a942e863b2f3801ed48a3b028f0eedd0d8a86c846b581ae00e080e0f038a8eed5192e86596fd13c7b0c7506c546b5835e8223416c9198c86694add2331c0cd40cfa035108b4412ec85d40b793ccd44e30f27876041faa1ffc0fff03d2239e915f41e9a1ffc0fff1e508f3040f400eef0723bc9487ff03ffc138c3c9e072d81d681e0c07d607ed81fa91d0e87ec5e5903b797760f06a793e07be5e400f0a80f588a4f02a1265803734121411cedf3a0df886fe46b5835bc0d8a0d7e0ec308f78200210b9e4ccdb21140cef102d948b4412ec91580b791dc208130ffe07ff8f22c0f400eef03d2239e90f4c8f4f03d122bbc42343bab1df2876884e30f19178d23c8045778eeb478f2af8407672f1c00a1c3bda0c74bbb15dd8028581ed49d95463bbba385778eeb45f083b165e380f1c477688a160ed5050c78dd1a6245f5a22a87ff0eec00f8087c147c33be583eb2eeb477600edb42860f7a87ff8f11078648eae03e301f590fb20fb643a122bbc775a3bb017c203b6d1ef48f574593822ec08780a4f02a12371d0dca8dce46b5835b80d7006c506c3037f811ee92c608d3040045b321268126c0f0645778eeb477602f84076721df10ef288bb05278150913fc8dc746b58dbb87ff8f04078580e87473da2bbd7c24f0600f58b8ce784f04850473bb5082a481025267c1fb042ae233e919fc85500663819a071628d5b049d2546823002c9ce9243ff815de3bad17c201da50f600f5b5df28f5e87ff0f01d77f48ebb43b121d940eb4bbad1df28e9787ff81d191d0ebbad039d2eec01cfc8a4f045d815090dca8d6e06c3289887ff010f0779c1ccd02a1226e8149e3bb145778eeb47768bbdc1df20efac77601f0618ecbbb543220193077ca1a4b0f810b273a510c76438524b611ade059a059b03f790dfc2d7e080087044382a35ac0d6c06c506bd81b08111c841202188235911ee8b271fbd05b246e3a1b991ad60d6f0362835f8111c84311ddba2bbc423404094ee121a411a4e8cc70335034f819fe22d104bb212b02de41fa40f9223de22a0eece77603b5a16cc8ac622f507be5db822819dca87688ed288e685778846873589580448f0349908128668022a819c4232416c93eaa9d95467d233f938648cba0663819a0186e0d3e06ad816f1188c18d20f44baa71e770c1f42eb061182a12371d0dc88d6b035b01b141c5c08f7459f0654833a2897019cc8cc7067d21a9848f022b82324337d0ce28cc703340331819fc86a6158c0d7a03820383c088a8c1f44330bf785b3231d9158c46be4458863a467d233f9198e0668069f035781ab6227d064321890ab5414300a20050e050f1a3b84eb09fe9a4b85b284f7018703c84285c14361ec60c74bb561794232ec193631aa0b64863a45f5817d85e30aee72ae50c7647ff03ffc158c3b4547fba19141d1e8662057d013a0ca943ffc71ec8a07053d829f814de0a761d7922bb875ec3b025d98ae6b075f48a171d99a2be8754e39fa1ffc3aa70f830ffe07ff8eca875f48a1e0773a2be839d418e91ffc3b16457d03b9d0a18050e03e0a1ee534aa917b42130be9d203c8c77065d818685ea20a3602cf2b32831d23ffc0e74850c0287039f90e7c9a5548bda33195f4e97ce4663831dc1976061a17a8828d80a9417af56650ffe07ff8ebf40e9085781d0f0ffe057d015e43f643ff81ffe073c457d0f3687ff03ffc1fcc8afa0e8905a5046ba18e973563ac34597816600b320c7a03f422bbc75b88a1e050d83b7d1ed6bade02a48227c0c3816061a6ca8071a6f0f2e5d6c8e64076fc3ff81ffe084e108d056010d208d264693a331c0cd0066a066d834b80d540671067f886a46376086f02b722b7d15361802738c3a2142300e999d5f4e78c20043ff81ffe3a92450d8285c754cbaa70743a1fb11ed4b9d25ce801bf16ebe8d6b0244836581b3606f406f7037fc6cca11e0753b0aef75490fff1d4b0e7e9d4f233192f9cafa7466381861590cd49031d410011bf686fe46b7035bc0da20d7e73a9040047ff01f0573ce1ec61ffc0fff03cb23cd90e788aef1d34054c90874043c1d3781e45142c07905d40a35ac0df8e74a16cc8d9b036c836ec0dd206f406f701c480e30305d44eb0193074e08622050324ef9177425aa2b74d4fe0c74b074434829261198e0c77066334d7845f0d9903c8c2d9918ec8ffe07ff825b8109c39ac0743a1fb118be3a3507b5228580f7cb6ca1c9d01eb1087804464a99235e91af686be46bf235fd08a80d6b035b035b81ade06b80463a1b641bfe0dba070381bf81c2c089b0a03a275c16be865003290591d09ec8c1f42eb025385edc13b0745207be445f054c9087807ac42710e60c0f44b9d2481086fe84f78db2844d087ac4370210f01adc06be088d0ffe1cf8a25b873203992476f23b9d15de063a462f8e8280ed48a16076b2e83d49308c770312157f8ee1010255aac0cc64a21b06182760e7490df88dfb437f235ac1adc0d6f037481bd01bdc0712038c01b801afc070a0288a1119117c043a182ea56c00c9813be4311157f820023ff81ffe39c0450f0286c142e0ee7439d21da973a0375f42448e7490df88dfb437f235ac1adc0d6f06cb0366c0de80dee06ff81b441afc366508f002239104c12fa16be859c6e2b043c0223235e91afe8d6b035c037fc0e240e1608f039ad9cdd8e6fc73808a1e076f22bbd767ce640767c25b873200ede4577b49d9cd78e6cc0f2c884e1cce81ef9142c16411ed50a1b050b83da972101efa15dea7e223901daa0c210aef66a90ffe07ff815b07230074403a42e45d12dc399244270e63d1ffe3995073f2e4e8189c04590232256e814d638fe457f144319cd0fff050b0590439f43ffc0e74850e3a790fff04270e5341cfc8a16050d022f80e7cb95b073da13880a92e5d611ae85190faaa765519f4867e465d01498198e0cce067301a3811cc891f0a6d0b665caea1bf10dfc8d6b06b781bd01bdc0dff038901c2828ac933e02ae21530277c862205d7056e80b88840942e287ec123e2e2c616be859c6e290ac6043f0181412368d9646cba36691ad606b606b7838181c1e06f006f3b92687ff8db281cf6887e03028317c72620b5f42ce015242f081aa8461b0e4e8457e8ce64663833e84502e4d20ce4a38c4335032e80c4806ae0c6904094b5e022bdc92c2b180df88dfb437f235ac1adc0d6f06ef81bc81c0e070a02b112ba87ff86aa138120c361c8da331c19ac0cdb1c58810e441fc19e419f4093f0975087a6dad0ffe07ff81d100e90873c450f0286c142e073a439f239f971f00b5f42ce0dc5511aeb7aa0627011643b5638fc193c8119111cc8a6b06732510c31a419c94718866a035711c0837e2e05837f43ff81ffe36b31be701d100e908e87433102d380af038e847ff8c3ec0a141cea11ae8fff1c56a1380246884e40273039ed1cf48b06187d81ce9109c38ce0204a7ec119f48cfe4663819a019cc067104732247c08ca847e718705b24663219a5198e066a067d01a883c8622d10b790c974603abf687ff8c3ec0e74884e02a486aa1186c133e02ae2e2c5198e0cfa0fd80790c0812855143322199468fc16c9198c0d3e0b69840987ff8e2a861f61cea08008fff05630e1c1122e052a052b814a01cf68e7e5b6501cf1711c8d6b06cd8377c0de40dff02b1015d923c014424575218080e128d6e03688d5c84bf431d91ffe0ac606cf81bf01c1e0b5f4a212df990b3807004380a19480d6c0d6e060fa1b381bcc06f102a4818080ac40aea458301550355084b6030e025e9128c1cfa1ffe0ac61bffae0680e78884e1c2f235ac1b8e06fa037e0150916be851e0b410b6643082307d172caa9608008c7647ff82b181b360da706dd8377c0de40dff038901c600ac437d0073da261809c436c9073f21028267c3844428f0325d180e0c5b57ed0ac602a121b910dcc8dce435b035bc0d7006ba06bb01b581bec070a06ff0515916be85a045b3231d9158c0652060fa22f80a92060202ae2171112d419b802e602e680a048867041721888113615ba0204a10783f6088c751bc0cfe9c08815091b8e86e646b5835bc1bfe0712038514ff828f028e8700c8d6b03820383c6fcc8c0703082307d0bd2aa961bfe071208f0051590e128d6e0368a319863b23ffc6fc4073c5bf4235ac1bfe071208f0051590e108709438521ad81adc0d6f037101b440dcc06fe04bfa150968702d7e18ec8ac653d30c76464ba51092aba389e18ec8ac604b7021386fb88d6b53d3040047ff82b181bbe06f202b10df401cf6b6c9073f21028117cde8610fc06050aed36c11b89a198815f404e818d7816946eac0ede43f40deac0f2c92d2099305424088c891702a12dedc6f688d6b037e0de905afc2b180a3c302e6ed90dff0951247800da086d1435b035b80dc407092833084e6f4b0cc64a252331c1976061a29bd05496f330c7646e3873a48a2c2d991b3606d906dd8275813fc850042ee096a985581eb109c436c903df214a06ebe8489021d0dd94111cb7671bc283da90c38089f0d5424ac416741c324353040045b3220980824133e02ae215306ed88d6b037481bd01bdc0dff038901c6060ba93be428f018b80a8485c44372230fc0d6c0dba13dd0dc7037e0150916be851e228b12160a7194cf863b235f9280e8d6f037301bf969ec31d9088c8d7e4a03a35bc190e06fe17f1219485afc2d9918ec8ac6043d0ad48088cb6d646bd235ed0d7c8d7e46bfa4c8414dc052a052b814a01ad606b606b7035bc0d7006c5036c8377c0de4071206dd0381c1c3e06fe070b0275c0ac40c9745afa5159285c105142bb219400b3805d605eda153017340b06027a0dc5d6e428edf5b8e8f5a899f055c9b8e2dc741dac9c090ed5084e6e3507a94e0487a8827104cf80a9215721e5c079042a481870d5443ff81fcc07ec42bc821e8169c370942a00404921da111a16cc8ac61b7c048d0088cb6d646bd214a814ae0d6b06ef81bc80e0c056202bb22ba90bb4303a08008ffe1b660db5914ee09c707af2db711ad60d7a036e01be80df8088745afa20980824059c063b23ff8158c0b0602d02152435508650030e027b83dcc3ff81b2c091b5a87822f86d963b9e158c04464a9a235e92d3e8d6b06ef81bc80ac40b0f15d505386d6d07c14427088b119f48cfe4663819a0198c0ce60338a2bf828481428246836b6433102be8263e0ecf476f24b4810f4111a1ffc07ec42bc926587ff03ffc0ad80aef19e503f980e90b662432e014e80a801012465f01c491c4c8e27438a235ac0d6c0d6e06b7835e80d820d9f06cb81b380db006ea06f7838381bd6070106d50d9c56d1ab5c7028508864773c2d991ffc36630773acd501e6cb59042d282de81734060604bd2d9dd117c096609b384ef90c4415ba031a2a00d484c356e6cca8489022f088cc096c84c2137d040047ff0d98c1dceb354079b24a5412fe897e42d28d9950912938668da246e0a92d8f2164e88661ffc35c45b1d0d71818ec8ffe059383b9d66a829f8091a03cd90b4a05491aed01ee56c7807c142940d9086c860542428f0325d6c8e8d6b06cfa31986cb01bd01bdc07066a610946461507124713a35ac1adc0d9f03809295831d25e11b10c3ff80b4a35c71b1aacd51ae2c2d990c748ffe091a03cd96b2085c502f502e680b980b270773aa7e00a9235da03dcad8750a5007c14be7076ac69ae8abb463ba498863b2d4f86bbe361246b5836580de80dee038301c486a60325e18ec8ac6035c835e81b3e0dc7037d01bf012f4854242d00d58d16be843a02208d7bc192e865507ff020b968f204f11afc81f052f9cd1d20a0086de46df236fd0d6c0d6f035c037a81bae06f96a9f0e264713a1ad81adc06ea06f7837ac26ce13be4311056e850068d264ab9219a01ab653760c98051e1ae9215091ad6371e0c38089f0d5424ac416761dab08a0251b855dc36580dd206f406f70246d0874136709df2bb850c44054e5ab10ffe028502c9c773cd4310b4ad6fe16cc8b9705cb0654863b23ff86a3035714537014a809140a57029403d790f82b594079b2cd500a0804e2025403b9d08d4af844360a1b091b0c917b46b581ad81adc0cc6436c81c481b740dfb06638275c192e8b5e467d019400970893702a4813d029801ee612dc359042f501419ac7c9cd168b431d96b160c97432634ea87ff01c491c4c8e2746b581ad81adc06c106cf81b381bde0e1b06f5811a81dceaeff1abc89cd16574100116cc8b7a05cd0317812f493be442384b6863b23ff8158c35220773acd501e6c850a1a9f0d5311ad60dc7037d01bf1946c31d91ffc091b44432365d0d98a558035b035b812f4ac2e46f5038981bac06f802e28325d0caa354f11e907c184b30316c26ce4efa18ec8d96037481bd01bdc07060389088fd6a600622064ba56e80c981572500704891a97a35ac1b2c06f406f701c180e240c7647ff022f80f82b53012798c97832ab48c831d23ff81af4088652ac0317c585c85c5045f01f052f9c34d7463bb474822e02b1808d486c246c321ad81adc0df606fd8d3ad4acc3ff80a70123459aa03b9d6a208d6b0360a21986cb0c3ed08b8044212370ffe1a350d3f90a70123459aa03b9d443286c142d28c3ed08b80d6b02212f3882d2831d91ffc34d646438193069d434eb46b7036180da20701110c83b9d66a8050a079b24a5449e41f06663431da16cc8ffe0245014a00f82850617d38d35c1dce846a4360a35ac0de80dee070d015f80b148b1645db8c5e9108a4f08200231d91ffc34c5448b8295c192e871246b5835e80d820d9f0443288641dceb3541a038f3687ff0d2e11ad606c106cf81b841b8e0542510c83b9d66a80f365a1b897f85b3231d91ffc0d9606cd81bd01bdc0dff038301c480e300c97432a8d2301dceb493079b2142408b8091b421e03d7909c42dc64add2188868f6afda0b648a9a090b0476d2ac2854a0334a56e90cd40625267f329c46c32361d1adc0d6f035f01b49a39c3ff80a143480445f01f054930249c5401a15385f4e90a50f7e227d85b32246d08783479113224ef90bb4303e1ffc0622062d856e80f82a4985007097f44bf24a544ab008864244810e8087830ff096d0400463b23ff867fe0ee759aa048d01e6cb4191a23a245c14ae3450064bad03818ec8638431ca194016bc86fc46fda35ac1adc0dff0368b2a183892389d1ad60d6e06cf81c380e02063859508639863b2d0d91c3c8e1f438821ad81adc0d6f037101b941bf606d202a122d7912fe8ca704a325788563018e10c72b3f41a16235ac1bfe32a143682ceb0368c2d991af40d9f06d581b841b8e07040946225fd6542854252ac02e7c13cc07014290a22191adc06d452df048c05a782468681e0638431cad018659a10a24a1b32a182002387d0e208d6e06b781af80da408864413097f863b218e10c72b2cd03288ca85460e150a0b4a0c7659f48cfb40c70863959c08cddd1ad607120ec0a31d90ca0065105af215091bfc86b81b9d070e46b581c486616cd621ffc04e0091a2271c1ebcb3a3063b23ff80c70863946178cf450ca00c3e05af21ee51bf68a0e02a4835b81b0c08d6444d84ac56e3431d9679a8d6b03891d81856301be80df8a56618ec8fff05630198863bcb398491a213a00e880b2619aa01ce9674005a519daa35ac0df406fc038702d79654418e618ec8ac606ff81c4867500c97515a238791c3e86b606b7037d81bf6a56616ccb3a3031ca88b40c3c17120e2286b803622219860d847211bfe8d6b036081bf008d489160b610c7647ff82b1863fa3278197f01cf1164c3354039d2ce0d23908dff46b581b041b8e06fa037e011a9122c048a651b328819bea12286616846a4933071299ba8cddd1ad60dbb06ff81c499a0c31d9158ccdc618ec8ac619b4a35ac1b8e06fa037e01c380a848b5e431ca19442d042d9918ec8ac606ff81c4866b00639430f02e6c192ea239438421c290d6c0d6f06fb01bf94acc31d9158c0e1e59490e1f846ba21380a10211a0ac021a410d228d264693a331c0cca06680335033980cf406950338833fc6492239a11ae8b6647ff817116642073a44270142042341580434821a451a4c8d274663819940cd0066a0673019e80d2a0671067f8239964f2324c448f839f90a540464425a0315d183431d9661622a6064bacc591c3e8d6e0372837ec0a848ca716bd0b66463b218e10c7285d903288327c0a84860e4373235bc385431d909140a5702352325d1b0c86c446b701ae01bf6071105af2194031cc2f5c164c0b66463b2cb710e1c8e1f4388235ac1adc0d6f06ff81b941bf607090369025fd12fcb2e405af212900b888bb60250818390ca48b3e16cc8c76448d042890a848ca6030722ed8948c31d90c708639596222d3c123432cd1950a367d0da28d6b06b7042890dca06510a850c7646ffa1c051ad60d6e06e38389c0a848651192f0b66463b2cab51ad60d9f06e381bf00e080e0f04bfaca8516bc8b9f0380a19401adc0e27064ba295c0cb0054242508aa94307431d9158c0dff1950a1b410da286b606b7037d81bf60b5e432805a085b3225fd12fc85dc05cf85c48200231d9158c046a446b212280828097f436821b450d6c0d6e06fb01b941bf6054249858b5e87ff810252d4e213e18ec8916048d011a90d828d864362235ac1adc06b8085121b940e220542432886398282a2ba857d0c6bc642c3241193803b3d64688505641508d7591c21a410d228d264693a331c0cca066803350331819cc06800342834f80cf406950338833fc22f608e659262299c14b6050803b4a10250b6484a9021b012e509a889ae4260217f8127416f211aea1a903b4a247c08c884654227011f811f40409441db20493ec810f0088c8d7a435f235fd1ad60d6e035c31e196ab015240b64b22e16cd05b245b323b3d64442d5602a481569153605bc4593016940b8a27cc02d8217111bf68c5606b7223c846ba1a411a4c8cc703340331819cc06710ed5823994574c82a08b0102617ae13260946235ac1bfe12a24368a1b491adc0d6f038481c40a1741e45164c05a50316016c1230888f20b648976425d22718127e854a05c78ad7846ba18e91ffe0b2e05978166411b40744457d0c6bc1dbeb1ae434821a45198e06650673034b81a7c069518daa35e90d7c8d7f46b5835b80d700dff03890387c1c2c50ba11ae863a47ff8c675165c0b2f02cc823680e888afa02740c6bc1dbe850a18d721a410d228d264693a331c0cca066803350331819cc0d2e069f01a540ce20cff0ed58c6d526420f2e4204a15380adc841c041b825d90a681192088c888e421a021780adc906e0ad11335283d280346632199142348cc70332821380d280d2f079724b48088c888e421a021780adc85560ad108d742d923ffc5fde304318640c4d40e74a9f81852048d00e78b15e1401a33190cc886664334a84692b748cc70332833380cd40425066f819e41a0c06ac066f019d00d0206a204732c184123e0e7e445b014a0118c889b0227011f811f608fa039f2a7990a9405bc449f0bb85188c22fb065d8acc91cf48c2f0250028e813dc854246dd21ad83724235d1ffe06904348a3499198e066503340331819cc0680069f019e81a0e067106ad876ac11ccb115048f839f908ca85280227011f811f608fa039f2a7990a94093e117d839e91474054246e3a1b951ad60d6e06ff81b44a7c43ffc6226869046932331c0cd00d3e06ad81694164e045c144c21b051b0c8d6b06b701c480dca0dfb05af2c4541cfc8528188ca1380246084e4099f0e7b863b2bdb50a848c5b3a4b2498513ea4ee85b323ffc61ec1234039e2169408b828984360a361d1ad60d6f037a037b81bfe06d208f0025f912fe929145b322ee80bb84efa198e1a620b4a0b27022e011a9253e16c2080088d742d923ffc12dc15740204a33190ccc86694add2331c199c066a0311034180d580674034081a8860c208e6473f214a0116e28984360abdb51ad604e402730366c1b7606f406f7039e90a048a37042f88bed127405bc42e8025a9108e05a5277d0afa02740c15c283c308358520c2b82ae82d560204a33190cc895ba4663819940d580d57183082c180b64b0af02de2313d19740c3618d50a9b551f05a51855882243b4c31d9158c052a021e011191af6ad361afd08d754fc0213842341580434821a451a4c8d274663819940cd0066a0337033980cf406950338833fc11cca2bf048f8119108ca88b64227011f811f4083b056ba25d90974854a45b108d74767aa7e060e8869046932331c0cd00cc60673019c43b5608e6448f82278232c235d5aac28034663219910ccca11a466381994199c0425066f81ab019bc067404732247c60c00791513eafa784f7822d8113c231a18ec8c97462d8afd9277c860115550c764563025b825a41509022322239122e048c02a12c0951ad60dff095121b410da286b606b7037d81bf6a0b20a600fff02848283c0a0c050a091a0c0890c982ffa463b22b1815f4131f0767a4c9825a40c97444722d3c604a8d6b06ff84a890da086d1435b035b81bec0dfb2607128c52ac017a5657418e918ecaffb457d04c7c1dac8ecf43b5214a0264c12d20447221782a120542428f028e8192e8768432a832191abc86b14663819a00cf20d06034108bed126e300046b584a310bd2ad421bfe12a248f008c610b8a24fa1ffe0e7e439e21ce9116e28984360a361d1ad60d6f06ff81b48a7c43ffc0be82fa4429c0245c0a54048a048d0295c0a502fe2073f214197eb42d9915f4044646bd235fd1ad606b80383038580c228c1f42eb060882d9218e95f8c2fbc4348234992ae48cc70334034f81abc0d5b06432311819742f190b790c764326017d8192e871246b5835e80d822f37457d0446978c0becd15f404464990850781dac8ecf57b0957f87ff81ce9513086c146b581bd01bdc0b2702bf015240b14854c0ab5063a4333293a4add4100116cc8fff16e40be0909c012304272014245ea20e7b5782055fd0c442f61073f2be0c0e74a8984360a35ac1b2c0dbb037481bd01bdc050242d284ef912368bba02110aaa908d2dc6899f2f1882d9218e91ffe2f42039e214245e082f510abfa18885ec20e7e57b68a2605e6e873a45f58bc610d208cc716ab2ee48360a36191ad60d6e06bb836580db20dbb038901c600dca2f5c0a85063a43120692d190ca25d22f70400463b214090a0089d6495a2147808420c9755fb2181043fc16c90c748bea064d832ec18d486ac46ada331c0cd00cc6069f0349822f61e440b790fff177da261c5e162f374283014281cfc873a445ba89886cb091b831d23ffc5e082898039d2bca119360cbb06352356d3df8866802a7010941a4c2aea0b64863a47ff0bc610d20869146932331c0cca066806af01aa41ab60c8657860bee85c70c6a978aa1538084a2aea0b64863a4f7e010250ccc8cce03580bb85190c8b8e378706c146c3a35ac1ade0dff0369047811b243ffc08b8073a445f039f949e4863a463b82fa91e943ffc1cf485f605f58b86d5d2eae9817668bb585d4a05b2431d23ffc5130073a5770a1538084a2d58455d21a41198e0d3e06af016f1188c321a0b64863a4204a4294493a866642de23338188c939e1536054e22ef06c146c3235ac1adc0dff03848478030742a68242caa3e1ffe0c160603018105d3e2ea6175a839f92f9c040942a7093c00e7485a50593811a90d828d6b037481bd01bdc0e1a0555031789df431d90960097e46cfa1b451ad60d6e036c836ec0e2406e504ff2325d0a84851e13ad0fff172523ffc2f9c040942a701171718c12c4087c097e46cfa35ac1b4e0daf2c7d0fff5c7b0fff073da13845d0691e0438021ad80d780d97171e810011ffe040a043f81694123688be022e039f949e41cea0800ae6946b5835dc0de80dee03830b95d0912048c043fa10880842097e4368a35b80e122e6d0c1d0b66463b219600bb2182216ccae6a09df8608968b8c7685b32367c0dc20dc70707825fd12fc8542430722ed816cc8c764252025180b88852143802321c8df43ffc1b2c0d9b06ff8b8c10da28d6e03728b9240b4a091b5720a5f38117c39fa1ffe0a0f0283014280e7c8e7e439d222dc95a43ffc0812854e171ba283c0a0c050a039f239f9492a1cea1ffe05a5048da22f808b80e7e5278073a82d9218e91ffe097e494a8253c1cfc85060be7029185c3804b642e8010250b788436069fa1a810cca0cce57c72e0908012df61702a35ac1bfe11e00308a1c210e12870a435b035b81ade06e2036881b980dfc097f570405428423190c863b225185b20148618ec8ac6037d01bf01c1e0c1f4308a47810bcc0700435b038380c108c8705a7930396f08b7bd1ad60e0f0308a47810b4ab75616cc8da706d7837fc0e2404c2153d24780180c1daa42e221c251adc04a446110b6642460b75423c006114384a35b80da2097f44bf212900964171218ec8dff4380a35ac1adc0dc7037e0383c1c4e054245afa307d194e76a215f404e85b8b133e2b012da256d80b7005b7a184625a4407e1c2c86b806bf901f96a60407d16cc8d7a46bda35ac0d6c0da706ff81b58130c05c442192240863b210f02044044642a1235e91afe8a3f06b581ae00e240e16064ba181060fc31d95b1c843c0223235e91afc8d7f46b5835bc0d700712037301bf81c2c0542460fa1810192e8ca702d28b5f863b22b185a62141e169e2b5305b028d6b06bd0371c0df406fc1416844685b321ba40de80dee06ff81c180b8885c516b7831d9088c8d7f435c03858183e8608432c8321ca03c16c90912043a024604d9c5aac05bc454d8b5645ac207684767a17d80a1255fe0a142d584add017d83b560f1e479d2822455d418889df456e82ae49e2e1a7c86a24663819a80d2006690204a55d00a9c278b1d9f0b66463b21758175c0c1f4707a1c2921380d6b06b781c480e3006e6037f0afd92590150a18ec8ac60308a1c210e14909c035b035bc1bec06e6037f130d8969011190912043a02460b4a00c22928c49680709863b247810bcc0dff438021c091ad606b606b78383c0dd40def070701bd8183e95b00304219609df431d91ffc0ffb039a01d841e2c0f9f03e803eec1fcc0fe707fb81fe1595e07ec565e2121411ce2d01139d09e553adc2aac15de2c5f1679a317c16ccac2e46b581bd01bdc0dff02e222eb8175ea20616cc8ffe05630317c585c8d6b03628369c1b5e06d906dd8377c0de406f406f7037fc0e24071802b1017110ba005d605d702ebc0bb02bf644bd21b410da286b606b701b280dac07050386038b80d7c06e506fd8a1fc0a848f5e428c01478147e09d603dca1e9913fe0a0f027081f05148c2bf31433262a965a22aac58be2cb6062f8b169658429b818beb2ca4e742ae74eb70aab164989f893d5415e55ab416c91ffc29bc424b0ad401ff6073403b083e7c0fa00fbb07f303f9c1fec0ff703fc2ae4515dc0af702bc89ce90fd8ac29162f8b16d14dc0c5f020022d9918ec8ac61617235ac1aee06c506d3836bc0db20dbb06e3037fc0e2408f742e221758175c05d804bd21b410da286b606b701b280dac07050386038b80d7c06e5143f09259130c04404220820bc0840099e05fb0b1890a02852904eb244c4192e84844279065487ff01f050a0c939a202486610389235ad6174317c16cc8ffe1617235ac1aee06c506d3836bc1bfe0712047ba171108f805d002eb0176012f486d04368a1b490d6c0d6e06b781ae80d9406d6037401c140e180e2e035f01b941b0e287e124b21509130c0441051d81200485e07b94773a283d32fc2d991b3e0e0604bd217605ed42d991ffc048504738af840b888c5f02e801758175c0baf02ec025e91b3e86d04368a35ac0d6c0d6e03628369c1b5e06d906dd81bd01bdc0712038c01b280dac07050386038b80d7c06e508090a1fc1ebca88102a12afd90a3c0a3f04eb01ee50f4c89ff0507813840f828a4657e70c76464ba428865bc16c90c748ffe0326014780f72849e02de25f381a7e86a04204a1994199c043604ad01a180d609caa08008b6646ffa1c010e02870246b581ad81adc0d6f06bd0367c0db806e106e381be80df80e06036701b600dbc0e0e038c81b501c4e0db704bd240480bb00bda54b60303c57400886442f0a5c80a84843202002235d18ec8ffe03d321028096cabac064baaead1536054914f321569167651be169eae4a11ae85b247ff014780f72849e02a4816f153cc86a0459d9471863b21224087409170246012d90a84ab92064ba329c0a3c0b5e44eb031ac280418a865bc2d9918ec8ffe0563053144fc40ee747af2ad580fd8ab78447389e100b888dff4380a35ac1adc0d7a06e381be80df80e2702232404941742d991ffc2ae713ada171115de050a02e80176012f48d9f4368a35ac1adc06c506e301c480d7c06e5047ba4048111c8446423e0120810cc085e021a094980a8487a652732138413dea85a56a4275b45558317d3e2c37fd20464af617ae05e602f60ac3c56322b3b15a203fbc0f982697499084af5573cac3559ec383d1c2c8d6b035c01b141afe40ea23c0a7c555cf0c764563011d811ce2b2043310ac984e9029ef4eb7063a463521ab11ab48cc70332835781ace0c9e190d063a452f832ed384c31d9158c29de157322bbd504432eca6f43fbc1cbe269747e3a4c8455ccaa0b3c7b0aee057d015e81fde0e5f075d01f681f8e87ea55732b0787ef22be93f4431d9192c0fef457d0198825b0454223c08dff438021c051ad606b606b701ae41af406c106cf836ac0dc20dc706e781af00db00d8e036a0389c12f490120e66823dd55ce8afa060b0305c1fdc07f907cb81fb946fc9f653a2c16c918ec847604770121411ce2a0a07f703fbc0ff20eba07cb81f680fdc269746ffa1c010e02870246b581ad81adc0d6f06bd0367c1b5606e106e381c101c1e06ce036c01b781c1c06d40713836dc12f4901204a78a82c0fd4aa7945b382a6c554427d90447211191eb68434048b817f80a84843215528307d0c108655064389e290a428cc70276019e449f431d9158c0ca617ef0c16060b8aa39087409170244810f048a40542551d812d913ac052147b7214010c980a0f0311055c80a92156a0800888642190130808142a7a025b214a00a84aa3b04eb014851edc864c0507815240ab49572445f01888280414a84df4a8e1182c0c1715288221908640400426101e9108142a6b02a1214a80a5012da0b64863a4537026f854760f5b4290a3db909c2064c024f016f11a7e86a0435121994199c066a034301ac00cd20c864204a149817fc0436135d05b2431d210e8122e0489021e09148096c854243d22a8ec13ac052147b7214010c980a0f024f018880b788d3e4abc86a0863b214784928325e11ae85b24a6289f64111c844643b8a3d6d10bc0434021d01428096c843204f781e9109c22a1642a7010941574869046932331c0cd00ce6069f019c4202a85bc448f8152808ca847e23e105b24f7e04294081285bc4663215280b900cc706352297d394415e895ec2be80cc4a7f253e08b66463b22f9817ce115047eba383d2138087a06b581bc82bb431d9158c29f243229952854d048584b388aba4312856e8ed5c31d9158c11e04969037fd088c8d6b048b812301b8e06fa037e130d88f822b5d0a9c9c520b6485bc449f234f9198e19e611ae88560216021680e5c0e5f439902be80cc411e053f104b484f8a0dff439222239088c8e5a53a2a35ac122e048c05778371c0df8054245afa10c80a30059c0723215a909c2270b132d08d747ff0a65910ac042c042d01cb81cbe8732039a2478117ae05ec057d019881bfe8e5753f104b484f8a0d6b0447211191cb4a74546e381bf0122e048c05778150916be8432028c016701c8c856a5385899785b323ff84edc8aab142c22bb8519c8dff438021c051ad606b606b701ae41af406c106cf836ac0dc20dc706e7838180d7806ce036c036380da80e2704bd24048129e05d80e668a5611fbc8afa1fcf0528020504b6939d8400856309149147e17ea08008c764563010f00960052a04432275c0a848432020901308137c8606464382d3c0a4289eb431b016805af4317c17b48afa02bd03058182e0fee07f781fe41d740f0e07cb81f680fdc07ea54702121452208a9b14960221910bc28f50200226181eb6a8e802ff01e91081404e1025b214a00a848518026623419198e0cc6035281025175684360623278a821a0245c48a4043c02a121e911eb685180270817f8523604cc46832331c0d4a278a46230bab846ba217c11cc8ce64673a331c0cca0690069781569158e2b7a11ae85b2547c02219122e2452021e015090f488f5b428c0138451f204cc442f8239919cc86744663833380d20066603502885944605b2842f0110451e4852a04df210c8261410010b64898607adaa3a00f48840a0270812d90a50a23e18ec899f451d028fc14dc0f6e464ba1955238423dd08620400463b222193b5c04210220212c0136e07c042a1214181476052007b72325d0caa913a08008b6647ff09a404d2e8579057d0317c1ff60761078b03e7c0fa00fbb07f303fd81fee07ec42e2217400bac0bae05d78176012f48d9f436821b451ad606b606b7035dc0d8a0da706d781bd01bdc0712038c01b280dac07050386038b80d7c06e506fd8404850f6287f07af2a25c11eea441492d0b2708d505b247ff0a198110c843203d32138451020542428c013311a0c8d07466381994198c0d3e0348810250b78854e02a5055a848d012289df47bec11ee8431143b0886842f0221950cc08f7542caa1c9147c0542426d099e863b22b1809840bf6026f229b814ac0c97489881951090888a70c430c7647ff01214122e048c02a1232dc0a300c97428f0329c0f72a5a816bd244108010b665421a2178111c8d7a435f235fd1ad60d6e035c037fc0e2406d10703838582024097a462f8176017b491500b89282b462fa801863b22b181bfe870153ec835ac1adc0d7a06e381be80df80e2704472111920241ccd095e810c44e8a89170246130d89858b5f87ff03fbc0ff08eba078701f300fb40fde134ba4c84298a0dff4380a9f64111c8446495e81dc51ad60d6e07ada1fa94e8a8dc7071382bbc122e101202a1210c80a3007a44270813311a0c8d07466381994198c06910ed5855cc204c31d91ffc0ac613f409fad192c0ff743228198822a087084385238590d6c0d6f035c037d80dfc0d7f0447210c421384c0e4f8a27e213cda7aa87ff03f9d4d20866206ffa54fd3a5c2d991ffc27d902e2247800bb007d004bd29e113d0c37fd0e028d6b06b7035e81b8e0d8e071382239088c9012021e07334819c37fd0e028d6b06b701bf01c4e101220f50b6647ff09edd1ad606c506ff89a400b8891e002ec01f4012f4903a491b06d185b3235e81b3e0dc7037e0381812f485d805ed2198825981ccd13a5903a85b323ff84e8a269002e2247800bb007d004bd2367d0da28d6b06b701b140d7c48d616cc8c76423b023b84f0805c446ffa1c051ad60d6e06bd0371c0df80e270223240493a8476ac55d434b80d3c06a502b822ead0c4a2d1a16cc8c7642eb02eb80bb0097a46cfa1b451ad60d6e038901c600d7c06e506fd84048088c891702460150916be8cb73a4b2737539d09d204eb68dff4380a35ac1adc0d7a06e381bf01b1c0e27044724048399a274b021889d5847bc2d991ffc05c448f002f383f3431d91bfe8d6b06bd0371c088c891702460150916be8ca7228b0c7642cd02cd85afc3ff81fee85ec0fcb040046ffa1c011ad606b606bd0367c0d78044644bd2108422043ff815f40af70fcd0ffe03fc217b07e3c100116cc8c76449b812f04d4a85f213802305c264240be190c8bfe135d0690034a0156908128569433222b680cca067c0343025784d742a6c0bfc16490ab508d7431d22cb80b320eb602b52767434a4235d0c748a26028a83a980f3c89974ece8d06834b219a8342426b9190c9ac50d0d05ca46352351919740cc706ab0c4f87ff03fec0e680761078b03e7c0fa00fbb07f303f9c1fec07f8535609b0c0fcc8ffe135c89b384dd81fb2122e23de158c26af05b323ff8158c06c506ef81bc80de80dee06ff815880b8885d002eb02eb8175e094603dca283c4da40ee7527021b090d6c07054d5b0ffe03dca98e908f8997e158c05791362235ac0d8a103a4250835ed17ec86b60e0b0ac64d790b66456302bdc179c05c446ffa35ac1af407041353088e85b323ff816340b1e03f322bdc179c05c446ffa54fc83d435ac0e0804a117ed0ac60809219800e2485fa46b5870484cd8bf69305a35ac1aee06c506d3836bc1bbe06f2037a037b81bfe0712080909a501ffc0fef08f007f884a3268d82948188013ae27aa1ffc07f208f00fe785b323ff8158c261608f0017111ff6073403b083c581f3e07d007dd83f981fce0ff603dca1740179c05d605d702ebc0ac407e6450782c781ffc263a4473811f04cca266603f62997c1dce8b27020022098284c221a0af22bae1ffc26500773a997c0fd885794a8f05b2431d22bbc4a4c1efc0852816f1186e0c6a465d032ec190c86b0466701998204c4cd50af20441127021b091b0c86b606b701b280dca263e4537010010814041402202121114ac44c608008542451f01309221410011ffc08f7424281284104c07a6428c898b90912048c277d0cce0d61088646bf235bc0dfc0ffe130fa988815d607ec4577896a00b4a16c216b405ac02bf0589930da2bb84b5005a516bd0ffe0575816c50fd88aef4b51040045b3231d91ffc0be607fba2be8183e8e16435c035fc817c3ff80d720d7a036081b241b5606e106e38373c0df80e060707897e91fee8fef433102be88a8410011ffc2577423b0121411ce094612dd03fb80ff087f9072f83ae81e1c0f9703ed01fb81edc85ec08f023f1d0e00870143812283c0d6c0d6e06b781b780da80e2706db8404813ac25960200215094ab008864447210d00912043c043d0914815dc09fe07ada1fa90a4287c0420a01930119e077142c8893b5084a054e045782568472e883f4bc28cdf87ff096551634259b428c09560111c8aee057d02bdc0e680761078b03e7c1f760fe603dca1f991ffc0a0f059383b9d0a92089f030e04ac409e09dab0345247b455dc8e612a1410014b2e054245ad902f82002245d270c10014afe082605b322219111c8489048b8123010f40afa057b8150920248661071322f690d6c0bae06cb81ba81bde88fe18ec8a7a12ac0221909180b5e465381284290c3ff849ba0ffb039a01d841e2c0f9f03e803eec1fcc0fe707fb01fe14a38847c12b201f99163c956608a4235a16cc8af705e7022390b8889060380a35b81c4e101202c905b18555a5578413040087ff0317c17b485d012a52283c0a0c050a03dca1f051dce8452045d88cf87ff094f449c03b9e168e15d229ba0c36031d249ecde2416c9242c141b4204a15288bb410010b648ffe04a301284104c07b943d32223915dc057903f62949808128cc64334a331c0cd40d460351016f10a940c3724e7054e021282ae90d208d264663819a019cc06710ec19140820022d9918ec8ffe047ba1b191b1c8d8f436421ad81adc0d6f035c01af00db0070106d501c540b888bce02eb01f99163c24e00773a142841a004a1041301308110c888e4577015e40fd88440426f22958149e0c9743e0a193049da854e124e292610c4855ca0c748409524ea19990c480cce03580c86831d23ff80a5887c1432aa2b0841308868593a22f820a02c9c46b431d90bd811e0438021c050d6c0d6e035e01b601b1c06d4071384048399a24c9047ba1668166c0fde457d0b5f9261228f810cc249742a12221909b4261a098404310443222390af40afa060b03fb80ff20eba07cb81f680fdc0fc7458f01001494e077144a303db9141e04141217a29b808008f6e420a249e82002142841a00440426f2251808280a6e07b7282dc242456e8204c2ae90ab49dab42a517ce9144863a843304d182188886845b94f782002305823c085e606ffa1c010e028d6b035b035b81b3e0dc706cb81b380db0071906c701b500a848a3a051d8130811ee840a04a3025e948ea848c021e032dd18b612da137c04b651032245809fc32de09d82427460b8305823c085e906ffa1c010e028d6b035b035b8141e06b906bd01b041b3e0dab03708371c1b9e06bc036c036380da805425227228f811eea21b4220810f0130c04a109a1040043d221485098408e7024101200110ca42f03b8a9101097804de020504408200225e9084204404258020b90f80854811c608f49472e8c3705f5812783b5685ca4bb88cc6820022b18119e842002202137909780a97105d0a0f484b06681a4d23e603b8a900c46c4a41e02a12129118548ddd08008b6646cfa1b410da286d246b581ad81adc0d6f06bb81ae80dc406be03848361c0a4288e7024101200110c88cf4210011010948060446ed0c7651f3a12880bf0097f51850367d0da086d142a1235ac0d6c0d6e051f01b141b2c0da7036b01af80e1208f74307288cc0c08065904c30246d0882134247642d9a476885c511db08f480f80a3dc11ea015091b8e92990dcb06040258025f91b3e8d6b06d3836bc0984137a1eb6a3cf46ef238c0be7076ad1cbc10011b3e86d04368a35ac0d6c0d6e06bb81b641b7606e2035f027580a4288e7023e01208110c844042108108013fc07c04be7076ad1c2412880bf08dd216cca36251b181509147c23ab43008171146cc37fe16cc84a104bfa367d0da28d6b06b701b141bfe0718035f01c2411ee85c4430721338110c848c062d0cb7854d129e846ba84684574040942a7022bc15748464434822478198e54ba0c748cdf43392331c0cd40d3e06af01ab9141416c93dce05bc4204a2a6c0bfc04ae031302ae917568690466386a5833406718252097f830721738417425fd1b3e86d04368a35ac0d6c0d6e06d381b580e12060e430202618086413421ad60d9f0250897f8250a30a820022d99158c231804bfa25f9467e8d6b06bb837fc0e3005c44205020980c0205dc025908c14196e854251a281100110c8d7b46bfa1ad80d700705070b22c88473812300a428886437121ad86bdc100116cc8ac606bd01b841b8e070407078150917ee040a0413014850c1c88864473818100c02044042e221af10d6c1c020c748d3e43502331c199c06790683019d00d0206b0049f04055190c885f02fb22fb918c025184bfc2d99158c0d9f436821b451ad606b606b7037fc0e0a070945fd0a3a0250015090dca8d6e0368897f888b06e5822a0502856301b910dcc86b606b781c140e148b2217ee05c44300860e82662265d09c2130612dc22c102d9218e9178c0509116b884684588a0f60fb5a13b00d208691469324858198e06650334035581abc067a06ad832191976063446352313d0c3005d404bb212e9138c24fe0c74917b466321999198e0cce2efb09c6049d09778563038791c3e86b606b701c140e120bf70c1d0d3e515ba331c66fc3db9141c8a3228ea16ca0a080bc6456708d7442708ae811cc84563b05091f0232222bc204c7b9d123e044e08cb06290c71063a5146a109808128cc64333219a5198e0cce033501ab00d6006a245050b6646ff88a75239005c45124818a011ac848044dd0b6646ff8553d14c41b04114c235a16cc86c506ff81c6011ee91c802e2289240c50046a448b0cb79145863a91028f6e908d07dad0d208d264663819a01a7c0d5e06ad889f46434271812ee8976449d16bc82d9232ec0c688c6a431311cb85b322b181bbe06f206ff815880ae88aa70b890d6f06bf088e82a12852d11e410c056b421ac08b489861adc363a0a22846002871a3b85778551836281c60442023de198c0cd60204a15388e3c1ac1199c199a1ffc0cc6069701aa80812860002a70570846b250980d828d864443235ac1adc0da703728261909b4150a16cc86c14362235ac0d700dff0388817110c5018e2094c134212368b17421d136783808387c239018e2446c31da1adc0d8e2f3311c8031c219603074122510dc1b590d6c06c211ad0400420a08d6862b06388271012a04bb416c90a3209c6024e07d5534c496a5467fa2b380cd422180693816f1153640d6117611aa0864221a11ee845c08d50d3e43512331c0cd406900334840d50a9c10260b5432de18ec86c6436421ad80d7006d8038a826f914ac325e0b54246e3f2207714493883c115dc057a02be01fa91f8ea0f60faa81e9142341f6b434821a451a4c8cc70332819a01a7c0d5e066d01a541a8e0d5b10c9882241eb6843210e10879114f4843e0c748c7650da229b8147e21d046b581b141b5e0712047ba325d087806550302026fd190c894f04bb229a90e1c18e918ec8d7a0443210f011ee86c8435c01c54192e86550643232ec0c3431aa436c8d6b06bd086f011ee843c110d0d8e4364235b80d700701038aa14a86ff81c490a5486a11b5686d646b581ad80d8a0d7b047ba221908780f5b4fd804098269224dc12ee84ba42710253c1eb6a19646b581b141b5e0dff047ba14a8087809bf4f2c0777c204c35e81b8e211f110d08e7023e02198147c210f10b5216c91ffe0dff4380235ac0d6c06b906bd01b241b560dc7035e022190812843004178110108a2048442ce085c10be80ad742a401528105c85bc449b812b025d4134909a28937026d012e912ac82aa4274214a0d3501f010a1808bb10ab235ac1b4e21540443235ed1afc86b606b781b580dcc04d142a12293c4c341b0408a2233e1aee040944178110108a20a4f0467a15091b0c8d6e0dcb05b245b3218e918ec85f402fc017e40b888c9742e8019540b788c86449d815281874172a0b648b6647ff81c491c4c8d6b035b035e80d920dab06e381af0110c84094218020bc08808451024221670423e85f402fc02b5d0b88854a02e805bc8268a13680a849a6a028607c082d9233190cd28cc7033501a400d440abb455d21528153616f20a740a7e0809218300e248e264713a1c511ad606b606b7035bc34d40d7a06d581b781b6c0daa03e02221909a289d604c321360117627fa19f48cff4663819a8198c0d273ed720a81059a239c25ba1d804ed30833c41ca8e16435c035fca2242d9941780610460fa40e00be80b9607e3a17110ba020ac03d2228f80bf2088e46bda1ad81bec0ac6022882cfc8fdc102820044b6016cc8c76505e022391af48d7b46b581ad80e2406d60ed681e912aa68b6642eb018240b888b9a3b5d1dca443301e913eaa85f63b5f059c030e01524160c6aa23fba8d6b06bd0407c3b5a1e920e2a86b80d9109c6024e1dc183e0214302a148188411005b2431d27f751ad60d7a044722178203e07a4428c8271809381f55467d233ed2d4a8cc70332812a40d0a0d3e06af0341c3fd484cc42fb02fac190c8bfb0b7904e2267d08e70ed3081bc1f8e8b66456304b0d1ad607121033a4048086204510447275901af691fb435b045cc1bec0705060fa2e583b6c85f9167f10381033a35ac1af40e0f0447230790be8772a0e2410120218818412f30223a16cc85fc10092239c08f81da6101d87d543f6007a447ada2198147c0c060302817110fd485f81024022391af48d7f46b581ae00e240e163cc70b66481c0182817340fc74ed7269a80dac87c0435b01430149e06e40a8508d745b3233e919fe8cc70335033980d0a0d270473280680b888b66421881144111c8d7a46bda35fd1ad606b6035c01c480d740e16080907601403607ea4a2b21730173420ba3b84525e180c060207ada1fa909c404a9021b014944d747f1519f48cfb46638199419cc06800342834f81abc0d070feb01e910a3209c6024e07ff50e028d6e06c70389cfedc235d0b648b664ff5816f10b8a0beb02e221325099886020260a217c0fd484a9021b026b90a4a239a0958063a4feea35ac1af404464447210d010bc16a54266226b90bec0526190d06c503890732920240a6f028801430ca742d99130e1faf026007f300b8885f8080fa10c8094c7e66180c060207ada1fa909c404a9021b09ab82d922d993eaa07a44fd607ebc3cb005bc469f2331c0d201fb007ada30180c08060502e221fa93b840fc742531ed88271133686ffa35ac1af4407e0ba01e43025603d6d097489370fcf237fd0e028d6b06b7035e81b1c1ecf11ef0b6642e2217e00864088e46bd235ed1ad606b6036281b5839948a7609a505b24f5487d4d0a34044e048f8119519be86704338a331c0cca066806630343c1a7c068a067f034983eaa07a44fb587d9908129f5d0f2c016f10ba01e43025603d6d097486040302824dc3d9c07ea4ee10fc78577015e80af807ea4ac00fc78204a16c93eba1f3202de224ec097484ee44ab04ea86ffa1c051ad60d6e06bd0363811ee8490203f09c6024e097782d9277543c781d9c03d227b9c3df21f194fa1016f13c861f3247ada37fd0e028d6b06b71eed849d825dd0974853402988255810760464466fa19c1198e0665068781a2809d40c3b13bd0b6642e80790c095805c447ada12e90bf009370f8f235ac0d8a0712047ba404808640490021e0307d2f3011161b560e0f060fa29e80864134a0b648b664f80816f10ba004094333233380ce810154242823dd0d8a8d8e4364235ac1adc06b8070781c040e2a05c44809017e060fc24ec12ee8a6a061b831a93b3a1ab20a54043c137f05b24f72016f112761e5844bba37fd0e0284e206b5835b81eb68d7a06c7023dd0920043c02190445846ba1a813cec42960ba01e4307ada18100c0a07ea4f5e212b0097489370f6c079647e3c7b391bfe870146b5835b81af40d8e047ba12400878111a16cc85c4481c017e008641ec20308a29e8202484d24389235ac6d5c383d1c2c8d6b035c0455c1afe11123c98040947e3a1999199c0674080aa121411ee86c546c721b211ad60d6e035c0383c0e020715081c1e6382d922d9908f804920eea81e9110cc1e3c0f1ba76983cc40fc7481c079f4214a1d9c0f2c016f10ba005c442fc01025198c866646638333819be06ac033a04055123c04654f42219703d0604ba42ea06348ed1061184ed8c6a8663819941a1e068a027504ee846ba16c93b381e580f39816f10d409e0e466702478a3842d990ba004ac0f218171109748f5b42fc024dc3b5c8dab436b235ac0d6c0712038404048ed5479453b381e580eef825d909c40f5b430281fa915de789a16cc85c5049d8171112ee8c0602710f5b85b3279003c9805c442e29e418ece833e80d201e4307ada18140fd48aef054d8aba8271012a84bb445dc2d9417400c041de7457787ea8577015e80af807ea4f160fc78f1aa43b880947698111c8d7f435c03858183e8610481c0788c7e3c78983bce8409454d8331921ec2aea2ae886904ee78d2682d922d990be80b9602e221740175e1df84ece078190a680a6a0f07016f1186e093b02a5031a90b948d5a43328d47869f21a81198e0cce066f819d008c88455202b05b24ee0a25d91276083b02de234f90d408cc706670337c0ce80464448f101582d92779d15de07ea4ef7221ec1eb684e20ee0a24ec8bbc2b18088a8d7a46b58377c0de4056215d705b24204a33190cd28cc7033501a400d4468fe0b6484ac0254816f11eb68d3e43028331c0fd486903b8509c6024e076b512ee8cfa467f2331c0cd00ce603389d84828c9dc3842f021980f48851904e301270289e25de0938133215de55d212ee85b2467d233ed198e0665069f0351c0b788c3702a505ca856301e9117ee89c6024e0193012ee861c38650a3e09a509c6024e1d9f82128409863b2591c0c08325e23262d9a258837fe123c0464422a8409870b21ae01afe463212ee8cfa46639d50867d233f9198e06680663033980ce276160c74851904e30127012ee8cfa467da331c0cca0d0f06af01a2809d40c86430d09de821884458204a405508aa091e08c90629192f1d6842ce01204120c11730a62822390f308d7a435f235ac1adc119b06c303f1d11ac850c0dfe07c085b321841183e8cb745cb031682e2450a514ec0451021891fb831d231d90a400a3e064ba1e910caa09c6024e025dd19f48cfe4663819a01abc0d5b0643232ec0c340b1e18d50cc608131d4a0e9423afc0f9c07f13a5f0c7645dd874e911ec0516051703aa81f3c08ea0e7f010012a24896e0e2da14300a2068ee18ec9d3042cd02cd80b629cf2450f03cbd178c152d1f8d1d2e0e7f1d1682002225c089807600234271a463b410013a2008173a490ca7192f0400463b273f83a361d16428b028b81eee850c38b70c7642cd03dfd0b62850c39e514c50dd5073a914de050c0288195b84f7874250eac07c507d781f7039fc740e399c1ce80e7f01ed80f700f66062f8531437541cea45379876863b22b180a1c1cf202d8216c5166c1cef447501918399a99ad0dc9040046fda716037f473a934e205b14483048e0963c5088e654329c2a14100118ec889702260226811de047803b001d490a1c04694360a1b091b0c8d6b035b035b80e240dba06fd816c10b629c0a463b2329c0ca027aa09d8732218ec8516051705428a628507847bc100118ec8c5f0e50a16580b340b36039703adc0f0807f207f5816c50df88dfb437f235ac1adc0d6f06ff836181afc088e430e072881f8c8b1e02a481048086408d647a3a2c18143c1aa84797a2ce838645dea207054b6393c8e9b077d9c9a8e3b0726039348f9e2a251baa0a629c3182002225c089808ef03b00103808e808eb074fa2878245808d64360a1b091b0c8d8746b581ad81adc0d6f06bb837fc0e2406e2035f01b940da411e00a0c85158088c854244bf226dc2204100118ec896e0e0d8715038c288970226023bc0eb087600aa1811a10d828d8646b5835b80e240dfb0384844b42d8470c508008c76428b028b8347605424372a1b991adc0d6f06c3035f88c34100118ec9c34428b028b8145e0726075383aa81f3c0fa6023b068ec0a848dc74372a1b991ad60d6e06b7835dc1b5e0dff06c3035f808d4888e422321150086804200cd099a28e18a205c20046f2831d470a80b6086fc46b581b1411ee969f322d1c2302d8a1bf11ad606c5047ba2458c8b4453022a01c1d047ba508914de68ee122c091a2d3b08e7023a023a808f81a7102d8216c5120e0b3e0e07831d9381a6e9a18ec9c0848a6032d822a045aa0b48325e0c386fea1ffe1baa039c01d040e880e8f03a481c6837c885a40dfca16700c380b1e02a49bb0831d231d91ffe05b1437e237e90dfc8d6b035b035bc1bfe0712071701c28192e864c0d34839e90c380b1e02a49bcb82d821bf11bf486fe46b581ad81ade0dff038901c601c5c070a031d231d91ffe061c058f015243760859c059d06f08192e9a69073d25de919f48cfe4663819a01abc0d5b0643232e8635416c916cc863a432a832191abc86b04663833380d5806a00633a18880c4c0cb742de218040b8a1712347a6aa21ffe07d2073fa3e390b2a1a7102d8216c5167c6d6216cc8fff0dbd83a3c0e940e864dc9016c10df88dfb437f235ac1adc0d6f06ff81bb80e14103803082464c308c31d9370405b1437e21bf91ad60d6f06ff81c180e24070a081c0184128ac06590c6f0c9782408169022628d6e06c301bb80e02676a34e205b042d8a2cf836e01b710db906dbd1fd46d620c246d621d8e6d620e6c6d620b6085b142d08167009020906059f06c2036b21b5847e7a1870111c86be46b70463c1b0c046845830162035508548157d1b5308a60451522a00d6b036290f5820022d9916fe0fcf430e04515111c8d6b06bda1af920ac0d9b06d781ad81adc0fdb48c781b581b0c0468422a0162011740560455f225ac0a9004160c120102512ac1b140d982331c1abc6c9a19f41ad144bb210d0086c09c603d823d3d137e860909a508d742d9218e919cc0cef068b834f811cc8a470435827e9091086240313018c00a640c86491f05bc86b32359d0d688cc70332833381a2e0d3e06af033ec1ab406a42fff0400446ba16c90c74914c08a2a223922a00d6b06bda1af90d8a06b606b70463c0dac0d8602342115021ea8fcf430e02c1820ac058807eda2af90a9004160c120102512ac04180d5426b45198e0ce606778345c1a7c0d5e04732291c091089fa4535814c80a6806240313032190b78893b05f50695c25c418e919f406ac06b306b100c648a5f065d032ec13f48c864346219946afc18e90c480626031806ae4190c8a36064f217d00bec04d21e9f08d742d92357d0d6086b24332833380cd406780350033a80b7888e6449d8291c091085340971063a4d4e0537418d48cba0643235790d608cc70667034d80d325e320d5897901ab50ffe07ff83fec0ffc073403b083c581f3e0fbb07f303fdc0e9087c14d4281f990b2a1a7102d8216c5167c05a422d51a72421301025198c86664663833381a8c06b0058f018e92f9c95ba461b824ec0a9405ca431202fa8643469b90dfc8d6f06bf118c87ff02c7820ac07ec45779a5585b3217e40ca88c1f4308a2e5c0bac17120a3209c6024e025dd19f48cfb4663819940d000d07026084c9864f24a9c67dc692d1976061a063521ab11ab68cc70334033181a4c56020b64863a4abfa18900c4c0c8646af21ac1198e0cce034801a801576854a0b790c4e32bd05a511ef05b2463b23ff81ffe195b4289028bc0e4c0ea7077d81f140f9887ce07cf01f411f4c0fa7023b019180e808f2647b323ddd164e1a0c45dd82f18177c05e107c7a16f11a7c8cc70683065a4111c885e02002209c0864107d079f218450a3209c6024e017d026642b18338a99d70cb3a67e908cc153e4cde210010ae40ae70cfe235ac1bfe1038020a965186ed0467855f467c933ec8d6b037e105686ff840e020ac855231ab19ab02d8216c533ca04684360a36191ad60d6e06bb836bc1bfe06be3347114546b5835dc1b5e0dff081c066880b10088e42b02460c35f411a1207005880ac1082f0ce981119086865ba1af48d7b46bf235fd1ad606b606b781ae01bfe0df6037f03858207018d30b630ac607c7a662d08a819674200210d0084019a10cd5816c533688d6b228b0b6642fc018451734267e158c0d7706d7837fc3344088e46bda1ad81bec16820df886fe46b5835bc1aee0daf06ff835f8111c885e32fd056c043d83d5909c404a805230567408128ffe0213025d919f48cc7066b01a141a2e06aa041fa26b913f4855003120bff8cb4210d0330e8b472a7d04004afc035dc1b5e0dff0cb48223910bc196f05b321101086409a6079f21464138c049c0b52812e1129e16bc426f21714180c1712105e087607ab2138809500a462b3d0ac632cd0ac60223235ed1afc86b606b7837d80dfc6412088c8d6f1afd061c02a48536c633c31d91ffc0fff0563065391fee864507f7a3a3d22a08708438524270983c3ff81ffe191c07fd81cd00ec20f1607cf83eec1fec07f843a423cd90f8287b94593810011ffc163d4b4f823dd0d8a86c646b581ad81af40dda037e01af0088c888e42d82108010bc105602c40209c08640440455f01e99134c07e6428c82718093816a505e3015240c385dea18ec8fff0c81a19100ff4990e0e9506fc437f235ac1ade06c506bf023dd2c6a111a164e190b2c7905a512370ac60b4f823dd0d8a8d6b037d01bf00b4016c61ffe1876039c039d81cfe074103a201d191d1c0749038d01cf11cfc873e4c7903a19178c62aa0b2a18c74c73240e11bfe870146b5835b80df80d8e02d82245847bc117011ee86c546b5837680df8056042c405b085b3231d90c2086114b23819480c1085b142ed037ed2306158218ec8ac60308a19482d0431d91b1c86c846b701ae00e020715081c18b6863b262d40b6085b142d281690226288f746b701b150d90870106b581ae020700e0f038a84350308c10010df88dfb46b5835b81bfe0d860377040e008d084150ac30aab0c4302c9c310e08f742d2816c10df88dfb437f235ac1adc0d6f06cb01ba40de80dee06ff81c481c0e070a048da2d990afc188b42c52515915cc0aa7060fa2e585edc10010afc058a420515b087ff9882846703ffc08b808f74362a35ac0df805b1482b016701d0e8aef02a482c780c3817842f2d0c764b4ea1150119c184b077581e610f228f37039083a780f240f2e079381e642d3e1847447ba4b90177615430362a1e551ad60d7a037e0383c088c85b042d8a10d00b42105602d201e59192e8aef03290307d0a920b1e0bc2017f0b9b460f11776184705e3183f863b25a7c11ee92e40362a35ac0df80e0f2c710fc74bcca60a8200410012ee00fee03fc8397c1d740f0e07cb81f680fdc07c047b725fbc1f8e964f081c0117011ee86c546b5835e81bb4088e4413856182d9218e91ffe0cc64332219990cd28cc70332833380cd40cd7067d035180d58068c035301ac00d4417ff421422558106c180702de230dc127605ca4bf984b8831d21898175689fa45fd0297c190c861a0c6505b24bfc05af00b7889764313014b84fd418e9186e093b02e5225dd17d40a6a06432189031945e680fd48aef0be921170117408f74362a1b191ad606b606bd01af0088c888e422022178086409a603d2227180a32049c0b52812e112ee96bc42ac030dcbbd45f250a9417ce0bda040982d9219a52b74866a0313133f82d9218e92f6804094663219990cd295ba4663833380cd406240313035180d6006a20643216f10c34093b05f505ca8bc5a10d0088c845c08f28d7a82d9218e90d200d460aba0156908128a9b0333219a52b748cce0335018900d6006a20643216f10c34064e049d85ca8ab48117047bc35fd0d70385a0812854e0aba248100d2086914663819940d300d37057d8aff84ab010980a9c1574441fa1a41198e335a0c748cc64333256e9198e0cce031201ab00d6014dd190d09c6024e012e112ac04094b5e2331917d605ca46638d46820022d9918ec969f047ba4b900d8a86c646c7235ac0d6c0d6e06bd01bf01c1e06bc038081119111c85b042d8a10d00840085e02d0816700b4810560413810c8192e8440484a019300ca409a60b23a307d0bf805d602e2217142d7297080b8f85ccc2e54075103bd01ec81ed607ba03d8a3da90a920b1e0b6382bbc0812854e08dc857082d9218e917bc05f007eb2152415de0acf488f0adf82d925c542e3284960497012601ddc861c028c827182866277a11ae885a072d2152415de111f15bf170043e422bbc0a92434e11ae84480225022580ea08549058f018700a32058044efa34e90cd4345a0b648a860543815101f568b1e0577844a02ad416c92de016e507bf01ef91e768b1e02a482bbc138c049c0abfa51f0097085d40903097782d9218e9184c0c27030a83d390a32049c058f027792868319e11ae96bc0b6d010250ccc96c746670236808dc07e8433a116782d9210982da48cc7066b034f8107e85500b790ffe067d01aa00974849c03d122fb8163c05490577815388f8418e90cc886664332833381ad406b006432149019740624195f05b244ab0255c8bbc3ffc0f428780072b83abc0fa80f8e03f201ed10a3209c6024e05a9409708977420d010a108128cd746638cc6867d233ed198e066503400341c8b5c1224122c479211ae85b24b21a2c682c7a0fee03fc8397c1d740f0e07cb81f680fdc079843e023db92cd28bbb031882f180bc20bbe07e3a16f12ca08d3e469fa1a81090a0cc70332833380d120686033a01a042a9c88e646b5814681b2c0dff0389057810868043c022803d6d09e084e2025402918ac9c2c781f8e964f081c059412ab88d6b06cb01bd01bdc0e1a038902d9918ec95e04246015f8162c858a45db8171118bc8a96032c041f4308457e847bc37fd0e028d6b06b7055701b1c23de21ee15c228da33ea16cc86104308a30188e4c58fd2c7a3c3a0c3805492a47163d2c6904c213770b270afd023dd2c6a05a52a6505b042d8a4354308c1230a9f416c90c748fee03fc8397c1d740f9703ed01fb80f3087c047b7257d517760bc602f082ef829300fc742de234f91a7e86a0466381994199c0d060343019d00d0206b00afd023dd090a154e480aa35ac0a340d9606ff81c482bc08434043d010f00fd48f5b4271012a0148c04d444d72130117fc049c042f832190bec1332080086c546b5835e80d8254da080095f1047ba56d8362c56e029300fc74aae235ac1b2c06f406f7037fc0e2410380af0212302bc2862202bf0b168add15d285b3231d9088c891b435f216a821380d6e064ba18450ddc0bef02b022a982e2410010868043c07ada138809500a460204a5708135c85fc03082385920fa86b8041391488342a3439198e0cce067d0346812ec841913f50cc64a76957c8200256b51ad60d7a036082239299c041208d10b6649b385490555436580e241591048da10d010f4043c03f523d6d15de04e2025402918267c15740204a33190cc88666466381994199c0cfa034301a04097084d4424e04c0831d231d90b5405a9064ba1fa90c980aef0abfa1890190c8d5e43582331c199c06900333055d0204c55c82ae80409431d233190ccc8cc7066701ab00d6055ae1974321a084c054e1575063a434823499198e066806af0356c190c8cba0c6906c546b5835e81c1e04464447210d010bc557a15de0a9a08bd8aba843d955586b7070186bd0383c088c888e421a010f010bc043228cf06104308a17e40bf00c97430085c486bd0383c088c8610421a010f00bf80f5b4271012a0148c26ba0b2a103846ffa423d1ad61bf2080085b046fda1bf91adc0d6f06c3035f808d08412111d087a05a70111912368d7a46b58d96867308e682ca816c11bf686fe46b7035bc0ddc0d7e08ce856182ed0610846ba53a82a36151c047321120112c1606167654521a6c8d374663819941abc0d5a29c90cba2583061c02280582863b23ffc0a2c0a2e07d381d011e4c8a1e02a12371d25a01b9612b427ea14d618d21b1c86c846b701ae00e02071508f014568362a36391ad60d6e06cf81c0423c04a56114c09460467a1b051b0e8d6b06b7837fc0da411e012ff0cc7065d81ab031a4339919d48cc7033501ab00d6414dd238d0cc64a252331c1976061903560c6a865d8186463541ab11ab68cc70334033181a4c533e19f48cff4663819a8198c0d270a2604098a4c25264164e0fff03fd01f300e8c94c403cc2287899ac25b8178c0509297f11320d8314a30b65040047ff81fe80f9807464223222390868085e0a5983db90a1c52be080084ec0a5721430283c49aa2948887a0936a21ec11ee8a7e0362a35ac1c1e043228d90432292d0976425c2109812760409499f019a50ab4866a054d933f85938f0e8593816507e3c1524164e0fee072f83ae81f2e07da03f521e910f808aef04e3014640938147c04bba12e1084c04a80204a33190ccc8cc70667034180d0245ae19f48cff4663819a8198c0d2708bd8abb8905216f10d208cc71a7d0cce033a08e6847321a41198e339a28d294680593879885938f6e859381e911eb687c0428c8271809380a460254012e119f48cfb4663819940d0a0d0704d72448026642d9918ec8611430821808180e472a289a13220998943519f7119f09a90426054f855c866321999198e0cce035601ac08e342c9ca184331c35642d9918ec91e00308a18410c0405c445f782e78192e897f4389235ac6cfc1994683c47cc345412e10d14866519f70fff08c6074688e40184523ba184218ec8cb616ad1422047ba46310d7c8d6e06c30114446b41b151ad60d7a096e088e82428239c08b8505615de0a9a0ab50b66463b21845279818421ffc13020a0884c243fc450110cc44bf60918109c0223218450c208d7e49dea35bc37342b181af693071afd040047f703fbc0ff20e5f075d03c381f2e07da03f701e6126000b66463b22b181b2c0d9b06d3836bc0db20dbb03748377c0de406f406f7037fc0e0c071202b10404827088d7b435f235f91afe86b606b7035bc0d7006e206c301b981c2c08cf42352226c163413b80308a1841277a13c7448b81509114c0ca6064ba14850c0205f80b890b66463b2246d14ae0c9745f7817110bb405d902bf058c863b224680cb2054246530c97820022d9918ec8bbb081c03f1d0a12054909cea12300b5205aa048d01618192e8542428f03298147e09d6060fa13080a00040a02eb025ac13761822114c0f6e430e04ac40812842609c7221e8087807ea47ada2bbc0a9c04e2099f0ab7848da14a81eb684e2099f02aed0ab88aef02a602ba83f541001088c888e481d0123008740917021e01fa91eb684120413010c809c408cf4361236190d6c0d6e06dd01b880e0a06e503848150926c6903809b204d9516cc8baf1555057e0b150b1a26a90b66463b22b180c22861046530325d17ee8521430081960173609eb44b5014084ebc16c916cc8bbb081c03f1d0a120aef02bf01524267c055a42a6015381536058c4204a2eb80cd285c44335017140d4416f20d208d274663819a8198c0cff0204a1098095225da1ffc12fc447384c7c1fde07f8499081119111c84890993a35ac1bfe11e0248d1267080107124713a35ac1adc12c925190d7a496112d2863b22b1826148489024502458088c8d7a46bda35f91ad606b606b781c481bec06e6037f0404816be8542465385a08981048f51ad64bfe0d6c0d6f06fb01bf80b402d7e080086c546b5923c838904048164e4b021ffc12e4080904bd01fde07f8496604b4891ac4ba811ee92e7435f235f91adc0d6f06c301bf8164e4b1e0d8a8d6b06bd01119111c8b2725c10715496281ae00d9023de25b808f748f524b14809410010d8a8d6b036091858707a38591ad606b80362835fc91ac35e90d7c8d6b06b7037fc0da24a8a1b1c928e46b701c048f04329c5afc2359090216c60e248d6b06bd118c88b41012865d8c868235236191adc47b20e028d6e06c7103a85b32184115d68c1f45cb02ebc5edc15091236851e214508d7466321999198e0cce069b019d00b048b3b11cd0d5a43328d678563025fd0c2284a117ef11e004bf240b84bfc46ec6fdc1428084a121615750d7a435f235ac1adc0dff036882d9912fc897f44b3812902e24109408b011920d8a8d6b06bd0367c206425fe0b64921602ae2109408128cc64333219a5198e0cce033501ab00d6006a223a105b246af21ac1198e0cce06a301a800b788beb0b950b66425e01760105c85cc0b8904004447210c411ee86c546b581b0491cc35ac360c2d9918ec8ac6047382d3810f4044646bd235ed1afc8d6b035b035bc1bbe06f2038301c481bec06e6037f0158820240aea42bb22d7d0bb405a046438329c181c852a0a850400444721048104c08cf44bfa361d1ade1b4a17d4327a08008d7a0360822390824233e111c8d8646b706be88c608f787ff048c1139c04e81e6d0ffe07ff81d21139e1cf208008709470b235b80d700d8606bf8233d088c889702170383d0e128e1646b5835b80d7006c506c3035fc11ee918a119f05b2431d21a411a4c8cc70334034f81abc0d5b08e3218f08e7c2ce8643416c90ab48ab642f1010988bbc1990204c16c90c7491db42ad23098184e0d264633a19a06adc22391af48d7b46b581ad80d8a06ca024208f783328d5a861b85bc86638cfa856ba15690d2a86650d2306be06fd9074847ba41c911fe0dfb48dd88d6889908f78223216c11afc8d6f0dfd0b6642f3017a42e242d99235a31da0b648bc60284815690d208d264663819a01a7c0d5e06ad84719197606344635218940c3016f2192e8bef0b8911a116cd0956107f05b2431d24700190c8c2606138c67865d0311c31a41ad81c1c1822119e8d6e1b0d0bef192f05b24697234bd198e06650348034fc0ab485de02f005bc864f82e6c5fbc469c0b8885d90300831bd193e325e16cc8c7645cd82fbc18de8658192f0bcf02f205c4888a8d0686bd02239104e100216cc86c506ff823dd2070061143082463c0ac2856042e7017682e241bb91adc06be0218888e86b586e9847f888e8200235e80d82088e420908d686b70dfb86b706ee86638d0686ffa1c051ad60d6e037e044c45afc1098204c307d0c208b9617ef040942de219a50cd41a8a1c1e8e1646b581ae00d8a0d7f047ba241844741304264431d920c245161ad61c4a207a104608248415021029092088704444228084e808a984470228e85a1228d04e109ad04ac081306c50383023dd0878182211ae8f9b03f808e685b3231d90be40be6183f0e16484e21ae0120c0d7f111d113c059385b08563035e80df4088e448305a0846ba3ff81f3e0fe611cd08d7489c023991c9c44de1cbc0b2702d8a446921ea8e0f46b586c5863b236381c4e412e167c325e0b6286114308219480cb2325e0d2086914663819941a5c0695056da2b3d0bf842760ad08d2e46638694885ba165485342c9c88a434fd0cca34be127413261adc1b46198e1a160b62908f02ce110b846ba1df80f0a239a11ae87c403ec08e685b3231d921f410434836240e00c2286104329017380cb20c9742e221c490bb40d6b06ed05608577843b087ac18703d9434b9198e1a4218ec85a502d2023dd167c0906064ba223920461c4a11ae863a463b21b150d908d6b035c035e80e2a04464447210d010bc10d30473216640ad086944663834b815be85fc060fa16900ca4325e16cc8c76477d043111536054e02d20325d0ca40611460fa17580b8885c508529059863b21690192e86520308a307d177605fc02b8234b9198e0690058f055a846ba3ff80a9010ad047321df80f880f9b08540f9f8334840987ff01e140fb007f007f32423c21280549208706a24204a19a8334c31d90d8a0712047ba2d3c64bc17d060fc383d1c2c8d6b035c01b141afe08f7424604468836240e083ec235d0ea8075c11cd040046ffa1c051ad60d6e06bd01b041b1c04464447210b820e4889702260468846ba3ffc1cfe074411cd070946b701bb82b0c37fd0e028d6b06b7035e81b1c04464447216c10b62848c048308f782a502a6c82fc31d90b2a103802b0a16c10b6286114308237690cb2065206b581c4864bc235d0b649059047323f7c0fe816f20b648f9a03e885bc859382d1c2d84235d0b2c07ca11cd0c7645afa15d115d48c07043d0325d167c23de11ae87d207f508e6846ba14481f2c239a11ae87e207c708e6846ba1f200fd0239a11ae8f8707d708e68223240d044742d990bd005e50b890aef156f087a021888f7881784008200235e8104c223a08008b6646ff820980948088e42e2235fd176c06b8070b061086b58d7a8373235bc1afc0432111d08d747ff03e7c1f760fe60204a23990ccc8cce0ce908d747cb81fb8473431d91ffc100807f781fe10ff407cc07ef01978197e325e18ec8ffe065f019800cc407fe03e803f9c1fee325e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21971 26066 == neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21971 26066 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [2, 14, 22] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [22, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 30, 6] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 9, 57] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 15] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 58] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 0 [58, 63, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 2 (by decide)), ⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 2 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 50 0 1 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 3 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.conC 7 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩, ⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 3 (by decide)), (m.bitC 26 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 4 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 2 (by decide)), (m.bitC 42 1 4 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩, ⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩, ⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 26 0 (by decide))⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 85, 96, 121, 133, 136, 155, 193, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 133 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have hb3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      simp only [Nat.testBit_or, hb3, hb4, hb65, hb77, hb85, hb96, hb121, hb133, hb136, hb155, hb193, hb212, hb215, Bool.false_or]
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b42 b48 b60 b66 b68 b77 b96 b106 b107
