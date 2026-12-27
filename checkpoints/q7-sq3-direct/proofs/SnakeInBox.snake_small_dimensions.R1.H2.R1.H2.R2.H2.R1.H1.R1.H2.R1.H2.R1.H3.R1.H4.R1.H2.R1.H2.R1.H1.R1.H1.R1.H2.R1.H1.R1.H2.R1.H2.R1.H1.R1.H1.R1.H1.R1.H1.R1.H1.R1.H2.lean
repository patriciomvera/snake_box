import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48932092846103)) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 88520954912905))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331))))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128105521160329)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524477583) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)) (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 55531042054213)) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 1646665) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59929625468997) (leaf 51132458639373)))) (.fork (.fork (leaf 59929625468941) (leaf 121510062301325)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 122609573945543) (leaf 114912858267791)))) (.fork (.fork (leaf 122609573945487) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594038632592)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 134704470319301) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804116164807)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 1794139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))))) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 106390194929471083827036192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 128108608430249) (leaf 128108474212521)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 131407143362735)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66528306077785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306077753) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4342029) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227385) (leaf 4276537)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358509) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4440469) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4489649)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4440517)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x287ca7da8a66025a82adda7668540073f01d780f100f9f07d703ed8a52c85862a0383cf914fe07dd635d8eee84e394ecd0fba86082a00a2dda9ded4ecd1ddc85be29d9a15001cfc075e03c403e7c1f5c0fb623f182d18a766854003c403e7c1f5c0fb6271e3519a9d9a15001cfc075e03c403e7c1f5c0fb6025a94a590b0c0b4628d1a10c4a7a60f3e49afb4f1499d2151009f703bb961c285b603eea2dbdb3654ecd0a800e7e03a001d780f10078a07cf81f401f5c0fb607db94a4d0b6d47c2a7668540073f01d780f100f9f07d703eda72354ecd0a800e7e03af01e201f3e0fae07db01820a6234c7aa75c8f2607978287c096b4bba0802891e698ea2098110c0445022302238111e093f0733039b81cfe0e8603a481d340e9c0a1f025a82d18a3468431294d21618a6440734474fb389116de05b629a014d04a68889c729b5231f818fe0605060304109541606b9435d235d91aee8cce0334019a819ae0675033c81a100d2c0da7036801a54a0fe8616272ea58240b9010185d7d0cb6075f085480c1aa2e78fd554d581d1c85780747a3239a35c1c92457f82d1c0e148e1649ae24b210daa0dae071301cb00e22059e69900b2e855bae8080c2c31ec039d339750c280c260289014e08f40430b03122187422980e7763b90529439ec1ce56b1647da6cd90602a67d50e329878739855bb46b81d1ed32566748e8080c2c31ec298c01ce50e7486110834214488f40071d436a8371c0df004fc42a302b3c0a9805614865bdb7a8d703a398d0cd9b2090026eaa3db0cb70332865489bb52fca669210c4143e04b505a351a3869fa1a89199c0cd7035c836780d8ac78e0cd291458ff952fe4200a2479088a044605a3133a4a2aa951009afa1999199c0d860312218740c2205c44ea54cd245a351ee820022dd88feac80223f9019a8090c848544e7a13a10da0041c021511ff0206c1005175c896f025e012f412fc0736073783a980ea80789078b83c9ca5ae07806740a1618168c4dd842db09a6d09004e3d0f350ab76740b4b4114cc0a7f288511a583b8c2adda58e0782428902d18a346cdd84218816da95242add168c51a366ec210c40b6c52a4456b014441e0ea69b43cd22dbc0c2c0f1e683f815e027dc114018e98fa1c22c48d8646c3a33380cd00ce6068f81e4177488b471967a14e008da32990f0b04ec437921bd10daa06d906e701b980f348b761b9a0771a94b14a517d7c0e9f99a507d25f5f07dd83a2ccd2848f2271ca51e849e99a5091e464733349094005400543815100a8a0e7e03af01e201f3e0fae049b819400fba8b460200a2add188c51ae28f8216e416ec0b6f03e923bb9143e5155692ea305c20d0871d597121b5415ac0dbf037c01c281c9c526003d53497d0b240c36027e26ccc4fb418581f4ebdd90fab0ab76921a2b580a22051207b321ea90c2c507f07d3ac74c27dc114008b12fa1c1b0c8d874667019a019cc0d1f03eaaee91168e34ec429c51efa8d7148b90c2c507f18e984fb822804e6668d7045897d0e0d8646c3a33380cd00ce6068f87a917748bdc0029c07bc8247346b80f54baba279f01ef10a70520207b33482120848605063f8a82c0d7286ba46bb235dd199c066803350335c0cea0679034201a580d24068d034a8582409e2151f42e40126575f42bb35d7c215208a647a9174040614061310c2c22981892a35c158b43792379d0daa06d8036a01c5857c2d1f545a3815e0787cde02188c0ba728d70169115ff15fa143f389211be1ef208634556a3d28886050f946ca66941239a39e89c7050f13940a3aa4df9449301d410a72377e433ea19f9199c066a06b381ae41adc06c40882a342a8d703a180ec0076207e381f9a6cc546b8a38c856e074301d800ec40fc703f31359479fc287c9ca051b068e0a399a70141001091cd1ae28d8b37f5117c08bf023003b3c0ed807505edaa2998900ec8021dbd0431a34707559b3507450763cda185d7232390bc80ca7074b01fe0168c0a1f025a933490863468a207a04004247345e90812040a0443024b80e6c0e7e074b82018080c3501433aa19d919dc86784667019a00cd4066d035301ae41b3c06a406bf81aa80d9806c628bd81d111d3cccd254479171c226c138e0ab5214e8c214577881bc17590c8cd16342ee817780c9a074d076b81db41e5e0fb603fd0921da2d686081ffd07a647ff333498418844203bea2dd814ecaf3e080085d668aaa103012de04b9025d025d81cdc0752075383c3c0f100f169cb7514c43ae83af80f9c07d628a7103d03cf49fd10c101f720800848e688aa205c117c08bf073303a980ebc0761076781da80ed8080e04930f1180ea0d11944e383b7980ac8608029d0d59916de05860c21016d808bac738688fa19a81a2c0d7604e7b4484115c8ce64673a33380cd00d8606cfb1e382eb22698b37c19d00d8806d0045721891187e960e156e8755453f8f79607953fbca03050e045331439ca210cdd8688501e014fe886080f350ab7453fa69ba72813cf0156ed0ed44e3829fc0a7c053c271231a010b0c50f945bb01f1184e61f361dfc8eee03bf01df00ea23d9b26692a1e84dbc95b5436a2effc77b53891a0420f4f45bb016e47b3738f20802841228719408439cc2add14fe26ea9c490401448f342d50824082602230223c1d2c074e05a702add175c8e9f671229ba916ec05b91ecd816d80e8acec0474721108a0fe1c91039d23a3d0a240aff1eeca2d1c0e14870c436a836d81c4c071d037a82cf920d009df6716817f85e7d42c90b6c4dd89c490bae4647342690bca05e60328819480edc4f6742472aeb85798cce913fa23f791aec8fe6430107c981fdc866a1db981a0458261dfa091cd07e475f81e280fa007d8281003cf9169c0ab7671221f7516ec05b91ecd83bb90fa48fa74221141fc392207aa43eaa14487bb2870a4835baba8320cf7a85a7141d11e4e507853fa218203fe41e919c4887fc677fccd28200a2add175cd05d425e012f49bb0879a45bb016e49d80877143c6a11087b360f1e682f072440f04879042890af75eecd3a3855bd39409c48ccd2681093bdca0a687fe633e21e9516ed3b72156e8c8e681122dd80b724ec05ef281de540d01554421e821fc392206d4436b236bd1eaebd9b07eb21b541b5c06d8028901fa91bac06f8037701c680dd00dee0397056544a6a326f13762fb310ba210955f00016100f6a89e702daafa1c0c74045e432a21120153e6a429cce3d3e091c89c715e629fd11aec86080d50219a80d024792080085d642b703a180ec40f1707cf83f1c0fca07e6020281020176e4e5926cc23cfd0b6c4f9627ce229980fd08ab745bb018201dde853d053f01f190f7acff04547933ac1f7ecaa34811a71ec0c2a068955f52333a55ac8d9824741001091c8ab742eb22eb90c8c8c8e44ab8247c9f2a856e074301d881e2e0f9f07e381f940fcc040805db939649b308f3f43f0a16d89f388a6602b4015a40ad40ac602b301fa199a48b7602dc818201dde87de429e81220240e8440021f01f190da886d646d7a1b694dd88552036a836b80db00db60b6ca37581c5c0e5f037e81cb81c7e065d064782e7818de16fb432a328c40b980f6744ab3266c08900bcf422f218840cea86110667128f80d304a4657d507e8666922dd80a7406080bfd0eef85b787e88200a24799ee08412041301114111e0e9603a703a7d9c488b7602dc82dbc0b6c26ea43a2b3b0508843d9b074733df120d0871d63420e8f8747215e27b9c41090d7286ba435e233380cd0066d9a990e8f45a3818449ae42eb9191ccf6142f3019489ed00f4e4f86a7f484e383ffd9c48ccd245bb016e43dbe1dfa156ecea9272813cf51d7e07d803eeb389116ec05b905b7816d81ddc87d26760a29fc08843d9b07d3a15e09e929068438eb33b43ead39a040ce8675433c233380cda06b906cf01b1820842e439ccd08df8d194f3b42db4e24855bb3c1d14cc056902b31380999a4cf3203fe4f23855ba2dd816de4efa453f8275c0ea246804adaa1b510daa070a1ecd81de93e183bda156e8edf278b2271c14fe053e029e03bf94dc0397c43e221f350b7509c21e9ecefc667489fd196b8a6e04d502481d0880043e0244011200da885c413b826ec85a713b949c04ccd2677013bf19df287fc664f22dd808843bde9df44e641e9f0b769d8309c7277a23b7d16ec05b99d550ab75ef2881a08d00bebd4e48810f410fe155442dc8f66c4dd886d447abb3b0c3f55380999a4ceae276d93b590ffc8b76233e33b0508841df20ff88b7602dc814e83dca3bde156ecebf117893b041e9e8efe55d70af3199d227f447efa46542a4a8440021f0481d0f62a6ec436a225b88fe694d60b723d9b8e710ab744e38f7948d00bebd4aaa210f410fe05b9029b01b514dd88f8f436a825b808da047d48df0edf45bb016e40a741ee10ea3040145d7212f0097a097e03aa01e281e4e4dd842db02d389d38bd9b0f350ab7478f33a0c9ce2078043cd22dd80b72077143c6a29fc0af004422744a18082084919503c121449714c2add3922079043c1266790a24af7614cc4e7f03c6afaf83cd416180af0079a45bb11ce10a70077143c2a237c08840790533f0ca64168ecb3e5798a7f4460701ae5513691950667035f8702630ba08ad389e7bcafaf61eccbba33d49064655e6333a40d72a89b466701968a7bc1cd13dc67bf6101e05dc9a3d4e5605a3012d66cc53950696e3bbe0fd0ccd242dc811083ef415b81d0e0761076301f400fc804b52712338d99c76b2405710a4415199c06bc4336819b026ec119599d547e305b7c738a674938ac4fe887784218b75583d0338bd09004e3142dc87e987df2110a16ac1de116ec1fa6156e851229f111054a8801ae5232a61160faa9f025dd18f66855bb38091d7e07dd66a08d5991ddc8a7f269e935190fa48602216184109088406b946bb27ab9199c066a05bf034fc0d0206d0171627a910a6c0538070ba1f150f7886d9023e8237cab2537e59a7a4dfd43a2b37da6f5533499bec076407df4da09ab303a7c0ff935da08844dec26f6b35041ffe0edf03ff01ff00fd335960ef1367a1d3ecd410e690401448f3334908220445044783a7d9a824d46430110b0c1d1c9e7e02bc017101d1e9f0245a3ae1e8200a2add175c8415025e012f412fc0e6f03aa01e281e4e4daa26da334f40f1acda303b8a29fc0f3485be26dba1808169c1e7d17d083c790f20878542bc02d1c11be267e194cb2cf84ef21bc96e701bd20f00ccd403b8b33a49b5c4cd361c311054a880465499d0d9b608624da726b88780a69e81e350884077156bb229d83cd41d900fda0fde9b33077e03a881df01def35960f4935da0fd8040042eb335949aec8405020402edc1e7e8a1e26bb81f790fd0853a030412bf5316c25660218935fc1ddec29e02eaa74a9501610232ff50646565b2af600c88865e0327236796f241b4a9a54191a143e356625f323d3d086227f44882a1ae51aec86bc4f57233380cd4066d033a81a040cd8aeca138e0a1f25f3210c49a784d3d26ac904d17b6a8442053311a5877f535198586104266a222d380d7286ba435e2f6d5199c06680336829980cea0d1e069f81ac419ce066c86dd0b4e0f3ec3908fa12dd952104a2c214ec324045a711a41d71cfaf9efbc1001080a040803f4334d50b0c32e9843b07de422103bbd596c8a7611ac8afb00baaadc850438d3e15e6ccba4597686a84355233380cd40d9e06b701b100baa8624433014a7a689334601dfeccd24218933b93fa533499a2a21490ee1044203c6216e43ccd33c81dfeccd2421881e6599fe4d0942211341c3c641dc114ecb042181e256611a7017553a1c3cd74667105a49b241239156e891f1474933cd0f028442028901e31181e2f2c0af131b6918f0770850f02d1861c44cd543040799836a81c28ccf42e3e5124547d35711f6a181c1105427201ae50d748d76435e27ab9199c06680335019b40cea0d7e145801ad00d02066c0d573b0a92b304e69a5f324089f73682848f22add191ccbe645bf817040b840b8605c381d201d9e076903c901f581f8e07e403fc81fe81fec0c9f03fe33279994207a442de132a116ec0ef7453f8287c993acc8f429b014e020d087ca43e0a1c7508fa08df036a8371c48bc2add8d1c4ca2453f91a4c98821fc290063bde143c0608029d4bed9f5f07eca635218080c101042460781e911aec87ec433501a04228805bc264791aec77bc2add14fe07f4457f932190daa32cd457b12fec2c742add175c8dc7037901c280b1c857a057b131dc179ecc6f1ee3a277d11be0ad6091b0401438f238fd1b5c0db6038d01b682bbe2d9a08028bae426f02ffc2988105a156ecbed03d232fc897e88b6f05bb016e41dee87ec453f812d4168c4c4103f82e80863d806160eb1a1eb90fe8861423d010c2c184c0512057f8189122980f6f63b901f2908fa04da05b321c650e3486d506d701bc80e3c41b2156e8bae42bc12fec9818cc1802c721608160c4c25456b130b10daa071d1966a2f3d11bc04cc05ab213c1259238be175c86f2071701ca409e085aa5a6d1a0b85d72cb8860468bcf446f0cb35656806d5086581bc81c5c3dd645f305aa88342cb8920d08b17038ea1c790daa0dae071701c6816ac890e16cd0401462301635163e8b0608342305c0e3a8e3f436a836d80e200e4e036d02cb90b2c99c0186f070a470b21b541b5c32cd4717823785ab51a38168cd4660b6c468e1a8ca16880b781fb2138e4bea2347480885b7812d4168c47da6cc3048e432331cdc0b804bd7439f01d741e1e07ce03ec81e790fb88a1e0304014e944152cb00f3207e807ff03b781d3c07e903ff03ffc1dbe0f4f450f012d497248a661178829b830988efe43e232ef90c04184e65c82f75c7f7c1005156ecb9042c902d184fe88fef49afa21dc0ccc8669433624fb81fbe8cce0335019b4637087b146c301b400d7805b61721818440f74cb9c44b7012d86c10840e02c08116411ee9cce76e405781db82371d0dc886d506d701b500e3a06dc33574b5a25c703f9d0b432d120802848e43232164896b88b460c24817550b6c0fef65b4218082a4495100d5021ae5232a04a6066712cd951368670034481a700d6208a7032d0e70d089ca6e044170564809ca8aff0f81213400e1486d54e11064653fa24d7d0ccc86694667019a81b0c06d0031221960169d22ee1fbe984e699b4b4205a312d1096989522460701ae50d748cce0334035f80d68151008cabb0a93fa24d7d0ccc8ccf4667019a01b0c06b4463147da4d5b952282472247c173c095f05a312cdc1fcec7da430203038171e60d60b244b314a91254400d729195965b27f449afa199927dc0cce641305d6432332c6d0c4c0c4e074b83b5c0f4c8a1e0304014e8190c8d964667033fc22880b46490f040042eb324390adc0bbe03a081d800ec407e503f30101408100bb7079fa28780c10053a257e81f790b4405b9165da1aa10d548cce0335033fc1b3c0d6e08a2186ba49e216d816de0b760777a12d4168c4a8c42c9015e095444aa3448f22add0c2a4aac031232ad5199c0675068f034fc29ee99774cae81288112e054906cfa1b4508b8856143340335c114e05500503034f80d1c04f202ab27a810a4c097f026001ef514fc08df2561812851b9c86e8436a81b601b8e07010b232145933f42add191c84b6047b07b0d3d7e0dc7437221b541b5c219d4717817486c2019520c8c8ce606cf040150c9ca572444b881342a181a8a1b0c86c64a7b2667129e28cce03368225c0aa8f3ba36fc3d5a12ae07e1448f22add168e3dd94385238591c2ebb72436a836b80db205690563037380e2206e6194aa1285113e0b9763eb0fbf45c781f85156e8646464722bfc9440856c02b202b3c0ad20ad604b705655096c3ee706e72373d0dd086e9437521b541b5c06d8036c836d81b7e0dc7037c0397c0dfa0e0e0380837bc1cbc4a2442ea128c41ececa574667036181b2c062442e2100b10cbc0611032e832190ca88c570cb90646464721a601b3c0da60327219740aaa0654651ca18740cbc0611030b03d598f5607c642e2016500cb88c5706338d6e00f7ac9be08b906c4433501b30190c8c576ce1490f066321f190c6c047d1394899952c58245e0c8c8aa7022b0f24d199c0cf60683036781b4c04b14327223bd187f243e0b9010054667019d64a1c191993328cce068301a300d22069806cf036980c9c865d02e40401526c8095702aa82add0c22061607ab213c4933c0f674288126e50ad40ac602b3014f414fc07c643deb243d18de061d24e9a1b541b7e0dc706ef01be00e140e2e24f9817124f34100515ec057a0b812229908da048a4473811f00962841664df241d436b4163993ac048a45ab2239c16bc04b14453926f90dfa8dfe46d7036d80e1c071402c805a082368b92011bc6d36123c8c8e46e701bf00e5804a1432a211b40b9849be0258a239c091486e446d70375c6ee48956462b811206b701172091c88a702560285d09a0ebd60802891e455ba2eb9191cb2e21f73859191b8e86e4436a836b81b9c072c06eb838bc09428654423682a780b98095664cd82278179e8416423e499d822b14ec822c813816dcc15e80c6416b6156e8646433a81a240d380d3f0358836181b2c0616031223d590c3a061102e41250d92c8064e60162367d0da289fe0553811580cd00cd702b0a11710d24068e02a302a5d089004f105170281d09a004d103e3214f408fa10cb46e3a1b910daa0dae037b01c000e0c06f904f3814547b9013f2156e8646432e81984187e065e02b0a3d9d190c85c40ea401518152e8510062b8146808b8b4e04453813409290164646e3a1b910daa0dae037e0e711bb942add0ad40ac61bb9241d450bc12390932868056ec019a019ce05945da7492507dfa16840c28492f233d10a780c8885d55c1c8614c0c48c0778059064644b30259c228894db4802ab760199c402c46cb231982c9012d4091c8b4e05a3062d869fa2e06614f0247c5db42f2c0c36261c1199c0549044b836180ac2845c5769a281831242a9a39dc10010bacc8b8425c812e812ee073503a903a9c1e2c0404077fa28780c10053a1a7021a250d148d16468ba33380cd0066a066b833fc0d300d9e033d034b819dc0d6e036201b34228848e8032221915168cde22091c8ab74323216d80b720b6f05bb01e310ee0c8bf42d081858656e8624478fa255c123e32d8030a02bfc08d415fb4327217100b28051e567a0197808b88c570783214a8114e0786429e811f4918095955399a2379299d212a3b4c1919168c0624432c019190c9c8661332f040042473226d110e0444039c30299143c060802c302d18913885b605b782dd8914c8592025ac73883a33228c096a11720cea86784667019b40d720d9e036331e3825ab566820021239900c88be045f811840ec2076a03b6020380920092603aab0159143c0608029d01618901285b605b782dd80ea084b5239ca16480b4248700312230980c28114c02ca121d863c68d9e643a0d9f835ca1ae9199c0668033a8339d769c36191b0e86c44362a33380cd0066a066b834380d720d9e06d3034b80d3a0d16036601a881d9c8aff030b02add0c8c8eae6420017500b880b8f032732115197e05540553032190eb08eb7462b91da50a7a10cb457b023780dc8a4ab0b5b05d642b0a9c10152ec81a177f0ab742b202b3c0ad20ad604b7056557dce0dce46e7a1ba10dd286ea436a836b80db006d906db036fc0df00e0e0380838f81bde0e5e02ea017590c8c8c8e45c7819390cba0654640802efd90300561454ba18b8130e147a0bac8646465f81550154c0c86426c817b5a7042eb90be8270445e7a2a980c3047ab1d6f04b505a33566825a0484825a91fd116ec0a768d2d067d467f233380cda06b906cf47f68333219b1199c066d06cb01af1ef1c1b39ef1c19a5440d1faa3f641b546eb41a251a2e8cce066b81ae41b3d009a168c0a1f6acd05b602dc82dbc8fc48756450f11ce50b431f7285aa473a42c9016848fb847d80f430a1e030409fd163d84d7e156e8a1f1ac58e80863d83d9b430b04d7c0c220c26030a01e941e9c0772479b23d1915fe47a023cea1590159e0569056b025b82b2abee706e72373d0dd086e9436a836b80db006d906df81be01c1c070106f791eac0f3a853623b930c6d8616b3d20802847d1299a237811be041644530145409f88a5e44df09e782ae015748614e85e0800c784079ba45300c488d866185a333814cc0536034601a44299c964643cea13c409a0042606e3a11f40a0a840d436a8229c105cb6e6123c8ab744ff11dc80f3a853d023e82ab88ed2963e1f73859192b3808de06e3b1d790daa049a6973048e42eb219190a6c431b6185831bc0c48861e865d0401455ba14f408fa3ee70b23210591b8e845904df01b556dcc1001123c8ab7441701035084a042623a281e750a7a047d1db9059194a66058e46e3a1b91094286d506d7022780e0c06dc1a6e8ca50863c17590a6c36816185831bc0c488a57430f01a6521322efe18de331a143e0b461ac5b66c8200a2479138e4687420a022f8118c08c70232011940e640ea7075f01d880ed00ed603b681db80820049c076fb1c807d7c1d92156ec6c30757b1bb50b6c0b7603a8a29fc122e8dc7437221b990daa0dae036c81bc00e0c0719038e01c740e580e2f039501bd01c2e1068030b02add175c8c8e43b328c313e040578237902e588d049b9842d6218d50ca88582056382f9822068c770a610bae4f81015e08d04b3f30b59468e23682299814ec0536029c01d450eb88eb6455bb1a4c16fc07664aa4215e01b8e86e4436a836b80e0c071d0717841a00b58b6100dcc218d0158e25c40a6146c6234b01d458d260b7e0aa421b911b5c0e2f02e2230c855ba29fc8d2c1d46156e84f4028911ae914cc0a7f03a8a12d016ed1a5a175cc6a22353216d816ec154846e3a1b990daa06d9038c81c740de8106802782277d09940bcf45ff816082da51a388d26076642bc469b855ba29d80a700751475b22df80a986cf28d2a8602234b01d4516fc6e62143f09d2168c0a1f704705a121618287d962ccb15851ef352157e429822890ab74264015300a44955809e10a1f8ce91068438ea1b540e14f766191c8ba76e4d467e20140fdf82dc82dd83bcc1e507d7c1fb61b2c86cc4667019a81adc2c9e0bab0401455ba1759175c8646462302e9c843e85862307217740bbc0625031303138189e064c032683a5c1dae0fce03fe83ff9168c46154240029fc8c7085b61db90dda48150447c5f738f0a815ae0ace15f0a58f82c8c8dc7437221b950daa0dae036c01c640e580e4f039801c588c7205a4457f8163915ec057a020b3128c5e7c15e22b64d3c0490e860205a702df876e43c2a231681fc90af0456c88df0ab742e4118881f0c85380643a365d0cd0164f45471029c7afc2add11be048d46e3a1b990daa06d9036a01c740de82bab4289018587afc1df509680b76053b0321d1b2ca12a57b104006144240f48bc045fc22ff1181508140b468bf50400455bb03d08b92881703b6117a1ef2c1cd40ea517260e8407618b93048e455bb17b5125c45f3453f82dfa2ef4399d09680b761e40230180c0aae7e156ec0f422e4a1db07b6a8a66053f814f80ea0875a425a02dd87ba4ddfa0e94076a8b93048e455ba12d48b98892e03a60d40588f88675433c21444199c066d073b21ae41b3c06c608212e43a07a117190ed8f6d681e804b58b8d104263c70400455ba1759168c446262b1210300974097604bb83c580f280f2e02ee115b90b240f1f62ce229fc8b6085b61bb4c59d855ba2e3c8b3c86020834301dc8132871d4783214d80a7006d50288818580f0c87844379057d43c0c16f80c2d118e091c8ab743b822dd814ec232005c7902655d3a0602221501755593c85bc057f833380cea061603c0a14488af60f0662bf214f00f0cc5800a5a2257d9b74b5f5173cafa26f008af602bd3d238323315d90cc02cf84a86ad7d83232193929688d9f4553811580cd00692140f078e45a38f1f82c722479156e8bae598c258f82c8c8582058302b1e24ad13348aba42d405a710e361c842add0b6c0b6f05bb10b548a9a454f22a88f79514fe0ef645a3877a87f722d1c7f342eb98722323a156e8bae46472164889bc3a0218f6018587b36861406131138489c8c4f81ef2a30780c2007f547af22bfc7dce05122288314900c488d866185a33380aba0536029c01a301f2c87c242788bc508a3c04c803dc213b109a041d22298061e03dc314781f2c853686370401455babc5009b4047d0557013b10a1284c9037f210590db0045906df04308200210050bac8bbf4c1aa1ae5199c0594033a8361808b8acf40453810900f70840d44170105908f809b60285210c10dfc86d81b7d048e42eb22eb90c8c8c8e4314018a40c540c5603d8311c81f0e85382185818912298383003dcb11ec86621f320ef8077e1d243d81824721759866e191a180c0605082121ae51aec8cce033501af40d02048e430a0311c306a85c81443812650aaa52c208028ab742eb22eb9188c056e03f281f980bb20bb703f0a2d1c1f7ec4a042db02dd81dde8aff1bb4829fc64bebc2a1db9102a02c7c16465f7382b5c159c058e46e3a1b9115ec057a036a836b8082c8bcf438c81cb01c9e0730023e017100c38c9b6156ec2b9030a101dc1ece8511224b03bbd14fe0b7e88f905c585830dc7437221b950dccb2b445e7a1b541b5c06d8036c82378099806e206e701bb40de00706071781c580de810134881a227c08fa10f60943376978572f14026d011f42aac8531458b8383d0b688db61c6d08df0264099f9a62c2add14fe0ab745bf015e076e40b1f483428e2572ec071d44b7116fa05407818200212390bac8b4e21f221030097204ba04bb025dc1e2c07940797017701e3ec3fe2202218088810440a03b8310dc88942bca5c0d0ab742de0b8d18886061503c0a1449d5d42add0a7c053c03c221e190a90062d148ea14710aa406964af02d3882c902e3c0b782e34438521b540e1a0e2602c808c805d3a442a057fc410835aa1ad91adc8d6f435c233380cd0066a066b819b419fe0691034c01b241b3c0da609b2019e81a5c069d06bf819f80d7c06cc0677835196b1c17550b9c136442cf23338114ef24e156e8a7f880b0a66053b01dc116fd0fe287ee8614204ca299814ec40890ee10ab742db02dd80ee0b769053f8edc971a42add0f1cc3ed21f7216d816ec07705bb4829fdeebc959a0b8c2add14cc0a76029c01dc10f08bdd7446f90b1d1c4c12390bac864661b610f150bb20bb72169a2dd814ec42b91a7e862d85c0cc29e02eaa61b1129c04a40c29833380ac2864e433e836581b3e84844322219a00a5006ca0c730ab761c68c900872085b6216a90e5c0ef4877c077b21df80af03dd95edaa1c291c2c8a6602b4015980daa0dae036a037380df20711030890ea4316d0e620802891e42f40309c1dccc39f027f2166909920b9787370401448f2114008a204164250a11f9943cd6bdad742add175c8c8e453f90bcc7b6a860e6ecd06465c122be85a96418082084bae9035ca1ae91aec86bc4667019a00cd4066d033a834781a7e06b1035a8339c0d0206d0033610dbc0baaae2c453310b5486e0877e47f32f75c7f747b75edac19042a3ebb4d232b42c1216990b510b6c42d521a1a1808180c06050821219040d728d764667019a81a7e06bd034090d5c171e4350306b0ab7453f90bcc7a2687f5457f8edc858f41239156e877c03bf0f6d50a7c14bb43ba22a980ac28a8f024ca2e79ab4c12390bac864658f60e8087b368c26030a10c240ef8077e1edaa29982976c30b0312245307060431b430f02a980cc00bbf435ca1ae90b9005940667019a009328675069f8341c1a1e06991ab4011710ac289af025614a98200212390c8c864e5b40a36791b3e84250667019a0081a8675067b820bc11dc84ac08b90d86466732ba8200a2add175c8c8e453f90bcc7b6a8c1e060f81fd515fe3ee71db90163515ec42df420b21164085c07b85bb80fa1c9b8c1005175c8c8e4314818a81fdcbb72057f8fb9c0b1a8af61372a10590daa047c06e3816d12c8c871a4ac715958200a2eb9191c8c1f03faa2bfc7dce0b3e420b211f1bb84dd543bc50b19962c2add0adc07e503f301f851dde8a7f05bf0edc85c68a3895cbb025b9a6c430180c0a42b90821243f1e6a42dd814ec0b8f2159a30180c0a42b92147ae1d8200215b80fca07e602028102214cc12390bacb4de5a7e81764176e429e02eaa61b130a60cce0a5a219f41b1c0d960258012b80c8a85614242228d8318c35bd5ba00cd7204b01b1431241809a5b433fd0d0286824667019a80cda0d9606bb01b49ef1c1ad51adc8cce033501ae41b3c06cc7bc70ab743cc81fa00fb80ede07fb83a780fd207fe07ff8f79514cc0a7f029f014f01dfc87c443e6a12d084e60b465aed05b8213802d199204175984a285480f52854dd0bec0bee05c781239168c232018fa04d5c0c2a425b4667033fc0d30049942a9011d1d7ac10010c8c8670033a81a5808bc844e432b01068106c28fe845a85a1119010930184c54de0bac864642fb02fb8844e8cce033a81ac4847c064e4368219a80cd213573a930aa6211b8b5f43a929ea849aba58386d3c10010d0086814334019a80d3206691d7aa4d5c08ea7d16168c232018fa04d5c5afc9ff702472191919fe0d9e06d304d900932baf60c9d420c05a741f383232faf9597684b5035421aa9199c066a06cf035b80d88186b42eaa14e00cb03763164f405182eb219190bba05de031281898189c0c4f0326019341d2e0ed707e701ff40bb00bb60324019281ffc87ee42d10303c0b7224525cbb8642a053103c881f240f420991059c83d607998269064660eb22afc22888cff4340a1a09199c066a0336836181b2c0d760369019150c88c1d842d104b3031241e300fbcf78e8354078c03f683f781f7c07de1a6f02d180c8ca5661a600e0855f421e585a8ca4500257e13ee18e98792c0ef284f40667029980aba053602eab00747dce0691035c81b241b3c40b0089b21ed51b0e86c44334019a81b1e06cc1a8f2323cf34c19190b44256620c98faf980801865565da1aa10d5286aa46ab233380cd0066a066b836781b1e0d6e0366861ad0baa85386a3f0400455ba1759081804b9025d025d812ee0f1602020203c0bb405dc20bb229980a7c053c1a7e81e110f0cc02b20b490264805295905a650154429e240960c494173453b105c03b8462d8813240658053055e20b4902248052c06f027ca225d703418500c2b00a60c0428890faf02add6eca86b946bb233380cd40675069f81ac40d6a06810368045108268bebe03f683f781f7c0b4602eaaf35075d205ce17162792c0ef28a66029b014e07dce40a807c7a3df91eaeaf14023e8237c25368917456b02b1c1b8e86d5030a875205c02845c42512dc587efa168a019416d8168c40f543010a224156ec12303cc83f7d0fd207fe07ff8fa690b740a7f1dfd048e455ba17590b720b76063f030180c0a064103c601fb41fbc0fbe03bca2efd14fe3ee7035ca1ae91aecc0b02054033380cd0066a03daa3d5d1a7e0da7034081b402288410142a53db983232193922980554066321585173c0549204f079107e303f5d7d7c3fde81e68f9e72eb04b581e10400440b4056a07301e640fd00fdf5cbe21fa40ffc0fff1c1d0c901f3c42add0b720b7603c601fb41fbc0fbe03ef01de514fe3ee72052102a01eae914009f70c74c3922861603f523f59816007b548b12fa1c1b0c8d874667019a019cc06b9068f8ee910a6c053807c7a3df95e28047d046f84a6d122e8ad606e3a1b910daa0dae1f9a21b70105c057c04cb04f910890211a76d016464acaa37390dd086d5036c01bc9ee0c2add0a24f7f60800840980b3409e03cc81fa00fd207fe07ffbe9a82dc81e300fda0fde07df4052a04a902583cf618928060191a091c864656ec0b7400baa85c80c298ba740932864e431222a9e03c42add0c8c855d029b014e00c2c078643c221e050a2404c82039ab74020e685d5461f8193929bcdd6a5bb02dd002eaa1721e4c43c1909b404ec42deaf14868f2347d0d208cce0334019a80d4c06a9035282bf8c2c462d85c0c889702472247c5e582eda0f502bb4d1a3cadd00667186c820501d117d7c3a7a080088170763afaf876f41f7a013c19190fbc9865565da1aa10d5286aa46ab233380cd0066a066b836781b1e0d6e03668d47c2eac19190c281e7d43ef2b2ed0d5086aa4667019a81b3c0d6e0362019395cf617560fd03df71fbf402c43300197821f2175629c2191a154c0c6f219d31c40f0305ba1dfd280b804b06cd7bc73fa707aba2d18228031d309f7100750862724608008401424722add3922861603f523f597dce3fd842b202b582b2a896e06e72373d0daa0dae06db8371c0e4806de1ff8810597dd8326f042381ed5122e840d5f438458911be044a06c32361d1efcbf250667019a00a70049946730347dda5c1001105c08de02be01035122e8424023e83e3d0a6c3fda03daaff850890045c5cda067585d723118108cb29402748183117ee7a520aa2161465ad04004247224792c8c8dc7437221b541b5c0dce03768fcd10db80dd7071781ca8105c08de02be0103508483fb21fdd0128512ae05d1024caf800112e07b55f43845c86472227c172e10fb194a025590b5a8cb60c6b091e423e823d81f1e84a142510227c172e1027487d8d3287bf42add0a240b461f700fb9c7e408fd64200a2add175c8c461faea2b3c2b2a896e06e72373d0dd286d506d701b641b6e0dc7037901be00e2a0e2e039201b780de20e2706f78387c7eea041659378fbb00b0a07b544f38fa1c7ef284e902fe827d917bc1832086088a7022e2112124ec1005175c8c4605d381038099208de1f77813b1122e859002d2817f408fa060c44e32184417be05f004fb216b1141e05b005af059d820022479175c8c460b232371d0dc886e6436a836b80db20dce037681b701bae06f403930fc8c0fd4b1ec1d010fcd1105c04c9046f0103509d8842402fe8183117be05f0194a2cab0089004a1422e223d80ba23e871f0007b5820021005082c884702c2811f0081a882f1f9221288204ebf2503daa26d808b2b6e67d0eb7467e422eba0802bf13175d3f0d650f040145d723f597b3607ea5f86059191b8e86e4436a836b80db80dd71f77894d4082cb26f1943a16140bc0caa208028ab745678565512dc0dce46e7a1ba50daa0dae036c836dc0df006de06f78fbbc082cb26f1f76016140f6a89e71f438819d08bc88a70224010c109d213ea0992045002be10e08200a105964de058504db326e836a236bd0daa06d806e381ba02b2a591a086209d60aaa221fc0da886d646d7a1b541b5c06d806eb01be00ddc06e806f7056541facbecc529a8f66c3f5424790942b26f055ba17447c0007b544f38fa1c40ce845e4453811206992ca3e0b44e572123cbe9a421883f7d0b443df81efba2db840d00ede077f2555110fe06d4436b236bd0daa0dae036c012d439223dfe06eb01bb80dd007b147f7a3f9d2b2a3e93129a81ee90942b26f02e8be00825a82d181fbebdf81efba16d816dcf9e27d0e3e884333219a50cd88cce0335019b41b0c06d0035e2e4391bb3e80833aa19e1199c066d035c836780d8cb90e0800848e5c92aaea508aa04560206a11251b343b781dfcbe735b44a2c38f9c42add0f6285121efea18081fdebdfe07f3af8b10ac8159544b7037391b9e86e8436a836b80db006f2036f01bf41b5e3e4246c32361d0d8c8cce0334019b40ccc0cff0338819e05752b92544538f93508acf83a0802848e43dd2f90d123e044e44170105964de05856f193e0f091d06244308818747c683e3b03dd2b3d12c1c10057c6c04ec450ba1325ec1413a4136c672e1b3c86d04667019a80cea06b1033487521c92c1239123c964646e3a1b910daa0dae06e701bb41bae25350250a255c11ec05d11f0001ee97c1c8cce033a8361859e82583436821b490cd4066d033481a08575012660800848e4333033fc0d720d9e024cab90d0d8c866d033c0aea5724a845524450ab742ac99f398f6368a8a85056546cde963e1c1d8dc782dd0e455180e06060aef21ae50d748d76435e233380cd0066a0336819d40d6206b5035a01a040cd8e4ca0b0c0b467b6b05d643232af39208406455eed0193918dc05ea177f06560c8d057802de199e85bf3b738200a440d082ca7720de3067d467f233380cda06b906cf01b382084280d5bc2064485638a5e855ba37780de409df44ef214484cfc38f8ae0c1c290e1886d506db01b500e3a06f55757056145539523829c014d87bb41001091cba48025a8f2410b243cec42db0f44c7b0284310adaa21f80da88daf436d21b540db00db6039001cb81c7e3d9d445fbc489ecc03bf97b3210423ac716120d730bae43232323916ec05b81920218440c2c0c26030a01ec52a6e85f405e7a42540af40be74319019510cba064e4ffb8d9e822c8416855ba18440c2c0c26030a0f4ed188e3d6707732144875740efe48212301818fc06ba4c1aa19a01b4e0ef6457f816390af40af61e918f3c8773c2add0bac8b760a9ba17d017dc0ede03d8a8c800a24218b024722eb92b1604f044efa1ee9099004ca084aa76510f888bcf426e0333814de071d471f21f350cea0d3f036a81b600aa20561437c037b80a8c09e7027e2112008b8845e422b23739e9caf1ed92042add0bac8ee6477b22bfc0a243aba02c7215e815ec3d230773a45300c488d86466701ae43b288bbf4268017d02a64277e0802958b4a8ba1bc9136e0621036a855790da8070d0713010590b20045902d0216c56dcc11087a068616061301850188e3cef5d7fa4109180c06b94c1aa33380aa806bd02ea14b082eb2191979e086160613018502298062446c3233380d720d9e06d307651177e864e42fd015500ba8331a0c2c14be78150ce6033c2ed39e5faf328799e3cdc435aa33380d7210421dbf02add1dfc84421e150cc610a2406160f633cd41c8e83bf90884061675ff048e55e68a2c024cc41090c0a0c0606bb24019a6fc1714171e2d994340a8dc4ffc41001100e080e1e2a83b79208486b94667019b80cea043c2c212e661d01017140baa85c805c78f2487968bb7e5a6f22df83a841001091c8ab75e4c222fc100e080e1e2401d4178540ede5a8ca79d90a6c0538036221b191d6e875a4335019b457708cdf033c0144808780eae4226845e82472126526c8895f066701650a444f2001dbcc7460800848e5e20222fc08c40807040701240124c07655e240f14478fa3c7c1e3fa3b7914ecd4660ea0bb7278a93c775e3d22dd876f41d4176e41f021d9d06465e2b212001dbc90424302830180d7286ba4667019a00cdc0670033a834fc1a8e06ad035881ad40d68043c05770175508bc844e5c87219190b8c0b4f4c1aa19000cc404f80ac307505e298ede8e490ece853b01815e24c17590b6c0b7e03a823b7914ec351942f483018f4f410c42ad08ede453b02dd8090cb5194ab1867d9dbe0c901e0ac1005160c0582084a8534d09e086190379237990daa0dae036a01c340db807110390810590b22151a17cf33184200a2add175c8ad60acaa37391b9e86e854330c9410daa0dae036c01bc80de20daf071f0570413be885f030009c69dfe8e08d0b6c3c0742210edc8156ebc0a428901eb13e041eb675f607ad4a853b0b855ba1de91dec8ee642890eff92b6a86d4436ab4c89d5d3ada8e48ac74c228013ee02188edfd169c05bc020021005091c891e5de601de975b4870a470b21c310daa0dae06db01b500dba0dce038e81b700dea15c10773a45891b0c8d874363233380cd0066d067301ae41a3e06781dd2214e00a6c077443baae6f50890089702253988820021239156ebb9d48b1236191b0e86c64667019a00cda0ce6035c8347c0cf03ba4429c014d87684bb8d05670b9082c8c8dc7436a81b500dba2be15dd32e6f508900897022501265081a8957042381711d8cc1f25168e1f227696cb5a0e14870c436a836d80da8071d77013b924acaa37390dd086d5036c01bc80e140daf071f05705d25c2add5c843a4b42888dde598bc2add15ac159544b7037390dd086d5036c01bc80e140daf071f0aead7b241bd4ae0cedf550183bfa76ea3bfa75e88480022102d38761abb61140603f9d1fde9c924385266fd72141235091888df046f011b40f88b2c7053387cd86e3a1b990daa06d9036a01c740de85706208486b9435d235d90d788cce0334019a80cda0675068f034fc0d620ce70368019b0501611955d9e0ed08769606150b95040042472247c0a9208971769a158508b889ff73050538029b0ebec0f9287c0578a2858820021239156e8646464722b5815ae0ace1c562247c09440549044b8bb4d08b884240206a20b86eea941204ff815850c22061502e2014e00c9caf64432e87afc0ca8af0006338123525a6ddca0802891e4b232371d0dc886d506d701b501b9c0dd7020b253b4250cec21308c410a2b2acc620c8c9f27173f280c055ba3fbd0f628fe7428905428392495955c850ab747f7a1ec50a240aff64bf04005746046a851f2bb3851fc1554f544299c52bc2d3875ca95b5436a21b540e143ae85d74816f01fce9f0c1fdf0b7675c9077a477b216f0f86416f1d6cc29d8208486050603035d93d5caa7503350b8050d02b60e74921dea7562855e02ae0ead475808a8e02eb22eb91fde8fe743e227c310af0070a470b21b541b5c071d0390818440bd2153742fa02f3d0c688826156e87b147f7a3f9d0a241f0c438521c310daa0db6036a32198821235d90cd43813332f3a7b482121ae51aec8cce0335034fc0d6a068103680e9f80ef48ef64e4921c291c2c870c436a836b81b6c06d4038e81cb00e6006f50ae083b9d7520ba93190bba91855ba14480c2a3b9a156e86464647219390cba0554032a215850c220b96029c014d80ee88775542c2153818ce0ad70cb92e1d453b02dd96c1c3bf91fcea320112f212390e14870c436a836d80da8071d037a857040f74ba6202782277d642e23dd03e2229bc5aecba5e56f40b7d024cc2add0a242dae56fe0123974a40499467fa1a05199c066a033a819a426ae206756ee845e832321158154e149016f501939173cb7ba1edc9c920f6d1c921ded0602060b8305820d0a87a038ea1c791c7c8e3f436a836b80db00db6037901be00e04070a07270397c0dfa0e2706f7038780e5c06da1cbc8e5f1096a3a2843a8229d816ecd466648005bc1cc0a2dbc73f2855c02ae8e601091cb1ec0eb1a185874043a1746670367865b053620c8c8675033c81a100d2c0d8606c7036580c488614061301984706016090327232190c62aecd051ba8ba5149cda0619fe86814341233380cd4066d06c3035d80da4c78e156e86465ce1215180abc39be0773214487300859218f6016401dec8aff195da33380cea0d8606cb018910c220659061301874229838300773a321918ae1d6342002e74c08b884480417813f9081a8847212b04004200a2add191c88a7021201681081a85d0041701951082c85c404db019710aca285e3328123a156eb9b2428903b990c2ce602080293e4422e220b8114e04164583023fc09b810c2199c06b927c93997136f2e6b80c2c3b9a156e8c461ccaa33380d720d9e18f1a1b1519ae06a202b0a14e00a6c077443baa13200a9804ec426d08a1d13ce0c67061b09f682bc0667877b42add1a7e0561429c014d80c22077443baa13200a9804ec44fb213684f3c1265081a8957042381285253c105a6eea43fe658a0ef643bd22d1c0af061021dfc8ede025a324082400a02dbb4cd3b48a2411b51c4c12390c8c854002a081508150c0e7f078781e240f9c0faf03ec81f68168c394d1cafae57950f407dc544001dd90b7cdda672b607d143ee216e5ca74e555096a07dc544001dd90884e5260fb8a88003bb211080b7c325f457f87d48607b915855ba29fc0eeca8800fb90ab7456b014440a2407b243d4ae4e80ac2853807bba1f5111be34d845a3818587d3434fd0d448cce066b81ae40d8a35024f5290ab825a8175572548b8e02e3060d5173c3917091d391c15cf8123972488490574f237608bd064642e52323c091c8b9f44930257ca50416f477f412390b900b8f0c1aa2e78573e0ede0933048e5c20a2998157c0abf1c85a24bdc86c83b42e54dec46cd417560800848e5c50222f8117e0460024a812581ccc0ea603af01d841d9e076a040382038092038f203a82e3d810ece2ae0d88866a033f021d8483ce3c10a743b7a0eaab8e042188e2ad1b0e86c44363219a00cd4066d035901aa80cf00b16422f22c9dc56c175971969be542e2836191b0e86c44667019a00cd40b8f03530363c0d5406cc076f2e0e40a7006424318a2ebdbfb41d95716c8ab7461383b791d5c8536029c014481d6e875a42de8237c08fa2f1402a601320122e84ec426d013717f5419197160062445a7019606fb2df7e1b0e8668035902d38316c172a0bac86464312262d871468baf124c05389c17417594928b81f3b2b385e081e812397120b897424a08dd90ccca347199f36881c11a6f955ccc0d8642eaa3339c25ce1f47116382357330e1382eac12390bac86464249012500c920c971c3a8189170d6b8635176a33380d50583e091c86464e48a124809280649064b8e1bd1b0c86c546670335c1ace0d6f213f05d643122185870c605d5435aa35b9199c066a035c81aa83b2a2efe2c188cce035401ac449b8172a0bac8baf1c2509260207a05d54613812390bac86465c2721250192e0bd6058b258343544b9a470968cce4a0f2c9e704705d645eb08dd90ccc8ccf4667019a00d500d4e5979048e43232deb80b8007dc050fb8258821b2e78f7f0ab78323236190d8a8cce066b836781ade064e465f05d582eb2de80323417590c8c98b60327260d51b3c8bd6066701aa058b42d39c0a49599c10c95986480deda648031c8639305d6432321aa10d548cce033501ae41b3c06c405dfa9c44327462d9c0941968323412390c8cb7e146c32361d0d8a86c64667019a019ae066d0673033fc0d1806b906cf01ac81ade067803272dfd06ff004b502eaa172909227682091c84900b950afe02ba0b0f82eb230980c2c0bbf5bf7212d5a80c13c46fd411440ed005d5824721919124c04b502eaa19883a900b260845aed38312212d5bec4d6b9226c8d9e46670351c0d50de3630881ae637ca37d0435ca35d9199c066a069f81b40cbbc17590c8cb7c00327244d80cc20660030f0c3a1332e85d545eb019a849d88d4f03552cbc8247236791b3e8cce033401ac40d6a06b402eaad8102e54c3846392877803b881d458e2435bd19ae0cef6a030b4e050f817590c8cb7980322a40f4096a35194324855891a7e86a05bcf06a2832f02fbcc1ac33380cd00cd7035c8363c0d8ad4120d98866a0350812d42ac4103d6a330cce0336819f40d6a06825759378b0bad09b608610bbf4577817e0587c19190baa8cae065f064e82eb219190c5a062e57b9158b4ab3058e820021239117e04600242075082df011086ed22f142aad0400420c820bc27cc32390e5ab6c21c4c8e27436a836b81b8e0dcf0aca848c9956a41a1213656560bc2be362bbc10421fbf06464327232f80cc00624455f019111b2c8cce65d10692035a01b083c640a070c41040145d7215b80ae0057102b902b98179c074203b083c581f9e0bc605a30287c0fd285bd025a82add6e66860203040303c0f408fbe453f816390e148e17436a81b641b9c06e60acab66f9b81a16486e46371d4acaa37390daa070a03f1266741f7c85b91b44b0e085b3216d10cc82e9a156e8a66053f8c08165a005b96cd9371942dc83ef96e201f8a6a32b0e0429b04afc1f1c85d5423e8173865921232123c999d45a3838591c2eb2c246d701b640e2206e60246a521c09522cba156e87e058f6017146cdc368343f123ef9138e0a7f1b5f8dbb50daa0dce1b37a1b911b5c0e2f1b77a11b4cf04247933f8da1e091c8dc707170d9bd0918848d48658373d11ce08df07c7236b80f7c8536038d0395c171e3681432e82a9818de063d02d9217380b8805c802d52315c190c8d964366233380cd40cff0683034380d300da6035081b1009328a5753820d34d59e80454135f0ab742b20565512dc0dce46e7a1ba10daa0dae036c038b81c6e0e0e038d0395c0e02369342e801710171e05c805ab216a9121c08df062b816d10f7c8515031b018f50a700c86452f236590d9884d0026d033380cd407b443620b80022c4533a191c8ba705b3216c908fa090e031ea2d59193c173646ec758e392293ee46ed091e46e701c64658612860f40935f4fe905d64323219392cda0d9e46cfa33380cd00d86034c81891184c0bbf42fc82fbc14ae8552296905c40cb9103b123d05b969bd07984d5d364d429d366182472249c6a028675433c233380cda0d670363231882472d9710922350149b3365782472d93d092036574c5b14f682eb219190c4898b60a7ba9db8199c360b6b5d27f45909935f848f22add175c8c8e462301e900f4a075607a703cf80f400780039c81ce00eaa077243d0a1e890af0360c4533014d80a70079d43ce211f411be25330aca824591b8e86e44372a1b541b5c06d8038301c640e3a072c06eb838bc1bfe07081b08019510ab00c771b07a14c90ba40cc70250a15344a6a0b9702b6a16b5144c863404df8bcf8633a31c863b816d515fe3d1a316cd80e1b3c05ea1ade864e855ba672d096c04cd4dd9091f4157048e42eb219196b5e0f365ad722ebc0bd40bd71af7018911b0c86c44cce253d9199c066a048f81b3029028cbf190d0400424722add0c8cb5b81ade819391b3c8d9f4368233380cd0066a034b034fc0d620d960a7ba1b280cd21d48025102538094814f3422f211710ac28a3f0293015440862042402a801e711e6e840d453f0237c0a98082e1937894cc122e959506e3a9de90daa0c67344b0646433081978332e90f7190d0646433aa33b9199c066a06cf01b300c9c865e190d13d66b530c2e4c64a68651afe861e6589040042472c74c27dc1c9153b72247c129c04a602b0a11710848040d420c8d6451b0c8d874667019a00d181481468f8155009e47a820c48916212b92bb4d1b3e866819cf048e4323218202a4486050603019040e700f4703aa81ae50d748d764667019a00cd40675035881af419ce06810368062d80c9c85d41ab68665d0b94855402aab0f98247217200932b2d8062394b0823b01150258c2d386a6e86020304054890c0a0c06060781e900eac0f3e03d001e000e72073807a381d540d728d764f5721e85199c066a069f81ad40d0206d01a6f8b8b10f448a66053b014d80a700f4643b9279fc0f3a879c423e87c3111be0e17529981b642b2a06e6122d0646481e8d46514ec053a029c01ce00eaa07725a6f0c385270205d54f2c233380d720d9e089b2361d0d88866803350363c0d980658032321939197c06424613863182eb219196a1205d54c298d429199c0d8606cb018910c888645432b02fbc0bd492526a0a191a0c8c86b5517f033381b3c529e0c4885ea20bb28500c49040042472221c088811721a7e8d464667019b40d7061b2091c84994802a1a09199c066d035a81b48e7bc2afc22888c87483c0cff8200a1235278e8dc74373215e40daa06d9036a0385c082c8581163d053a462528870bab05a1658b0bae42fe817f02994100521302eba16fc2e420246ab8d120d6371e091c856145478152009329364096305a21a638c84d5dcc1548ac84158827d41c28f86416886984b91a11be048d4ab5852482d104fb95dcc1f441faec902220a853915ed21af121b24dda08b405d1433b0b760fd1334a4240012d00b7833d1050f82d3866be33d5079fa12390c8cb4370802a1265199c06804341219d40cf2067d034e034fc0d6206b5035e836580cd0066d02eaa182919ce0cf7034c81ad00da405c41a2c8d20811ac0484423c2d21c0ac2865a054ba18582e5419190cc405280327232b96ecc191933700ab74323215850a900a8e149b217290c9c8f56465f014480fc2add9457f8315c146c05190308816500908852a422e2bb4d11ce04d00453827f813be86f246f321b541b5c06f616dca1be41c5e09e7057b045a42d6c2add0ad40566029f014f00f7a87c64200a1919191ca07f02b0a15200b94864e432e832f80fc2add9457f8315c146c05190308816500908852a56db0117111ce04d002c72229c15ecb712091c84a21a05017550b88094e02e4817201f7e857803f421919684c8cce069f815850cc485b2080286464a40accb50fc28662065f03859168e056146d701a810d428dc60388838bc0cd0066a06c781b305bb28c570318a18440b5a8a2e02cd21080473412390d6a86b646b721ae1199c06680335019b419ec068c06cf01a141a3e0d8f033f01af80d980d4603052cf6c67e404a4090906342a370646423c2149867ac07bd44c70cf980ac28a960327218c418de321e156e8551029403d9d09e42dd9428887a8018ae0f5650af158b855ba14f80a7807bd43e322a3d18b410e8410e048e55e6849982472247c143e0b4e055ba1919670886b5435b235b91ade86b84667019a00cd40cd70336834181a1c06980364836780cf4069d033f01af80d980cef06a30ce1c46b2843a079fa1829671e064e49b2015540ac2b3a3429f014f00f7a87c6423a031bd498c1239673484ac023a011710f8cb39b451729e9827c0a978242212c511ac8456051702a380a3014be04d7814a4572e1f1a0c8c8c8f0aea8b7650c72847402a90ce14242414e414ec182a2b18235a091c85d542e2012c012be04ae03f0acde90a72043a46a3064659b6a33380cea0d3f035881af40c148a7602b0a19680b94859408b90cff1996ab27826c88e1647dfa19541b5c0b4702bc01c441c5e072a19af229d83f442eb95acc86a04350a1a890cd0066a066b819e80cfc0cef02422117108cc08d64224016b5145c059a42f90635855ba3bbd663e331e428602b58096a05be024722add0fd08608079fa14440a240f6747ab22d385c84332c02eaaccb5199c066e033a810f008bca8b015e69c6e964f2dfb835aa35b91ade8cce03350335c19be0cef021e0117940ce8897022b10058ac50ab7825a81fa10c100f3f5985816f85746325f4b2322c180b040dc74373256c80daa06d9037801bd0138c277e091c959546e721ba12a142866050f81b540db00f5643e321bc81b5e0e3e02782277d2b8223dd07b3a1ef50aa21590469fa1a850d448cce03350335c19be0cef021e0819d08bc84564071058651130b8e26c90401590ba1bd10db206e665b70401438ea38fd0daa0db606e381b68091a848c446f15df832321554b3741239093291624553815850a9453da16deb9ce15fe32c20b1b0401436a01c6425aa105a1b8e952016cd08f7023d26ec82e29e7d883d8624847b0b66848f21c291c2e86d5036c837380dcc505619fe06b906cf03698d7ac12390d1285c83b1f040146e3a1b990daa06d9036a0385ca874ca4c55bc24790db80e2f194932948200a2479156e86d406e701bb40e320e56020b212850ba2162e42daa2ad8155e18f6156e8a7e02a686cd4246c1b519424ca445d7429fd21cc12a82d6c17c40be0211a123c86d646d7a36b80db006ee0374045b8250c10050da82e5c64fd0401448f2105908f8048a423699fd8200a2479175c86d4036e837380e32071d020b21285179e845802e8810c117fe16d608f8b8f208b210c2175c8c8e5932216700ba010de432a22ffc45b21972191c8b6642daa16a00c74b6be64a015950b1f059191b8e86e4437321b541b5c06d9036a0377c0de80e17190bb24686e721ba12a1406d5036c037780de4070a06d7838f809e089df42c728f740af40af6133f31d142db016e816ec05b8190522eb9191cb1cb18f708c801ffe322a45e3817900c1c0ca6065383a581dac05e117c687ed83ee81ff01d3e0edf03d8a1e680fd20fe747f7a3f7d168e0578057f8c86920d0a87a33e532073e19071d037a81005175c89df518a04f08333219a5199c066a069f836180d0206d00cbd062498f10f4f8338019d5767c1c291c2c86d506d7037380e22048e43232171063f20499467fa33380cb053de123c89570250a11440c22166a0ccc86694667019a81a7e06815c771d6349aba19990cd2866c4667019a80cda0d86036801af05cd618925c428539171b2b839199c066a0336234fc1b0c06810368019b40c4886bc1735997a869fa4af43514c6c55ccc061402eaa17205d3a78ba27dc1357392330e11dcd31c4478b0c6c461c21de263808e6e18d88c38439a41001156e85d658db21448637084b9025d30e498d88c3858af4c4346226315d42f40c6c15ce4c43e175c8eee03bf01df00ef4b15e44e38c6650862284418b481de52b6aa87a036a21b690daa0db60385038fc179e8ef642c02311855ba3bf9506eafa1029b029980ee8877542a60132062d20779581681001091c8646579a2247c5db42f2c02e4812985da6845e422e227f85c1a2dd0021201755081aaef24417018d8197c14f10312218440c3a2efc436a81bc80df0285844fb241a113cea8521c7d302d02472bcd1123e2eda179601724094c2ed3422f2b8351bb4c0443b94c55462ac8cce03330c4400ee4935f4add0d866235315358880eee82eb2c4580baab102188b8c4691b0c86c64667019b40ccc068c034881ae4596e8678027882efd14cc055d189eac43c77bc1001091c891e587f2bcd1621e2ba6061f0423050b885054251012980efc077a477b21de5081a84d0026b0229c08bc8b47057f816f00af0082e03baa10c40b1aabbd0385212850daa08fe5b73064643122196187fcc43c3be417590d6aa4aa1adf05d642ed01dc16204048e518faf34820021759090030e1425d025d80bb40799587c227f861fc9cf502e30189161d06866091caf34448f8bb685e5804a65da70f065875a36190d8a9cf50df9a333819ae2f3442ae836781ade20ea20e70646567a01960d0cc1919191e06600c5f05d5877fa13990a741e660b7a0401424722479616c309b4222822380e74b0b81869a10c44fe82fef3dc70ab745a70c2ed0a240e9f541babe840a6c073c439ea153011be04c8027d21be50df48dae036c01b901bcc0e07048ba13b10a5a148a0e72a56e582f848e85330a0dc74fc1005123c88c60463811901d5eb0ad45330a0dc76fcc280122e86e446d703818614a0756571f0edf855ba3b7d5f420eb642a61d90821889fd03bd81ee157349c49824722479191cb06d181ca1704170c0f2703f201fe41fec07ae43f82c1bc6112843113fa0bfbcf72cc0b4091c8ab7579a2247c094c05c9176d0bcb008bcaf4e182001e910fd8851202bc01ff1506eafa1029b01f050f9488df05ab238b9509438be14cc28370ff9078a03e801f601f6e07aa581f8c19114cc28370fbb302d02472c1641e7ca56e579a2247c094c05c9176d0bcb17a742add0a24048e579a2247c094c05c9176d0bcb008bcb04003e92c1040f7888df02640b8510e048e06436a836b80e3a0de6083404f097d087dd97a6a3768247210c44fe80f3e42210bfbc3e941005091c8bae580f215c015cc30201810ac0ad0862044217f78fbe8e7a8bb1431241710604807be446f82d59604699bf1c5d2fa10fd3048d52560b56980887a085330a0dc3f4c1005175cafeb425e012f41e3c878257fa8c04d14cc28370f35300503c0295b926be86664334a33380cd406b506c301b400c489cf710752f34855ba144809d886f246f321bd10daa0dae036c837381bae06e60aca81231123ca535219f048e421889fd00f00844203c6ab9bc5e6884a61796045e85a72fdf8200a371d0dc886d506d701b500dec06f9020b2279c08a013ea0800848e42eb217105e68891f025101290094c05c904a70bb685e58045e422e210c4084808a717a70bd485f40afa117d8a36191b0e86c54a78a33380cd00cd71769a19981a1c0d260eca234b81b1e06a202aa010350ac284190533813610a280baf2aa105d6432321891409a1481432726865199c06d045eb817a80d2c066a051f228fd0d28bb3a0a70a0de5e98af9d429b283797c523619199c2ed343330765146ec04d607efa92515e1605e803088be341e9eaf650f890bae464723079786c1001175c86464647218910c22061d10268193934328d9f4368217a00cd0066a034c819a40d282ba80206a289c5da6882e0503014081fbeaf0b178683d3d5ec288e70296218d85df886d503850bd9147127bca1efe87c051c49c9297ae21b541b8e070a178009178200a2eb90da806dd038e8bbf1082c8bcf45ff82ff821842add14cc0a7f141b8f4f89afab835769c19195e642f3d0312281342902864e46670367d1a6c0d3f0334029dc1a7c2b4e0ac306c44362a53c50cd40cd71769a34dc0d4405543d4d0646432c2e0682472247c094c05c9176d0bc8d0cea8cef433c2333819ae066d06cf035bc0d8c927a08008646422e2117908482ef2578b818910d8a94f1466b832f88714813429028cce3cb106f2437a21b540db206d406e701b992754307c0c209bba175c8c8e4314018a818ac0f4e43d828c5c1f0e85aa53aa9f0b91c48237c1efe9c920f81040145d721b500e3a0e47020b22f3d20d00b07026f060182eb2bba40c48a04d0a40a6865199c05ea06cb064282eb236191b0e86c44667019a00cd42ed346870363c0d981d94432121361175e18c619cc8ce74667019a00d6a0d8606cfa49e82002117108bc8424115d2e9008010a670a29040042472bb1c081a846a44a31434820021009747412390c8c85c605c70bab839ee864e435aa35bd0cc0066106670335c461e0666067f8341819de2e8a424ca7a10096284545d1d04004247236790da48cce0336819c00cea06b50341017553a1cae99024caba2912be0418220d0d864362a333819ae73be0baa8b8e09b221699199c06ac46c3019a83d06189208b8aba008bb04004206a10600834117a5cf48cce06cf017185d0686c5466b9cf082eb2189139ee86b64c5f219a017ac05ea49b706600c4905c602eb21ab41afc0c2e42f502f585a7c171541bc4d50171c13573c450b6e1734ab96d2c2c8dda0bac9b140c8d0b6e02e28740172dc17590c8c86b546b7a333819ae06b906cf01b14362818920b0a105a0bac85d542e302e384ffc9364466701aa01afc0d860312230b939ee8baf05eb0367d161e866806a7238b8200ab9005d749fd116dc2cd45773275f0c490e1749e22e3d82f8810884cf414e941bc7a88246c23d9376412390932855202b0a1520a7bc19a41aecb87e08028bae458fa2c7915ec057a02c001604848c19195acc2d7c0c9d040145d7212f0097a0790478f213b92acc724a0ccc06b90882ae0e89ad0b2e85bb04109180c060502eaa35d9306a866a0340ad7d848f23239150e054403d5276403de44dd93fa419190ccc86694667019a81b0c06d05b932e0102e5217550d6486680d6d184426c90aa702aa052d0308852060fd0b7e61f7e9c920fc3048e51900b7a0093287ba422b02a9c0c8c85d4032d0b7a840eca0674240857f433ac4d5d090457d219fe86814667019a80cea066909ab8819d08bcaddd030a87a8820021154081a844a0f630a76190f0646467fa1a09199c066d06c301b496e4c115822e419190d6a8d6f46670335c1b3c06c5167a064e82472821c46a21266114e86765b7286d5072f819700ca8872d4397236b80db006de06d795e18200a1b500dba5786191c870a470b21b541b5c072c03980197032a4b66919fe86814341233380cd4066d033a81ad40cd20d7603690410826ae2cb65458060b439ee236a430a87b196c8812390c8cad9002eaab5f40c9c949044afac1396c321ad51adc8d6f4667019a819ae0666033f033bc26aeb066091c85d542e4ac8f882121ae53d5c8cce069fad668f52953796b3848e824724109180c0605153a8a20cf57412390c8cabcf49aba19990cd28cce0335034fc0d6a06810368017555acc064e45cf2c138247219190b926a5e08008ab742eb21030097204ba04bb025dc1cdc0f2e0202017680bb82cea16792b5305a88850c02888b4e11e0c8aa7022b0a07855ba29980a78053e03c321e112b9c8a8f2bb30646569b2323c143e2cf702472b3a40c14ad38448f857542b9c575a091cabc909330ab743232193959ee2ce916082287c0c14843116890b3e01e0cad1506632158518de0786519002ab809b4155654cd21bc9145c06d5054ba1bd80df804f4027c0279808b888a70a11048e42aa884d824cc2479156e8646430e819780cc20c3f0295015851e3e8f0643c322ab809b428660aab2a6690de48a2e036a81bf03d1c8a17427a0116822d42a5e0aa8141214ec060a443b2bc88286830fc3124b3ad59d807994247229d859c4191259ac191a143e18920c04b3a210ecb04259b607994247229d80c88ace0031caaf28ae741919191e065e03122143861741919143e0624430a019390cbc280e0f33048e42eb219190ccc8ccf4334a33380cd0066a035401ad41afc0d4e034081b400baa8658032722e78093285c8061722ebc17ac238b161f040042eb22b7815be2c3e316c768258248a66055f014e414ec0a6f029a8b0c00baaac9d4301018911b0c86c44363233380cd4066d0333033fc0cfc067803cc81fa160cc2e3ca6e4b2690f2807e559270f4f564b225bc1e2eb24e591c8e6e074308c80169c048e4ffc081f824cc1f741dbe2c4d42c301fa008008401424722add0baca32003cc81fa40f9a87c45624a81f809328cff4340aaf35199c066a102b04d500b8a05c606a381ab41b1c06ac1033a11792a3e8fe742d3017a4114e04480225013d00c60040d457702d3d108e0455023301ee9155c04da02888b14c2b6a04164aab215e4132c103f1bcd06d646d7a36b80db006fd06f7285196188b0f40f1820680312274381b0c86c4436327fe0199c066a0336819980cfc06785833040042eb2b0cc3a1c1ff80f062203c0bb405dc0ffa20038603818195e4481303ef417590d6a8d6e46b7a33380cd40cd70333033fc0cfc06aa035f033bc0d8a062442f48b075176e2bc70c1505d6560ca17705790182a0800848e4c168819d08bca0540933231e09332c0215e7a1001091c85d6425d025d8101e0a1f11ac88c7809328cff466701ad43f527fe2080085d645df0101408100a1f11ac8123957d805d550438401509328cce03402a2b50cea0668022f21ad0173e84f855e906b54ff295c2850f01820312419190d0096294334032f80cc406990a550401458f22c7d160c56e62acc13b2177e8c6e0c9d2bcc55eb1eae86cb257815e1caf310d728d764667019a80cfa06814feb0a1f512110420c890a1f3ff10a1e0882a7f4848f8287d18f4287d01bc10010bac8ade056f8588836621b390cd4066d06b7033f95d641ba12a1486d8071f10688c3e2bae8f460a16150cc06f248219eb68553aba482472561d26be095f306d05a20304a7f493fa85d584efa8f7427848dd9033c123946ec60b246ec1c53388104560a0b04014ad18a3f0865c20bc22741001091c85d642050221c08880bbf4d4d845c8200aab090b6c0b7605b7831f818fe2b8a039e01e711efc8774543328ff83232abc056422b4d15bea2a380a90064e46cf233380cf20684034b2b0e82472ad9d199c0cff069301ae40932851408212593d1d0c0f3f5444a3bbd0cd028660aca859190d4015b202b0a2a9c7b3c1001091c85d64337019d40cf20696069f81ac40ac2ab5044af0819d08b8882f0235010f10a3a8408028a22efd0d2a8cd71aef06464a5a1c1685030556824721919191e2ace4667019d40cf20684034b034fc29eeab3d02b0a1554093286165647040042ae02a3856640514159a2564d083204180a3d046a0263051e8693a1a550cd00cd706d3835dc198c9042461f83a181e7ea8894777a3d592b0c3d9e0d02aa0b5621048e5581a2a380a9013644667019d40cf20684034b035f8561c8b9e024ca1a0554160c2e43350564d583c10010c8c864e4c1aa1b41080a066a0235013180d2805140a3d048e557a0abe9199c0d260b0621450096011152c9f048e469f81585096004995177868083232323c0cc4231d26c9048e448f82a3c0ba82ade0a7801001091c866e033a81a100d2c04a40253028fd08bc845c55681609820021239559c8cce0337019d40d2c04a40253017202a3e8a3f422f21171098a0424087906b906d3041091d0c0f3f5444a3bbd50cc15950b23256c83d0c3d9e0800848e5536a247c54ea8405020401ef5151e2aa102eaa1ad51adc8d6f435c233380cd40cd703368339819ec067e0677835180ac2948142aa022b808f02067422e2a869128c1212550c8cce067b05205091c86464331032f80ac28478035021a850d44866803350335c0d640cdf033f01b3019de0c87462f075200948045e4242043c8247219190cdc0675033e834fc0ac286620252012980b92045e4327210f11b3e84844334230882eb21919177e8d76433501b400b9223070c9d048e42eb2191954b407bd05dfa1ae51aec9eae4667019a81a7e068103680126509600b9e02b0a196832741001544e2a410f5701755208486b546b7a3a18080a0408079faa225199c0cd714330401519de23591033a3bbd08ac159507b3aa19caab412390c8caa3414e78126519fe86824667019b41a7e06d202b0a1988a53c1001091c85d645470152026c88cce1458012650d02a8ad433501014a6a41001091caa0115058126554228548150d24d91173c0cce0c1aa19b9501c10013d5c05d54821235b9080a040803350337c21e410010baca9e254e7810143d5c2efe08008cff4340a33380cd4066e06bb04109080a04080879048e4323210d8086429e9024ca40150d0086824667019a00cda067d069f81ad41b2c0cf7036501b480baaa93602b0a19885388193a53c4854814e103cfc2a44983545cf1eae83232a73c0baa86b5435b21ae1199c06680336834981b3c06850697035180a28056154a7a1554226e131a091c84b005cf015851a7e86a14667019a80d9213644366018e40c5a321e091c855c054701520536a93644257033380cfa06840242213180a30a4c2156e9eae02eaa41090d6a8d6e4667019a81a1c067e026c053381ece8aae026d055590de486d5038001c182b708515031b029792bd288e7051b04848200212390bac86464206012e40974097604bb81cd41cdc075203c881e580808080f02ed017701dfe879943c22a198181e053803c62a40c51e6a90c148c2a52c0baa86b5435b21ae1199c06680336833fc0d220d9e06d3034b81a8c049954a7a15700a90064e54b40a578af4c2add0c8c8636032f014101e0c8aae026d0555920f856e2156e863e0663216f0187e0f1f478322bfc155c04da0aab21bc92a6486d5031e15b88323215850a388555526f048e43232a4c009328cff434021a09199c06680336819f40d2c0d3f06cb033dc0da4293602b0a14710cc4062d0c9d064642a40193908f00cbe148f0484824721919096004ae05cf0a4740c9c936446cfa33380cd0067d069f836580d94048442b0a18e4146c321e0a90062d02b0a147120fc1a82091c8770421e256540cdc8cdf4667019a819fe069106b70a2e024cc1239123e0a8f10b0010f119bc866806970129051bc10050b6c0b7603b8256542c8c95a3023e81b990db206f404efa13c109b804dd143c0416945301dc12b2a28e6454781239094804a6051ba91c022f4225c3d40910808bd0646546d22a3851b88668035001ad00d6c05614cdc05d5833d034b8874c1239156ea8ad024caa2c1199c069106cf03698517086b646b7a19a019ae067106778117940ce88a7022b0257c12bc0f065028a2ab809b41556437921b540df815b8450ba18d80c3a331a091c85d544af812c0140e05be0865a56c8783412390cea06b53f230cff4667019c00cea045e422721714ffc4123946b2231e024ca33fd0d008cce0334019f419ee0478090b048e435ca35d9199c066a033a834fc0d02206742b0a257824cc821d1b2c1001091c8887074b811793536410a0fd08c0f0fbd048e45c781720306a8b9e09330b4650ff137648d904b450f704b50ab129fd1307e34fe16eca1ca20d0908f2b6b040145d72133008440bcf483b84899437229d8208491112ac505d6453b05589217686a1433501b3083d491b437a41005175c8dce437421b540db006f206d7838f845d813c20bac86b90855841d05dfc2eb909e089df494da265c09ba42420db037ba13cc1422156e85d64288814480f6491510f5306d506d701b500e3a0de60834129b82de840f4502a28264f3e87961199c06b906cf0a0d8506e8a7602de1e4b8c5b27fa82eb2191949dc8d87436221b150cd0066a066b8363c0d5406cc06b782c590baaa80a30d905bc07efa941d4a0a0cce035c893b90d8886c543350335c0cfc0d6f02eaa3bf94fea85353c190b8e02e309ff80b8a280f0f111e3d94021d0e853b0644853b064585bf0fdf82df1e4b829c062d80c9c8cbe0321217b0318c1ad51ade8cce066b81b143c9418920bac9d0002eaa78a89b2419193b3e93810c2da8bf8c6ec7c1c247412390c8ca56e42db09fb509300f0f4ac12580081e899cc4fc6a7e403fe214e8308426dc4d3f0b6f0ff926cf138ba29980a7405390537014d04ee28592077f21f74309887e907f7a3ffc0ffc07c4476f83a7c175c847d13ca0237c122c8dc7437221b541b5c0dce038c81c740e580e060384838bc4ee827bb53cda18d00b082f3e156e8c8e53d9814950a9a054e13d2a31dc32a42eb9191ca7a013d2a18580f6284ce0266815f8179e85ad42c201730463416d6091c891e4250a981512ae4506175c863c05e7a133839221ec6191ca79602daa174018ce195218ee063c4cd70ab742b202b3c15ac04b604b7056551b9e9c910dea836b80f628624437e818740c280c2608a601ee94efa962c422c826f850bc9ded0c6898d24bec97b21b8e86e4436a836b80e000e062ab3058605a7274d86d706d68e48a76c836a837584ab453d8229e53de091ca753024ca33fd0d008cce0334019c00cea068906c30339c4eba18920bac936b0c8d04005033a1179089c8402041b022b90a04273a0e308db60e0b0b4e4e9d0401448f2223c2e121d164e98191a4e722dde4e908676433401ac8e0b4819d08bc8454022b010010c8c9d48432c01ac529ec0cce0312219984e4e8836081b0d5f4358219a00cd406b206771d49855ba565512dc0dcf5299a9bb11b5c090f04df01b78218423fc137c14ca0c8c865802e5253dd0d648cce0334034381b3c067603450193940ce89ce430f0115026cc12394db826a6024ca9c08169c9c420c3c18920bac98b61171a53d80aaa06244cd705a84c7241b500dba0416423e0430830f031b8663417590ba818b61171a1554184c26f9031221879374417591b0c86c44b91a33380cd4061e06d303458198c85fa139f05e20d5107f18200a402848f43a7d16ec1cd2177e973e089686b98200a1b500e320416423e05b485b7816e077f43f9d16ec1dea0c8ca65b08c3213a1199c04c206c3063a40c488616030a860d50cc25a5e08028ab745d721054097804be04bf039bc0ea8078a03ca81e604d6a8a660c2109ae80f0493b2135581dc514fc1e1609e826b603b8a16e134fc1201356c9a700f0a8a6e0c2109aa5090026ab03c122d3836fc6cca0980265b09d1077142dc04ec934fc33fd0d048cce0336836180da4258e0c4919e50d9a067c422f49a640ee28b760f3504801348211f41e1c8534134922dbc3cd47244366896d6191c879a429d0610811be267e048b299e50dc886d506d701cb01c0c05244633819510cba18b645c70ab74567856550a449cee1b9d06f80e48811790f0484480308920882472247c094425b34533014e80a720a6e4cb90bae464721c740e580bcf46330654855ba15902b2a8dcf4374236b80db00e0e038096278e48a6548344a3459199c066a035c836780d8844da0ff80edf0c2621e680fba07e9077f23ffc156ea611474f81f110f6287fe0633815304c2c0634046f82479175c8c8e423e898d0122c8dc7436a837380e32071d0396097112df41005156e8bae456b056551b9c8dcf437421ba50daa0dae036c01b641b8e06f80707036bc1c7c0def048ba2f3d0c780530429921484085809bf020b2279c107c13ea123c8ab7464722abc0ab057621d3e091e455ba2eb94c0e87c443d8a1ff80a9808df4c0307c443ff02add0f62854c046fa5ec92fb012852b2a047a12dca24590daa06e4438e836b81c0c97be175c8dce437421b540db00702071f01495099c063c179f0401455ba2eb94baa85640acaa37391b9e86e8436a836b80db007020707036bc1c7c0525426701334179e8416447b81384299411f408028bae448b2371d0dc886d506d701b500e3a2199470301495099c04cd05e7a138420b42eb9191c871d039602f3d18ec1952433284a145e7a19510c008c6e1b8e0702048b214b8523c3c79351e1e0a4b2a866a0334819f00cfc06860344034581a5e06a5035501ac01aec06c80366013a1139e848e42eb2191917ae0bbf42fd063a5134c04d40667033fc0cb0094e305706a1036201b400c48a57212c7233392c1417590c8c86890c74813a117ae25834647819840cc0173e31c914a70c8d048e50568646820021759097204ba03c8827390d148d164334019a80d640cee03cca2dbcea4c19190c2a0549097f064e8200217594aca84b9025d03c3c0f2209ce5252a4f48323293fd0900103d12ae21924192e07dc429d24e9927d216f414cc053a0537077b0309887c443cd01fa41d3e07fc03ee89529171c05c602e28933ce874237c4a2c0fdf423e894cc2b2a09164372236b81bae253402472247939221ff803d8a126512ae04a1529a8758c7f3c1144d1941289296437390dd086d5036c0371c1b5e1207122f091e455ba24591b8e86d506e701285155e252110cea17447f7c229c4a2e06245033a19d519de8cce066b836781ade83aa4938123a091ca5051283a33380d7224ee4362a1b1919ae066d06b7819e00baa982c126a048e835a83619276c33fd0d028cce0335036181aec93ba207a24f9127d214e80a723bfa491e936a0c8c8649064b81dd90a7293a60c8c8689468b233380cd40d6e40b124ec126b05d5835aa5a3926c456551bbc17592ac48d3f4350a1a89199c066a066b81ae42d400d160362863985dfc8c40824c1ab85a7c4b1449a617560baca4983b530646432c1dfa923704998323262d845c6a48926c9040042eb219190d6a86b646b7235bd258a91770667019a00cd40cd70537014d0317c8d0e06ab836780cf406ae068b01b14175e05a6032721891187e05ea05eb82f58139c8b4f426ca1008234c1b911b5c38be199c0cd7035c836780d8a76a60d128d164667019a81b3c0d6e0362083a83124184427e41b190cda04a6033c045e82eb235b90cd406aa3ba705d64ded82efd0c4890cc0d7306464962817550b921da05171a33380cc0412a0bac864642ee817780c4a062606270313c0c98064d03a683b5c0eda0f2f07db03f380ff407fd02ec02ed80c90064a1232245288838d2e86e3891684afa06789e210cb8200219f81a2c04864242a13a1139e841c2bc9245f122f23ff9190c983f1b2d053a1ffd166547ff232191b2c86cc4667019a80d820cee03620819d3f201892156e87a651ba81df514fe24474218811080fdc8ffe42dca3ae91faa16d84870a43c4acaa1ba10db00e3e083403ff90b721fba1ffc85b903f7258f8834490281ffc8ab742dc82dbc0fdc96464b1f0371d0dcc86d5036c81b500de80e171211a14481ebe861603f9272483fb41005091c84f044efa25fc09a023dd07c3214e0190c8d9646cba33380cd00698033d034b80a38851e42ae0251c08d4852a041704a5c7cbc2add15ac159546e721ba12a140ffe436a81b601ebe86f206d7838f809e089df44bf88f741f0c8a8e029c0420064342add474a23a451ef22b582b2a8dce4374254280daa06d807afa1bc81b5e0e3e02782277d12fe23dd07c322a381ffc8538210323db47270401485f8bae8247236591b2e86cc4667019a00cd40666067f81a440d820d7f0677035b80d8805d5431228ee8093284a202e4012980fe485bd02002117146ec042403f721fd9081a9c924417141282472257c09600620422e210010b28082f06172103509ec0426140f064246cb2365d0d988cce0334019a80ccc06c14735239411caa33380ccc06c107ff219091b2e86cc4334019a81afe0cee03620189146e018821b2c8e4e472406421ffd0d9646670199846ec07ee4834216f8c5ec1001109c2bfa0802891e483422df80e3a8e3e471fa1b540db00db606e381ba00db415950250a1231091a847921ab181108031c0008012368453b0ffe824ca1a050cd485fe0800845e5033a584008aa11b2185d048e4fc58499919008d047ff47fe024cc123946b20499467fa1a05199c066a033a819f40cd2045e5041a067824728d440baa983346b7a12b019ae0cef40cf048e42570257d03d41ad51adc8cce033501a980d540afe0b150cce033401ad41b0c06b4118c05d582002123916ec0c864af4a36590d9886ce4667019a80cda0666067f81a300d2206c1035081b1019fc102b4312212c0095c095f031021585090a8484420c01035084c0a07427a84f182472247c09448b6222241586172c16b60ba416d60ba019520cbc1912415618920af03f9a0ac28aa6290304ca026490bd830404e685a39f03884d20ab835aa1699199c355e0802891e446301194eb2c33dc23c412390c8ca2fe02eaa767d0cc4094e0821244442b0c19190d6a8d6e46b7a33380cd40cd7035c81b300d8a1042032221978312429d80a723d3e0cd006b4316f0d67415709df426e81370a60436790da08cce033501a580d2853760c8c864e46cf21b41199c066a06bb0441431d2183c306b05a80b69064650b4a29980aba055e053b014e40a6a0a6f10c8219280cba0c8f115e216e810ec22c546038181901bc10010baca19305c7017553c14880f02ed01770ffa48a0d0ff80fdf47ff81f740b780fdf47a7a2479156e8bae464723058182e079a03f481ff81dbe0e9f03e6a1f11179e871d438f238f91c7e86d506d701b601b6c07020385038b81c1c06e8039701b68094286544ada82abc11fc0c6702a708a1c0a6485c807f3a15e0172c05aa45af87bfc2c6c100509d204dc1100852583ee83ffc43fe85b602e401ff0175c8c8e43cd01fa40ffc0edf074f83f7d1e9e87cd43e223f9d0af022644633818d00ca8872c439721b540db0070a06d7838f82b6a5692444a15b51121889750daa070a0e490fef8200a2479156e8bae4647237380e0c071d0396012850ca88aaf047f015380a6484dd026e02f3d082c8c2f04cb811c817ce8525472321b6438242add175c8c8e431e088b50daa071d039602f3d0ca88c2f04cb8153817ce87214391236b80db00de6039884a6d15ae88020802870a071701639160c0b5f020b211c82d642479156e8bae464721b510dac8daf436d21b541b5c06d806db038b80e400e0e037401cb81c7e04a1432a22abc11fc0b9602d6a88210c780bcf46178265c5f3c2eb90a608532429001374179e8c2f17cf0472082d0c2f29fb21c34218810c80f32048e448f217590c8c8c8e50bf04d5d0baa86664667a12980b9005ce0330033380cd00675035e8361819ce045c43122229c115c85e90305227f80be821d545c381fb10fe887f042de02d1c39248aff0960059e86230871c1fbe8fe747f7a16f0168e1c92457f81c290daa0e2603940188859fc2eb9178e05e4074b218c8200212390bac864650c981755094c04a402e40198008bc8675433b233b90cf08cce0334019a80cda0cf6034881a141afe067e035f01b18120e8624423c217a40c148bee040781008109e0c2e44c701418888424791b9c06ed025904a1848f22add1b9c07060250a2abc2994100142fc880f3fcb05d650bba2ed80bb8862a1dac7b763e0054ca091c86464253017242902864e466701b410cea066a022f219a49abc1ad51ade8cce066b8199819de1357305b0ffe10b5a857c0baca16f0a788855c0bd21892091c8482104c14818f26064e83cc81724c1ac10010baca12f425c812e812ec07960407817684298855629e01ad60de48de6436a836b80e000e06028b1f0b82eaa793107541239094c094e02e48172029029a1946670347827cc1919191e214845bb07998247219194262213602eaa12980cc4066002b0a34fd0d448cce066b833980d220cef0282022b822e41ad90cd00d1f06bf87a810984253824741720617484890bac8646431303139094433380ccc4d5e1ffc8b761043a321d26ae96151b2d05d65072a4d5d087404360333219a519ac866c49c3833380cd40cd70336819d40d080d1e034b034fc0d6a0d8606c701a040d1a06d0034a81af041ce20ec42f4884080b9083d60c8c88cf05478158541f48656030a8131851fc19190c9c8c5f05530145028ec26382a3e889702a487a8108b8856144ff84f286478b9f831221720cbd419190baa85c925af0b7608211f0882472821d171c0b76105da8264412c20a9433aa19d919de8cce03340335c19ec0d26035c81a141a5c0d7f06c781a88220a04004247217590948094e02e48172029028906504a8158540ba0aa602aa011e1080405e904c704440617412390c8ca0a5104b082a50cea8cef433c2333819ae066d035101b180c48894e097f14818323219805cfc123908bca08c04a309068333219a5199c066a033a834fc1b0c06810368011790c48844c32f506664667019d4c164821424741759151e056142e485205154c0514028ea17a462fc100108bca06742248213c206c1239290684a60895867e820021215090c884f3a3f19b80c8d048e43232257c173c81de40ce848549608cee8a4814a78200212390ac28d3f43512333819ae066606778819d08bc84ac022a08198206c12d4fb742d1822ec10010c8c841a044b024190cfc866a035085accccbc1001120c8561442782a9823c417550cb04d920cea9e3b19df04ac022a0747c483c19190c9c86150a5c044e861f88ae8200212390bac8ade056f82ef80f9c04050204016210d5086aa4667019a819dc0d6e022ea11790baa895f025310058fec87fe0402486b5435b235b91ade8cce0334019a819ae0666035301ae40cf4067e0355033bc08ba845e500b880811e1e577a0800848e424ca7de4095818334483a29bc0834235a0800848e424907fd1101e78e20800848e42eaa802d09241ff444079f3882472191940068f0f024a0325c2bbc960b0d75048e424ca257c08ba8675433b233b9199c06680335033d8ff3433fd199c067503589d4982472247c3fca05d54253011790cea86764677233380cd0066a067b033fc0d4c7e3e091c86b546b7235bd199c066a066b833d80cfc0cef022f22518aee41001091c85d64fcba12e812ec0f0f02020203c3f5286b5435b235b91ade8cce0334019a819ae0cf6067f81a600d4c06c906cf036980ce2067e0355033bc08ba845e4fdba247c08d05772091c8646424ca573812be095e031c02bf80b108ae70227218540c9c8c47198d048e432321755171c13c24667019d408ba895f024ca1a012c52866803300198819ce0692028208ae8247219193e708494064b84294aef4748c2eac1158310419e80d48067e03551f86867fa33380cea06b10b0805ca8200212393ef2891f02e40129029068907429a811e10804085605778588820021239093284ae0242a241d14de08d642010107415fc16223ed687ee46078ffe820021239168c1f62420481028110e07444d4e15de8fafa3b1d181e3b7a3eb8878c46078799881e87d610fa28c0f0fb904004f9d01f781fbe90424302830180d7286bc48ca833380cda067503360117508bc9f444a8fa11502b2610363528844c2a3f10424302830180d7291950d4a233380b90547e181e07e80247252812bbc86b946bb233380cd40675035881ad40d02045e4f942257c0baa8b6e3a9111e4091d0c8f185d1f2307ef2303c7ffc16183e401f1f0efd1f0d3dbf048e47ffa2dd820849eae435ca35d90d788cce0335019b40cea067d0340819b008ba845e4f1c184a83040fff85a39f04855ba15300990291a316c767e090a948302570499857f815e02c642d1c15fe2c7a15fe3fbe168e3fbe14fe3d3e0802891e455ba1114111c0739439e21ce90a2404c802a6152983d8a2add0a24150a026407b4c09e086f2437a21b540db206d403731eb683f6211083d241d1508841ce60eac84420ec90f4e42210fde85d7232390c1c0c1e060f81840194e05e102f106a8c3f8c1005175c8f4f43ff03a7c0ff807dd03e2256551b9c86e8436a81b600de40daf071f1eb082462123511ec047c2c59072c4397239790daa06d806db0371c1b5e06ea0200a24790918848d4237011b09ac413c1217e277e0d728d764667019a80d6a068129c705d642fa94a6853b856182f485d683eaa72487d3c237808da504a0a92089709f30400424721759102c0817045f81180177e84844a6b86b986e7a1ba51b5c06d9037e837bcaf3c1bd80df8579e1b8e86e6436a81b640da806f425370c3f02aa0cc68f41048e83681cf78256012b42c0e117616fc1dca16fc1cd20c281e7646c321b15199c0cd702e41cef832321891184c1bdb430f019391b3c86d04667019a81b1c0d9606bb105d8247217590c8c86c44362a53c50cd40cd7065701b301ade064242eaa18e512be0c3e02fd05068247219190d6206b506c3017550c4886580330017290c9c891f0b058d9f82de877982eb219190d720d9e0e7ba44d80c9c8d6e4c5f219780cd405ea0366064287efa16f877f4333819ae0d6f27850400424721124128c040d442789078247219190cc0095f173f048e4323218910cb0756a199c06a806c301629162c862442fc015d4dedc1001091c9c910e8721ad50d6c8d6e46b7a33380cd0066a066b833fc0ce2067e06778126508bc845d4256011390834241e0c8c86580200212393bf48d864362233380cd40cf609b2219f80d54091f025201629120e885608f1048e43232189137ca06600327236791b3e8cce033401ac40d6805ca448f8b9f8200a2479104e041404630231c08c80465024e81278127c0ed603b70207808200936024e076dc0baa85c402e7077491dbe8a7602de875185eb0b168eb581d453b9c1c911d5f0ab74ee3024593b861d8d476fa15300a703ada156e8acf056b1d4b85d72371d0dc886d506d701c640e3a0e2f05aba2f7c179e85fc16cf05d6435aa35b91ade8cce03350335c0d720d9e036601b140c489da84309070cc5dfc17590c8c864e432f0187837b685ea03210edf86cf187882eb261b1199c0d8606cb018910c8a864442f502fbcdedc17e02c5419191b3c14ce42aa064e826405228667033fc24cc72441d5e9d6a476fa2add175c853a029c014d80eac8eb643ae21448099005224381238191c0e86d506d701b600dec071d06f301b840df404ed426e81368179e89e7027d227d90c32229a14ec3b7e3a381d220ea22755116ec3b7e16ac85780ecd05d6432326f54171e062446130165008bc99520ceb066003272367d2920866804af960a855ba1d453a9c85120e96871503b241d5936681aa70ecd0ab742b21ced822f212390c8c84a602ca1c16824722add3a3c07644e9621ad51adc8d6f4c24833380cd40cd703ab233fc0cfc0cef02890117508bc9d2d424321215128c475636981d460baa8edf4247261b130e098530667052d10cea095f08bb05b60e8f016f03b241068206c712538a66f963a348b6f1dbf1d0e435aa35b91ade8cce03350335c0d720d9e036601b1425a43b7e091c864642eaa1718171c13644667019d41b0c045d43122257c0cc01629093306b546b7235bd199c066a066b81ae40d5406c520970646496c05d586c321b15199c0cd702e302e381ade4efa0daa1c0a169c1c6d0757a72450862154846e3a1b910dcc86d506d701b640dc406f6037e01c180e3a0e06071781bd01c2e072604f3072ed398e8c46076fa14e80a70053603ab23ad90eb8906802912265c14bc84dd0c190bae4dcc83b7d0eac8538029b06fc113be8eb643ae2265c09ba2f3e1dbe93810e5423619199c0666067f81ae41b3c0da60c3624d7c0b72075643b2241a0373085780d7a876685d7218910c2c1162030e81d990eb28509450b222d9393285fd05e7a2bdc17be16b239240764443b81d592a8685c4057b8b5682bc183d820021239232a1c83089b236790da086d24667019a80cda0675033481a088c541001091c8d864363233380cda0666067f91a08247236190d8a86c646670335c0cda0cff0351019e00ac2845e42a90225c24cc13d0374007644e26a715838948edf429d014e00a6c0756475b21d71099005224381238190daa0dae038301b9014bc84ea2a911c530df2a16e476fc10011b0c9bd54667021bc10ce437e37981bee42c90702476fc175938608baf0e2001891386685f806cf240902c5410011b0e86c44363219a00cd4066d035201aa80cf00b16422f220dc577c19190c48861e294f04004e0fa36190d8886c64667019a80cda06660355019e0162c858a422ea1179106e0429081b048e432321891382a8cce033a81ac408bc84a6032c05ca82eb219190d720d9e05dfa2f580c240b16432721aa90cc2066a332f040042dc86fcc0c489870435aa33380ccc1bff44379492820021ae430d88d6e46b7a19a819ae06aa06778162920ca842908bb06c5466b835bcc3845521202a13c20ecc8edf42dc86f951b0c86c546670335c1ade61b20bac86464312230980c281bdb430f017e00c9c968e2bcd05d6432322efd306a86b9433014d58200212391b0c86c64667019b40ccc0cff033c1aba8dcc81d59376c0edf429c014d81d6c875c4264014890e048e07436a81b600dec0706037081be814bc88a6026d0279c27d42eb91dbe8538029b03ad90eb884c8029121c090e0886d5036c81c180e3a0e46052f214c117fe0bcf430c82bdc0c682f9e36fa076642bc06e14373007564d53a14e876fc2eb90884154846e3a1b910dcc86d506d701b640e3a0e2f037a0385c0b5884f044efa163917cc0600179f1b7a0dbf01d5920d08442038ea41d8aa44271cd53c164836c29b794d9e0edf8dba05521086204420d9a075686e3a1b910daa0dae038e81b800df21068045301d5935809b34466704d7d1b0c062443088309833e065be1dbe9b3c0da601d5935809b344667010c426be8d860aa4218910dc886110613065bd1b5c097f037001be4114c13fa175c84420aa42371d0dcc86d5036c81c640e3a06f402782277d09940bcf45ff818002da414e80a700756475b21108099015484ab585228c211610821088a68200a2eb9097804bd025f01d500f120f17078f23c980f2a081f0d8906c7d220a8d76433506ae10d0245120bac86464d842451129b686814341219a80cda0d760369030980c2844c6156e8acf056b025b82b2a8dce436a836fc0df008a609f505d6432326b7d08901ac04667019d41b0c045e431224d7d184c06140334a19b10cd4066d036801af0898c12390bac8646461301850177e864e430f018910d8886c543350335c0d600d6f02e4061e0093285d542aa8331918dc2dde35b88d8646671ac0848f22add191c86244308830980c28061d08a6048211e0e86f846fb214400daa06d906e701bf00e5806ec0284a15880ab2055a0250a195108da05cc12ad040042472199819fe135f0c210117935521176220a86b946bb21af1199c066a0336819d40d02066c0200212392a201587422f2564c089843fa0b2405bd0d47a1820d4cc1fb528f88b470feb07e80a9121ae52a20457e08bc86b94667067583f406118a91412650cb404b00ac305d643ef0409d26e42efe0c3413f20800891e42eb26305207a198942c3015e0332619fe43b103c5c0fca040802ec82edc096a1a4942188481d0da886d646d7a1b541b5c06d806eb01bb80dd015950d320117908ba84480453868c809428ab7447b01f852ff485d1056304b28323219d50cec8cee4677a19e1199c066803350335c0cda0d0e06bf834580d6006cc035101b18139e86244617219640cac0561428081365149e5c5e345e1a3e4acaa37390dd086d5036c036dc0e140daf071f1a338b1f059191b8e86e4437321b541b5c06d9036a01b701c2e19ab0fc30ab7454f011b4d0642add0ad005690563015980c221a0d42280114434281f860802891e464721b501b9c06ed03960105909428654423e022bc84b419190c9c8c2e46cf233386bf42479168e0aff02c6a1c290daa0dce33fb1a0a0fc30b9712ad0be60c6b0b47057f816350e148e16436a836b81b9c06ed037b01be40e2267ee096a677e328c85d10943091e427e2166913ce8b970250a174411ec045a096518b80b1b19ef0c49097f09fd048e42eb219190cb004a60c722172917ae06b24c6e04e886c321b11199c066a033318ec82e20b568cdf233380d120d3f06bf036180c4885d64c5b065dd32ba0c2e46cfa2ebc17ae0668027321b08091c965129ef0401455ba2b3c15ac159546e721ba10daa06d8037c036bccd04114020b441bcacac199819fe135f0c210561d336e117a0cc462de0800848e42530126508a8095e0206a20d809d08d16433505ac4ccbc1005175c8b4702c6a2c7d0b00058105e7a10590be2045021c10416422804fe857f82d1c2c6c12390d8a94f6466b81a88af6c12390d420d66308f094e0b95064643e701924192e04b50ab1234fd2be08cce0c1f16a08c9ea64f8327e06244cbaa16e430f886664334a33380cd40d3f034081b400fb8064648a2019600c8c995d0c9d07d1025a8656032cc861209afa17590ccc866c4667019b40d1206bc0273217e45dfc1919307c8cce069f865740c9c86d04335019a49afc12390c8c866102b0a2538a7bc17590c8c8bd70ca7830b91afc8cce035c83678898c19190cac05d64a8782efd17de183f06af03658b8bc1005123c86d406e701bb4082c962e0943183f1b0d08770fbd040042eb2191932688ade056f817640fbc985e203505d6432326108322206244c9122ebc31d285f906670273d19fe068a4334035fc185c864908a2190282eb262d831928bd7027421a250d148cce0334033fc0d6418f844b30259c2288902742dc87dc86c321b11199c066a0333033fc1a2c04e844e7a60c512cc09670813a636c31fe5c8e0c8c8624432c18e486c321b11199c066a0333034580d54632e091c85d643232189117ae183c4274219841a2c866a02e521a84af6c345809d09831139f05d6434483618139e85f90c4906464af806325185c9562030f035f92d1c193a0cd01a2a080085d646c321b11199c066a0333033fc1a2c06aa0813a5535139e8bf6026a861f480d45535318c273e0bac8bbf4af906b9820021759098805ee0894840d8247219190b8062e62bde1ada1c7c963e436c01ba0acac62d8c5ac4234385444bc24741960323462103160896708a22611067fc12390bac86464c4b233380d120d3f035881ad41afc0d8602eaa18910b948c2e433002538175e0bd703272158509cc8d9f4280819a00d841882091c864646cf0193930f005d5435b235bd0d708668066b819b40d6406c506a3017290c48894e25fd048e4323215040a840492025a861ec2b0c1078206c584c200417290d4086680d65048e43232193926c88660033102538213c18920c8c986c466701960c2dc3678091c864642eaa614c0c9c98572903040042eb2191915bc0adf02ec82c3d0d52866806bf951182eb235f81b2c53ca15de2c3e09600cae0b58a43dc322c19190cc00cbe031224458322418240c103f7e0a68053a0f9b095f093306b54c1f92c58af685ca835ca3338a8fc1729199c1ac60cea908223a90aff0b1b0cce0333135f85a38b1f82eb22f5c0c2404e84b5023338344c60b024cc17592290191a090a95dd0bab0400422f21175106c589a091c84a608bd05d64c1082efd17ec04d50c070123909329801425215e38200212390bac8baf02f7017b409b28c8604070215c08540499480d02e380948090616ef048c486a023dc20b41001091c8b6e02dc8162518be041e0206a2bbd117e0461030b014744c7c1001091c840d424ca2618171c06312e2f04004247217590c8c97ad42a105f142f948d86436221b152e468cce03350335c0bb40666067f81a780d920d16035501ac00d980d6f02742273d207a04c402f7017b4081a84d204d38215c203417ce465f819880aaa0c8602eaa1265171c2dde2d40855642e305ac8b26419190c4886610b32240f4bdec10010c8c8fc6020405eec0c4886610b32219a01b3e529e091c8d86436221b19199c066a0336833981a2c067804e7a117512bc0500115d06464b6ca3258192e065d064785c650b2406160200217592e90856e056f02b7c177c0e8607cf83f1c0fca07e60202810200bb20f564ba0813a1139e897f0bbb236191b0e86c44362a1b19199c066803350335c0cda0d0e034281b300d44067804c7a1585151e051a0802a117508ac07e8426ca31bc64342479156e86464647218910c22065e061f83d9d0a20173f433501a180d10069a03550263d09b2901a03ef21100240e86d446d7a1b540db00dbf06e381be00dd0072e0aca81951153e04fe42240229908bc84a80677a245919ae08e7035102959145e15860c8c8c260b91818910cc0173e0274234590cd40cee2c21040042472175909720bbf435ca1ae91aec86bc42e4033380cd0066a033681a240d380d3f068381a040cd809cf42b0a12652b24040d4214010a8258c10010bac8d864362233380cd406b9068b02efd097213a22df617162dff0c8616ef048e42eb22f5c09d0868a468b219a00cd406b2035081585129c0b4e0b950e8e4747a2d1c0b308aff038824b1859f437780df0099e09fd040042eb25a5d09725bda080085d64202817642dd604e84345234590cd0066a06bf833b80d420c2e42b0a13e022f412392dbc056144a7027b8185c8d7f4360219a00cda067603390113822f41a892be08cd704f7833bc22f410010c8c968d0b5725ac50cd40d1606bb013a1139e84b80b5aa10142d840624432c815851a7e86a246670335c0d820cef2cf90d874362a1b190cd00cd70336819c40d44067802b0a11790a940a96089d05d643090bbf832d05618a798b77832321a840cb215860bac86464b4a85a9d1e1e079102ed169082eb240f42d2e96a0466701a2417ae13a20bac864646cf019392ac486a145eb819a81a2c13a20bac90832c9305d6432321f381f8c05d9032725925199c367a0c8c967a0b3921f381f8c0b8f0327236791b3e8cce0334019d40d120d8603610273d0c4886204281045d8200217590c8c84b9078781e4409d094b60d1305d6481e859b4184c2efe171e193a0c8c86b946bb233380cd40d3f036805588a48c59847ff41b080d140d872c39048e4643236590d9886cd4667019a819ae0cff036081a840d880d170815a1891139e8620428095ed8200219e81a5c5866091c9625025805d58344834fc1afc57b20802891e4246a123111bc046d047b011f080541005123c871d471f238fd0daa06d806db0371c0dd006da0246a123111ec047c0b1504a1823c811602594100521b0247a11ae105a19fe90a30d0105150a610428081b06b546b7235bd199c066a066b81b041a2c06c504e7a18910a0218820a38851d420e046a835aa3338333415242b0c10d4aa4c33380cea059408bd0b26162d0668199f0cce06b38b9f833401ad05cfc10010832131a080086b546b7a333819ae0d060677812c508b8842526d904b146670d068345234590cd0066a034e81a84ac6c1320a77415852224199a199c0d7e185d06a04334035fc617425382b0c1585185c89ee09d10b760a7e0c8784f30509835402c98587c10a8206c11e04834113022f410c020b4333867fc11f020b4544c2eb4439033f4241d090c853508f108cf146f04a14a938654831c8c87824721919195e062c03168158511ac57360a6a5732095a12120800848e42eb212e812ee0f0f03c8812650aa404740a530cce200b0401455ba2eb90a2204f044efa26dc136c530215ec105a0e000706028a8a5f8200a110410fc105a08028dc743732550d0daa06d902bd01b500de80e1702c7213c1160c04cc082d151b0b1d06d446d7a1b540db00dc7037405654865c1005175c8af602bd01059179e863c2a9f091e498b0ab7844b045e82608261854bc299c151c15861b5c373e152e15860a9015862088531e14fe07e843040f3f89af845d855ba54282af8846d04b7012350dcc9543436c81328aabc2479156e95734250a11f0136c0b060457812d886f42479156e950a0a63a12850de884b6047b153a89698e068733a110839c41d4108841d560e188db60deb06e6122f10822085048e4323215040a841586175c871d072382f3d0b0418060a2c291e2aa2379a0de813c2156e85112a710401443f810f420b436b87034317c51f426f811ee53ee080084e8427321098087210360802891e44630231c122e1d46175c8dc7437321b540db2071d037a02f3d136e277e0db206e6091904da13bf05d645dfa18290d728cce0d7b0bae437921bd50daa0db6038e81c30179e857a0b1d04f0496504fa872f236d837543f9d0c101e8a0b921266208411051e9f06d50e3305d64323235f80bd254460b042f3e08a0084642d4859985d722f3d29a694ff0e3b060606038bbf832c0c2e8882a43689afc4e082c7443003404335c19de1172175c8dce4374253a90daa06d80379038f809e089df42651069836a826d883ec2e5832e443942eac12310a6494ef1b8f04ca09e106b10b950d87433401ac82e5418e4643441e861743619199c52060daa1c1a09b413b208e2255a187e05540a0b040146e721ba10daa06d80379036bca60c45102eac19802eac18810c9c86c243340d9f828a0a3782e4136482b00451129ac18920b901266199c19f6219833fe218217561aec2efe175c909505e7a13c120f81c760c8c868c03488367809e2064e461f850482782277d136e42560dac85b246d7071a88b18416820b213305e7c2add0a2205120f510ab7453f814f03bac19190d6a8cce06cf1491824721919171e05c826f505d645dfa18290d748c7e03340369c663415780ab8295e0cb0193a0bec331a156e84da05570277d29121426080085d6460381818177e86b9435e233380cda067503360117108ba882f0433840d830a064e86cf21b41199c066a033a819a426ae117620f81bf20cea1172123c8ab744b7012a0246c12390948121a091c8646467f83678225c1266156e922109baa1120286c8a6602b402b180acc146003be212d028ca05780a35211401ebc92e9273f0401420b21b510daa0710238105bc0a0fa38591b5c071123830401455ba29fc0a7a0a7e03d2a3e590f8487fe4304012d40af00b7e0a1ca1b540da806f0037e05111081c0b0602c6a38591b5c0ddf037c84f5d133c27da080284164271011400a120f5e43dc22a380aa204d108940561862301c280e484baa278614330ef913e508bd0401448f22add0b7c141407af2114008a21421425b012851b9c86e8436a81b600e140daf0a0f84168a0905079160c504e0802891e420b21b511b5e86d5036c0371c0dd010cf091904f4281105780b1b0401448f21c291c2e86d5036c81b501b9c06e608370416848f22add27fe13de44a7812d808a484a148378dbf8200a2479156e857902100227c27e684b60250a37390daa070a27df048d437321b641c2e11130b1b06664334a19b1199c066a0336836180da006bc226d042408b90400433303678081a91364212136782bc02df827ae8dae03720385827a21636270c247a0cea86784667019b40d72454e0802891e42462123510bc04a8020b211490da886d51b7f0b1f4246a385d0db21b9a09684f020b700b8e277f139d277b05c609b205d589cf811790cea86764677233380cd0066a035c835fc0d984e420bac8646429c84619199c0689069f8361809d089cf431222f5c0bf2061504f702efd0ac28d76433092da822f2465495344d5d0ccc86694336233380cd4066d06bf036181b2c06d0035e04a80253e07fe42eb2191914ec0b760322a19600bd430ba0b704d520dc007110229212a82cb42c1820b41ad51ade8cce066b81ae41b3c06c525b70499432721a090cda1b4a21921002096a12d6497e934888030d7682002211c081a882f092a045c8417840d861f030fc177e86120c9d045c4363219b433c412390c8c8cff06cf046b024cc100110cc086e081b0b2f458fa1c451b5c385a20da105a080084360219040d8247219190ccc86694667019a80d6a0681036802e380baa91ad093305780597a1c410e228712436a836b81b6c06d406e701b901c2c0df7098d81df1264a87fe499a810e83d2c1001156e8511028901ee11ebc84360219010350ccc866c4667019b41b0c06bc082111628200210d80864040d4336219b40d7807fe453b0410898842479156e8b7e02c6a4c51096c096e0943040142462123510bc43560c8c86664334a19b1199c066a0336834fc1b0c06d0035e044d80c488f5e432c013f10c9c854603308561855ba31180ad0056602bc02cbd0e22871246d7036d81c2c072506fb813f01ebc92e903be229fc16fc060d163f0400421b010c8081a86664334a19b1199c066a033681ff91b0c06d0035e0410889b419a80da0193a0b8c06600c9d12b822d7047c05830b6686d706e4832322dbc208406244322a19110cac065e0c9d06f946d70de6858f24b0059f41b5471341ad5199c06b9088291dc8335067e88708e26835aa35bd199c0cd7035c836780d8a44da0e208711438921b541b5c0db6036a037380df80e260372037dc252a0f5e48ca84a9808ba88a7252d0675433c233380cda0d9e0363044d920841ffa0af20996023808468200a13c113be8996026e041688b607f58904225fc24d2077c493b01e9522a8048e455ba48d0220a04e848ea01a251a2c845d422f233380cd408a708f1833fc0d4204994252811240ac2915d02a801ee10a20285a0802891e455ba144809920a7f027e24398082c8acf0250a11e416fc12320802891e455ba48ec0f4a851202640132409f890e603e1210590a8c04a145378211c12ae12524667019d408ba88a708b687f58200212390ccc0cff069301035093288ce0224811790cec8cee4677a19a00cd40cd70697019f80d440a37448321585149c14520a7212340882813a10d128cce067f91f28200212390d728d76435e233380cd4066d033a81a240d02066c022ea117909ca91e30214012650892103608028431025a846fc1ebc92044667019d408ba845e44538112022d68710438921b541b6c06d40713037dc2410883f020b210b4167c1fd622ca2ade08028440021f04168200a33fc0d7211c803d2a441423e4077c4220010f8082c86d4436a81c4022d68448022f245508ea412390a7211d4022ea11790890116b438821c490daa0db606e7037dc23c604a60933091e455ba255c08ac04a143dc21440873417591adc8d6f43350335c1a2c06c5239b04ac093305d64677219e10cd4066d068b01b18139e84e84312217e417ae2efe0802887e0220810590da886d50388015e00b88165a080284f408ca846ac0f4a887e0220810590da886d506df81c40236245ae08941036123c84524255015e02cb41718173c193a0800848e48828467d199c0666067f83678226c86c64336819e08c5417590cea068906c3011790c488c2704f782efd0bf2273a0800848e435ca35d90d788cce0335019b40cea068103360117508bc844a044b90fe8200217590ccc06b906cf044d90d88866a068b013a1139e84c102610103509aa2efe0d6a8d6f46670335c0d720d9e03628441489b441d8246c17442594160459f42bfc59f415e0597c1288250c1005156e84200211013f5159c27de099213c20c488c27030a914c8667019d422f410010d128d164667019a80ccc0cee0206a115422ec14e83ff436780d8c44da187c0c27177f0cce035c8367889b417590c8c8c3e061f82efd0c9c8d76433506d082472259812ce126609328cff4340a1a09199c066a0336836181aec06d2226d06150c9d05d6432321891184e061505dfa1878327412c05cfc1724327433380d1213a20cd40cee08bd0857203505d6469fa1a89223a8cce066b813080d7206c505dfa30f8312434fd0d428cce033501ae41a2c110509cd10f70d890561433406a0857f87f586670d3f88410d3f8247233fc0d18049942790225c09f2845c468fa19a033b4113822e417590c08435a156e84f044ef214444e341090206c126508a8103621821ae6156e854d12ad0d6e4322219a836643118174e10eb02d22165416ac85ae05af812c90a648a0e116f0b37059b04b2851ba147118bc11aa21c62ade0d98866a1add0a9e09f90d6f0bab06d50e1508de108d0666081b048c42182371d0daa1b760d78866d0cd9046c0237100a86070bbf846f0416848f21231091a847a046b84a1847b04a18295241e4322433386c3411f40b7c123208680438081b0bae462302f3d0c1a871d436a8724866706b58334069284cb82658179e84de082d05d6425a02dd80ac28d3f4350a1a89199c066a066b81ae40d9806c505dfa191117de18920bac8691035c82efd0bea0bee0a0906b9435d233380cd006b5035a02e7c2eac1b150ac28cd70d4510071c7d06b4433406ba84cb0265c848c174825941005175c84c9026501059179e86da46db0e3f836a871d84d7107482eb241d1187c0bf6031222c3d0d88866a0d550bbf466706b98322a14711b2e86681a5d06f213bf06d50de506681b0f05ea0c8b069846670d96838ea1b546e3c36b837ec30f80c48850446c323338348c1b546e74123108f2128620d0277e0daa071d20d104de179f0bae460b830585e7c10010bac8b1642c52415c0bf0040d42bb0bbf82eb22efd17de06444321214e0318c17590ccc866c4667019b40d500d86035e016290c4885f805eb0bbf8824862486c3062482eb22c590b14857502fc0bbf84db09df836a86d482eb230180c0a2efe1b5c06dc108d048e42e0064682462123511ec046d094305d64312240b917ac0bbf42fc0162916dc0b2615df05d642c4a17e057f412390c8c864c03268499824723f5c0fa21266199c1aa2156e8a66053f029fc0f7a8f3f43f421820098013a20b4406090b13048e473f81d2424cc1b990db21bd2175c8dc7437221b541b5c071d036e02f3d0afa211a082c84a146d7a1b60374419a8340c1001091c8666067f810351f8c1266

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17436 21531 == neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17436 21531 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 4 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 78, 86, 93, 97, 106, 109, 113, 128, 144, 213, 215, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107 b124
