import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723245044590043146) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114910844559503))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 18143619768329) (.fork (leaf 48930482233367) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (.fork (leaf 48929945329673) (leaf 48930482233353))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698373275) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57727112241161))) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402121)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129363770408741611182047396))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 100617327796375))) (.fork (leaf 105015642742935) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117023) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926681115941660810297348)) (.fork (leaf 117111478853765) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 137221566992414602499211398))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 57729259970569)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 58829174317131))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232238784587))) (.fork (leaf 44535523139599) (.fork (leaf 61028197556295) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131406606491847)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 1712209))) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981))))) (.fork (.fork (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 119311307415701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 65427317907539))) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 143870437670901272314216604) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 123709890961617) (leaf 141302345441489))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 132506789224625))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 140204444672231))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 70926621139049)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905641107641)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243728991)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276487)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4342025))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4358437) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4211007))) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4342099) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4342103))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4309353)))) (.fork (.fork (leaf 4358505) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4596271)) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4505997))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555175) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4424121))) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055)))))) (.fork (.fork (.fork (.fork (leaf 4538823) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4522461) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4588009) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (leaf 116559507521576) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107921520) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7fe07ff985f5136c0a6e0537849f57bcedef844bb13e880b186196039b01ce01cf4073e074383a291d16071a0737a26fc165e073a70bf0e7f83ff185f5136c0a6e0537849f57bcedef844bb13e880b185bd004df03fe80e640762078b03e7c1f7607fa0773a3d29165e07e64505474083ff18480b776dbc12de5184f909fc0a6b029b17be10b1861602d8734d50a282ac3a459502cbc0ac814f24ef436f401ff4073203b103c581f3e0fbb03fd611c87ff1847812ec0a1630aa03fc81cb60ebb03c303e5c1f6655790ee307fe161d3851d3bd0dbd007fd01cc80ec40f1607cf83eec0ff45e821dcf0fff308f01cd80e700e7a039f03a2c0e3455791cdf07fe07ff03ffcc23c6122044d01cd80e700e7a039f03a191d148e8b038d17c44be7a8adf02b901630c24adc61708f1848816540598c225612029aa16f0a8a0c3ff8b9aa1d7a1ffc61161e1d0ffe2f338ff383ff14490a282879a4595173ec3f841ff81ffe0f176de80e7283ff03ffc12ec127d2ddda2b6cb7822c3a45ad82d680ac86104478ba15d073943ffc156e5f0e2fdcb4d0c0ae80736039c039e81cf6073e03a103a2c0e340e7f43a0a29f8c19c884616fe2216c11ce49c24361236290d248d8606c5832dc0d9806de037101ba01b760e2f03560cd5035328501050381cf11cee887b46352146414e4d0a845238148812940c874264813c90c9026ae1ffe5f0e302c2241cc14486c246c7a36180d900db20382048e4131c84c6449f182e90a020a07039e2a52873bc16c91ffe5f0e0aac2cd510d588d5a46ada1ab9196e0cba032f032fc1a1e0d4b066f81a1820e2df3e039e2271c5294096f2fa18e7787ff97c38c0e4155845e302f2c66a886ac46ad2356d0d5c8cb7065d01978197e0cea068781ae00d7c0d1706a58337c0d7806860838aeebcbe7c073c44e389448c0f60e77430b018b9826e8b3e028b0da48128c13a60800df0e022d01464bfd888ea446798179129c207a08008fff2f8701404140e073c473ba944808b4051904752233c103c894e302f0263909889239427d0a4dc380c36cd0db486c406c5837180dd540021ffe5f0e2fef181090a02073c5289012284c4088ce19aa2316811d486ac46ada1150196e065e06a30337c15f68b3f20e3604045e31558820023ffcbe1c048a13102cd510d588d5a46ada1ab9196e0cba032f032fc19fc0d46035c0345c19be0cfb035e01a1820e2bbaf0b84839dd138c5fec46d9236cd0db48db646c301b101b160d8e06df8371c0e2c0dc6038c01ba81c360da72fff18029119c0a460eb9023a914e4881e44eb810804fb418d118d48fff039e227280c48062e43090309c13bc863c428d5e158200231a9be1c093e04a702528103cae8e4233028b810e61d25447522fb813b609da0304a3268910410011ffe5f0e04c7213195294094e04ab01cf1103c862404b5827ad147439da0b648fff2f8701b091b1e8d860364036c80e180704091c812284c40898e42632cd51127c06ac46ada32dc0cbc0cfe06a30337c19f610714b84839dd129e094a02e32ba39177e0a2e04398749517dc182608f085b243ff03ffcbe1c0ffa039901d881e2c0f9f03e803eec0ff40e8a43f321fc110be0a7e2fab075ed178c33544356235691ab686ae465b832e80cbc0cbf06a301ae01a2e0cdf035e01a18775e5f7d43612363d1b0c06c806d901c10131c84c644ab0122811f4970903dc227185294094f03e0a17190c4804b604f5a28e83d757ddd1b0c5f6e46d3a36381b6d7dda1b64098e423c21ff8be1c048a14c1023e92e121ee208f087fe2f87036fc091408fa4b8481ee1a69487fe2f87036cd0d880dc614c117d5c11d488ce04e501f0509e086240309062eaf875f4683ff17c380a020a0703e0a1ee1be8a294a46d9236d91b0c0d8e03610369c119c08ea445b9d39af8702f1949ac17190c2c04e94253028a974741892de3c1ff81ffe5f0e2f7c214d814de1013432d16eed0e2c8e2f47fd01cc80ec40f16078b83e7c0fa00fbb07f501fe81fec0e8a46c30362c3bd08ae60368836c81b145f17485082c7811de88ee6f2901e69b43d73da0ffc0ee769aa2282c164c0976aaf35f0e029c029baf8643ff8bd021f6a0ffc0fff2f833799c0930092fbcc10ffe07ff83fc81fe60e5b075d81e181f2e0fb3074336c39a6da892e04bb5ebb83ff03ff81ffe5eb007f703fbc0ff08ff207f98396c0e5c0ebb03af01e181e1c0f9703e603ecc0fb40e865ef396c39a6dadbbb44bb015c40fd4deb82f5da217c11f65cb502d9231a9268686d14369236991b4ea47906c301b101b160d8e03808373c0dd40e1b06db048e4131c84c64e9caa608095005c6424882efc14e48609464b8a3787ff01dc514176f321ffc04fe050b028380a10077147bfb49dc3db41ff8b79c5cd52f3397a04bcfa84fe053516eedb7822c3a6f5136f401fd57a4a0ffc0fff039b01ce01cf4073e074383a291d16071a02b9039fdbd260e6f69a4535482345e2f83ff16f403bd08ffa039901d881e2c0f1707cf81f401f7607fa2f4103b9d142c5e490f35528fa24907fe07ff81f79b7a039fa0ffc0fff2f3681cd80e700e72073d039ec0e7c0742074381d101d148e8b038d17852e30c1ff8b7a00f1703e803fd8bcb3798e0ffc0fff07fdb6f403a341ff81ffe5d3b039b01ce01cf4073e074523a2c0e3571860ffc04682f17b6f401ff60f1703ef5d3b820021ff8bc9289ff028101f050f7088cf045b881e85e781ff8bc8607b84284978dee9dc1ff8bc7807f06e8396e3514de0a6aba7707fe2f1b01f05141e5cd14537de30af19229bcb776994458755d3b453517202dddc1ff81ffe0736039c039c81cf40e7b039f039f80e840e8703a203a291d160746038d01968bc2884fe053502858b776ac32456d8b0e9a257418e1936321e1ffe5cd103a0b76c4b71a89b6093ea138409bc09bf0505039d90e7488fb2ee297775108c0b1b0200216c918d48ab72ef1a1b091b0e8d8f46c301b100d9006d1037601bc41bf6070c2754238580e0804766394031e87bea04100a79240f40c108c0a45bd02ef8150e155a1ffe1aeb073fa2f3c962c2e9eb80905b24635223b90da28da646d3b4258b8048d8606c58363818f407010385037f81c360de7239402c6c29e4903d0c5e21821177c302a117c5d5c2e9e02c6c08008fff04670124008cc073c45afa20791474062406ff302d91b16061606d31742073bc3ffc15b62c3a456f815c81cfe8591053f173ec24fa0e73447d97635117c5d5c031a23ffc0914299c536c8cd510e7886ac46ada140415140624065b81978258686b8035e02d38775e063c4613862eaebb823b90da286d246d32369d48f20d8603620362c1b1c06c2038081c280e1006ea06ff0386c1b6c123902633711c4c743ffc108c2dfc442d81b091b148d8606c58367c0da20df706fd838bc08ec845e6eb013f100e78850124e12a3910d24955766a90c6a68950146820ee16ba1ffe08e62ea42b0e90ae40e7f42c8973ec24fa0e7356fe21b091b0c06e806fb837ec11f6091f024816f2053956e3524fa89bf0505175050d848d86b7ef0fff0d75839fd0b220a7ea19d19c30d8507fe2de803fe80e640762078b03e7c1f760fea03fd173440fe0dcdc6e82249f5137c09bb050503d290f5cdd072e8ea2118086007e642c8829f8179e4b1627d78aab89b9222f8ba32a8730d85040043ff01198119c0490040f21f0516be8b1b051d018901bfcc0b646c5818581b4c07b8445b88ef961d277a10b2373ea0ffc5bbb561d22b983bd08591053f173e40f348a0a05e7dbc3842f823ecb96b73c6080084c644c7210880828207a0ffc048a14ce22f1866a886ac46ada32dc0cbc0d46066f842a92e1207b86e6f2369d1b1c0db614c1098e84772124138141ff81dced12445058164812ec04e0aabb07fe07ff83b19b7a039ba0ffc5c786de803fe80e640762078b03e7c1f7607fa2e5f03b9da2488a0b04bb01380aaf2dbbb45931de8ae4ba138010be3465456d8b0e93bd088fb2e59a1b091b0c4d12b7968c6a4368a1b491b4c8da746c301b101b160d8e038b0373c0dd40dfe06db01228092405ae42d10321d14940a726e4d22f18163ca5ee098c898e54c12ab083ff01e6914145c8d4368a36991b0c0d8b06ff17201f1841001b90e10a10477a23b908b86e720d848d8a46c30362c1bf60e2f2e3ea2b6c5874d12b3bd107fe1efa908080fd8d12c0fcd0c6a43ff03ffc0e6c0738073d01cf81d0e0e8a474581c68b8c2dc586e0ea13842472dbbb438221818181c06c812208363ee1fc3ffc1cded3594505825d809c255796ddda2c9aa95d707d09c25c404368a1b491b4e8d860362036380d840d9a06db0b7f0131ca479020022adede2416c94ece276802d721719aee80bbf0c135c3e16fe5bcb8361236291b1e8d8606c581b200d980db206e701ba01c5e0704047d82adcb85c885b10f705b24635223bd11dc898e445d0247c09200a725476028dd190e84a602e321800eb7c31a91ffe0e73450516ff4b71adbf4426f026fc18f40e76439d37008b81a86c246c3037ec0b582d7e1ffe5c09073fa6baede5cf574962c5bcb44230ae4c163c4faf5d7d06d146d3236181b1610794c850fff056d8b0e90ae40e7f5eaecfc6836601b44a15023be18d48fff2dc6a26d8137e073a6deda1688190e87164717a36181b1606d106fd83628b7968b5f442306bac16ae0e7f43a022c787ababa0a0b608dfb437f237f91b0c06c406c581b081b340da628545bcb8271015d2dddcf77865556eee163f55e63a0c10021ffc32aa0e5d512a0b5d0a8a05a78119058bc209821f541b685042ca8a7941ff81ffc0fff07fb23fbd0ae81d120b648c6a43ff03ff81ffe5b8d42e102e18170e05f20321032181cbe0731075f81d840f100f9b07db83fd90ff80fef43a221968093010fa4386236180d845b9103ccb3e881dcc90a12845a223c0b180b2f1192028281f968bcfa11b346528ee83b99ad043f2e1ffc0fff2dbaa14e09f364f9c43ff03ffc09305066439b01ce01cf4073e073f03a291d160746038d14d65a3ba0e7f45930282e9ae5644cb5fc5b0e6d8096c1db616065a2daf16da50efc0f8b29068f2687ff96d90b6c28eaf2dad8e7e87ff83a58b6b639caa41a51c443a65b5b878583ec8a41a3cba0800db2e6daa21038b1045b034597d8928200216c9b6668a73053d029ec1c9e0756077f01f100fb807e003ca344841f54db3d2bb8a2ca81f5e8a0a05e78498c14fd261609fc0a0f028481ef11ecc8bcf2baa149340f5284480fad58822906961b0ad248b2fb60704786d8694505a6144fa2079381e481e6c0eeb039003a5c0f2858822d81b1ec1178c103d4380a381914160d8606c5837ec1c5e420203cb212287af63e2b0aec023e968b74a6ea69b6c1a0eeccfa21d9d0400420602068a41a1c860ffd6c121ffc0f0eb18d0f17b171078129068f2a82d9217101715483a080085b243ff03ff81ffe09762d1c229cc14f40a7b05c58393c0e520756075783bf80f880f8b07d901f690fb807de43f001f840814081702df017001cfc865a2d1d968f110be512107d536aa5178c5aaf6d6981ef10a0212632d5e5122847d82adcb570894a028c0589d1b0c0dba289122918111c04920595029c9099206e946eba1b100d900dbe037e01c00a5e026ae111e0b2a03eb2538c7d7c2adc10fe8d9a46cda1b101b1c06e9037f037e8b11c3d99140e048a28912631c16543ebeaee28b2a02cc03ebd14fc5a8107b32281c0c2c5a806d48238691c36870e43620362c1b1c06d6037e01b681bac0dff04c7212a90878588e182e8c166d3702fb817f404c644c722558127c5a85026a0f3f85150ef482a1053aa3b835a722d3c21c311c368d8606c5836b80db44403098d0c166d370131931800dae04d984baad228305d182cda6746d9a1b690d880d8b038401ba81bfd5cde098c898e44b50252888ec5a560bb8a2338148c0d8604478371c0e1423bf0249027dd295a75f20a32045a2d25029c90dd286ea43620362c1b8c0da604efa27cc475413e809f008ea44efac86436942adc1c348e1b43620362c1b3406da04c72252a227d645076dc13f8142c55791db73d7503ff03ffcb26659426ccb81cd81cdc07380739039e81cf6073e03a103a1c1d148e8b03a301c68a3ba0e7f6ccd96675b3782dfc2d0ea2f19731410011ffe59f02d0021c311c368d8606c581c041b4c06da099281319131c873c4ea6a25380828094b073ba23bd0e7489fe051502ca80e82848a047d8ef495dac305d182cd9fa46c301ba01bf74bba0e0246b91f8fa36cd0db486c406c5947600e1006ea864b05b245bd167051b0c0701038501c58b3ce51d8b3ad0400470d2386d0d880d8b0368036980db404c644c7212a0129e081e4211023b911d488fb26fd0c6a455b8305d182cbd5f27522fc7d0bf41c9f060522ca81b6686da46530329c0d880d8b05af21bf00dd452c4169705b246d901c30131c85d2182f05b2463521b091b0e8d8a46c7a36180d880d8b036401ba01bf60e0f0386038581c5e0704091c8f8608f640c17460b2727c864a8b7a060523298194e0b5e453921224ae543ffcad0439be1ffe04fe050b14c08737c16c918d487fe2ca822e280c180c1f0308018440c80073403b203b2c1e3407d207df83fdc18f60ffb6cab365d41f9e843105ef82cbc164e0eea43f92282ca56c8508050703dcd86bc3e1aad040eea450b0217c165407f2453f14ad9178c596846c3037ec21a6e82ab2b68501050383e191ee6d95a445b8253809e08dc6436201b48123c23aaa0da5602080086c206e384db440f5638c1dd4d68207e7a10c417bf4a0aa5c0d1dd2c4101ca80f0007c603ac03f380fa80eb207e381e0468ca59140edd0ffe07ff83fc81fe60e5b075d81d780f0c0f0e07cb83ecc1fcc0e865a32964503b8c3ff81ffe05360809b4c240e2c8e2f46c30362c1b640d8a07031648c0ebc0f0e29820e8683ff03ffc0cb40ffa039901d881d8c0f16078b83e7c1f760fea07452d1941dce8a0baabb040043ff03ffc0b1858ca6c70b6419081c0e3f078ba1e381ce4865ab1c507fe07ff963ec1ff60e66076301f781fd40e8a5a3281640773c10010b64865a2c75a29e814f60729075783e2c1f6407e12c7714e047d5563b0163e3b6e142d5dc67aea0fff2c7301d18a3bb23a6b1c4d8e302c80eea850b5122ac41588883ff03ff81ffe07f847f98396c0e5c0ebb03af01e181e1c0f9707d981f681fcc0e865a3281dc5b196901367a1157883f242c7e9b6c3ff8b13e58c529a693ff8797c3ffcb170865a2c5e21ca41d5e0f8b07d9162d473f43ffca41a0e734390d8a183ff03fec0fbd44a2080085b26c50a29cc14f40a7b072781d581dfc07c403ee01f800f28cfa2076da4181aee284fe0507944803de548341e6f6236080087fe07ff03ffc081c0e3f074b01df81e160f0e478ba39c90cb45771427f014c814ce08fba4d5586c290681d30ad2405901d9f51dd29bc03ac80f02346502c8076e823c218d1153c582e450d81438143c0a1f0288039281d4c075403be03bec1f0e0f9607cd01f44b0d8b4652c35a2c9876bd48343c9425d868ca345a076ba282c111e0f8f6c200cac87ae253fe03cf223eca8d4d857195d2305917dc0bfa04473e2285e3048e517b62cac0ede81c05111c13d611052361810e4044002488124817dc0db20b47a18290988aa1345fd02558139689de0a100a0e03dd30249151408c7031212c550aec0d16468ba9b7c196e0cba097881a481ab43354966d05b16beb214e814ec0a77029e02ddc1c9c0eab075703bfc1f1407d807db03ef8100c0b6f2beba25d877668a0b05930223c1f56856e2bfa21420141c07b247bbb5ff908c00a3b024a01890169e53664353235391a9e865e065f819840ce80cf2068d136c012cc27be118e0624058b235291a968cb7065d0335819bc43b8207f32b21eb894ff81e7cd7e4195d2305917dc0bfa2bf402afd0b3ce82a1a5e8cb7069b011002b4c18d1178c0bdb165602a993b7a0692510521100196e0bf20ee6235d98fdd4834793c11e1af0c880b02270227c08a20749075381d701d7c0ec72bc3a25d868ca0e8e45930282c111e0eb359b222118af16168e19590f5c4a7fc0e9a4439023ec18d4891e0447012480922088a09eb01d3916bc8a7244db8145054aaaa1343260272c536e894e0643a326c1514578903a8b5e6d178c0bdb1105217e017e441377b3f0c6a595d24c11182cbd5105f70361817f4065206e381c04a90cc5fd465b825583e63005a141c0751454501891ecfd483474bc10010b64d735424c824e81276071e03bf03c2c0f120f1b05bf01704163c574903bb33e88aede3b3a18d48ab7064b05fc8245023ee91055d990e1c8d8e06ff8418116540784450502f3eba6418a814140bcf2ba9017c4182e8c16573aa301818d4bd7b09318baf99f5e0eef45fb8321d31801c5aa5f811a45bfb070646c5837f820c08b2a03c2229f8a0da14e2a5eb5736450b0217c09888db246d9a1b691b0c06c406c581bf01bfc0e1b083022ca8111e08fb024914a6a9c10c17ab410ece823c35a650808086b021b021b810de0e370725839681cbc0e672b4d225d868ca345a1dd8a2c98141656c74284028381c8e87246b85ab2b038e4c6bd0361236291b1e8d8606c581b200e180e2f03820305d182c8bee05fd0727dff6d5b908d7a0722444783959add28e1b43872362c1b1c06da06f9837fc20c0888e0723228e8136e0400459ba2a28118e062402bb04a10162c8aea623c234fd104c0cba04c5a1a0812ac135a182e8c1645f702fe8111cffb6178c1239444781c111cac86c802b70363c111c0e464200216c515141263031204c75a754088a055322d38103c8a7f043b816f10e4485fe0258026dc431d53c20c68888f19590f5c4a7fc0e564391215b8ad4456a7491ca2f580e0287024447076f41b0c06c40723281391b640e1604db82fb817e404c443052255817f40c0a44d72326cee1c305d182c8bee05fd02a2a9884211859580c1645fd06a651514335448480569a9068720ab40948340f300eeb079703c980e995a3e37da1c6145038790ab41b5a3109fd23da111e1bb14850a1b091b0c0dfb03860464d11f7400ea2828a0ba605040042d8a25d8ac4a849a049b024dc0938074a077d03c280f18346503b322c981416088f03c135921178c123945ed8b2b00e02870446c301b200dd0070c06c78223810e4044003bc359550a100a0e0779a3bd91474565711900eee84db828a8a8ad4ff83b7a1ff1477722fb8092209b70305229c917f4051404d7247744cdd1af41ddc88720220158c10a100a0e0779a3bd914540a8a03120231c13dc8d16468ba3469196e0cba03308e7391a7e0d4f022b1d0799590cae9182c8bee05fd0ca6d19fc8cb703408223873b61de2163c561f2b0c23aa8371a55e20ed90eba07f3877b97ae284fe050b14c043b8423fc68b434652b0722f185958560f1731357883ba557883b951af4abd484fe028402838a698077403b901da11dac876a45150223c1dbc856e031a22a280c4828e449420cd5177a406ac46ada1ab9196e065e065f81ae00d7806a11dd782ba80c5c8588430a31fb99590f5c4111e32ba460b22fb817f455e14505d33f83ba01dc80ed08ede42b702a28a8d4d5cd0b4714bb91b0c0716024902d79168c0491053921450542689cbaaf5047842d9218d118d488460e392213c0d848d8746c52363d1b0c06c406c581b201b6406e80707836bc1c2c0e2f038210c95393e0b7a05c7017480ed28c0a44c5226dc19360ca704ab012e9091408fb05393515d0a2809cb022015645431c05261712acd510d588d5b465b819780cd006720675033f80d7c0cdf035e023e93a6018f2148c557a4423071c91b0e86c40372038580880088e048f08efc0ed289fa44ab013610d028682465b832e80d240d5a19aa0aaa9de1ae6282d921ff81ffc0fff2ab5a2e180e620ff647f7a1d110cb4057428ee94d4c7e5c10010ffc0ffe07ff8f5d4aaba881b03af23b191cdc865a02ba14774a6c43aca1ffc555969b103fba98143ff81ffe5549078701f681d0cd36d429b0404d0e2c8e2f46c30362c1b640d8a0703530483ff03ffcaa6a85360809a19680e2c8e2f478b81f780ff40e8a43f3236181b16529606d9036281c0c527825ed07fe07ff954c40fbd4e021ffe53a329ba94de0aa549de802b90e7f82d9231a91ffe51dd03c083f281cfed36f024c0223c0fc4d3fd1eb88cac8a7fc07a06a2f83d9da8d485762a672231c118c046107bd2e4f0a9dcacac0e392cae9182cd36403612361d1b1e8bee06c301b100d9006e80707838580e0843254e4f82de8171c07aa4605226dc194e0a72428a04869196e0cea067f0251c268c2ed92a08317e0b648c6a4b4704181a99e32ba460b2a529a6c80bee2977236cd111c0d86036201ea909240dc60384026dc16bc921a6192ab88c15fc05a2065b8174809e48c87428a548685e33d7caa4185a38088008720830352d1178c123945ed82f583b7a070143812223844148d86036202fb81b640e1603052131117f40c0a44ab0326d129c31a965748c1645f702fe8a5dc8d860361036fc1b8e0701038501c5826d284920447036cd16bc87aa51df81b1015fc05a202bf026dc1b8c070814c1013c109e48c876192a1244123c09ca428a0326c171c45fd48ce02558a90c8cb703588e5c43e55005a19d40cfe129504d182d8a211859581c725f038df2c657486c24575036180dd00e0f2192a2e380b788c4602a489b7c162c8d4a46a5a32dc19740cd6066f4602aa33ab2b0a6f8caea20c08b3746f921be91b0c0d8e0380836d89b4c272c1454540007bd3073ca8ae8bc621aed43382d9231a965748c1669b2150f938e486c246c3a363d1b0c06c40364037380dd00e0f070b01c10864a9c9f05bd03029194e08fb0a700a728b4714bb9111c0d8606df8371c0e1404e411df82478148c27de0b62bd7b243794ea8a81488722a0bb06fc188c3fa302de2237d0bf004a20455020390a94541d465b833f80d70489909a304784337034f81a9408fa45755366893594ed10d708cb70337034f868b60aea046fa2c590b1488aa02a4b5439be5872ac08e284704575106657f46854a20df849ac58b4231c0c494fba465f1af60a100a0e07b3a3de9118e062429f701e818d7a8bc615df0ff0ca77a53b455f23462a9be828a8a7b03def1be582ba8a7bc88aa04073038d0a940cb7058b233581a969a9a68c5425142382185018560cd6465bc15082d8a1ff8a77ad3d01d779094573028c2b72ef07fe04550e61181c68418065b833580d6443704615827380bd089ee468ba346919740661069f8353dcb64aef824d653b4435c232dc1a7c0aea058b21529cc2411e15ed48c5f46bdb0ddd14be066105a78237d0ce2cfde0d588d5b465b819780d7006bc0e6492188200216c91ffe0a7a053d83e2c1f6407dc02df039f91f548574024c02f7c9d8a84310557a2c9c0de48de647d7a1b101b1607080375037f81c360c1769c121420141c0f6661af07bc9c95c32585efcec58745212603bd14b8214550f6638e486c246c3037de39b43ffc0e84d3701f8f07fe07ff81f411cf68f8e4ef451dd824c077a1a2d41ff81ffc0fff03fc23a190fc88ae78d410b4f023085898717aca654a0c1ff81ffe535c03fd03a2909314d5a1ffe534c0743d35787ff93e88739c1258a67ed1fe58754fa2586507fe07ff03ffc1fec8fef69a6074487ff5305824c015d299fc2639a532131a1ffe05080507039dda4ee1cf21ffc0fff07f7215d0743c16c50c6887fe07ff03ffca6048b7202f902f9817ce05f4039801d800f1207dc03fd23fdc1fdc8e87427101968a6148b26044783f590adc53144284028381edc87c0446381890151453172970adf2c14fc0aea242d0b168978aea9908ac9b7e7ae20a8a0439011000ad28492069b22d79196e059e8faf4fa20f3107fe07ff03fed0cb43fce9f443cbe38e41dba25ed0b26297a2f6fd084832be45e33b5e865b21981196e0661035c0357866a89746111e3c1a7b5eba921ed7af5ec978c2d7917ee2d2e0b648c6a46d90383c131cbf1f42e9038191b160e2f2192a2fdc134e48828fad270a0ffc0fff07fd01cc81ccc0762076303c581e2e0f9f07dd83fa80ff40e8a6894225d868ca0ee7694aa1630a58684fe296434a3c96f41ff80fcc8b27293f07f082448a72850594a58a578bdaf4978a1981753334fe0ffc07e6459381fc1a5488bc6024914a811b0c06c2294482d7908008488044501244103c882604c7274e01b668a72436201bf2895457402bb03e2b1a2dd29e86fd94a5c5af411e1091408fa4455898d446fc253c129c75360922a71e0ffd45120ffc528603f321ff8164c088fa51d07fea51b51fe0fd90508050701ee1a4ee1f061bfc8d8b036d12f6854f010c43f0852780920a36180d84527920c107fe0284028380f70c35e0f834d28080105ee3c830b261614acd510d588d5b46af232dc0cbc0661066b0337c0cc012f168c5040042d9348c50932093a024f01c780e920efb077f81e241e36078e0204820580b82077667d103b39141e0509028603bdd0ef4d24c03c0a2f3c111e19441e0d4fbf35430c6a455b810c0111e0492092182d7d1bf686fe46ff236180d880d8b038881c580e320d9a06df0379810fe89ab45fb8321d0a9c062902ac2302c32a4223ca41a0f37039003cd80f300e9703c903bac1e4e0f2b4e3094505a444cf528f610f2a459351fe82d921ff81ffe51fd42e202e280c18073403b203c680fa40fbf07fb83fed0e8c888f07edb482c1e6ecfa2288ad0898200344881dd4859028ff03f3d08620bdf0982236180d84049226940b5f8505d1da83ff03ffca3820736039c039c81cf4073e073f03a1c1d148e8b038d14711a3b005b045afa6f2416ae049003a0347741cfe8b1e28f02b7f011dca99c45e31c1d87ff839bd14174772153d10761ffe0e7f5ed7aea4960143ffc1bf68dfe46ffa36181b160d8e036101c040db4070e091c8305d7e3e884616fe0f8d81cde8e7f4505c6bc87ff839cd9f45449609240b5f46fda1bf91bfc870046c301b101b1606c8036101c041b3406da06f30375ca31c519728cd344919f440a0b03bb01c801e6c0798074b81e481dd60f27044793c001e568f2a45930f6fd108c12f15d4d299ca8cc2223e8a046f5a8a0c29cc1c9e0756077f01f100fb807e00447944cc3eb410010b64d12228b8a29cc14f40a7b072781d581dfc07c403ee01f801db6888f0505812440fac8a7268ba02ab83b300faa44c722c98178cb00a108c0431235e0faa8200216c90ffc515c424c824e81276071e03a483bec1dfe0789078ba3c6c1d9cb2a6426222f7c14160846235e078182d921ff8111e1c721eb883fe80e640762078b03e7c1f7607fa03f623b9d79ae9d9802622263917760bc602e3217b80fcc8b265339084602188f6bc3f354224767c12641df60eff03c483c190eeccfa2050503b395d608430042311a343c0c1e519f440a0a076dabac108600faa42b702c7a7e0431a9156e53620ffc079a689214406844c1ff89f441e6a10bebac2086049021bfc8d8b06f30223c0facd11807d5210c055742f3c0adc0b1e51c90c6a43ff03ffca20286400320839ac1d960f1a07fda1d19a0c6865a0d9921630165407f2453f02828179e56127aea07fe07ff943d90a6c065a076301f401fd40e8a56f79bb183ff03ffca1c050cb450d8392c1d4e0eaa077d03e280f9c07d0473db439437da1c61428107b182c602cbc16540f8e686807ca87ff839680eb80eba078503e580fb00fe703a1277b9a19a858c059782ca81f8e87ee453f02828179e576a5e7884fe37ad07fe07ff9423c0e6c0e6e039c039e80e7c0e87074523a2c0e345063651fa2a78178c50a64595142a5163c0a0a1ebd84690a16450aa5cc508b605a3016c11bf68d86037b02bac10f46d065b8cb882163d424e156e1c7a087d0fff03a0a29f816340a0a2836c985973f232d919768660465b819780cc206b8035e035797a6436991b160dfe7beb0fff039d226e81414bdae11fe044ca1194f5b8ed50a0a8ecf1bed05051bfe83ff03ffc0ecc0ee743b801db01db60eea076d01dd01dae0e8e03b9038e81d1e0e6f438e01968a0c68574054f128fd178c5068442302c781414506ba0cf05b167d70634893192cd89eae3b7a163cb98a8ed01da21ffe092f024c0e6f863521ff81ffe50580773a3ba80edc8e6f432d015c89bbf1ec20ffc0fff281a01cd80e700e7a039f03a1c1d148e8b03a301c681cfe865a02b902cbc947e9a63266522f180e028d86050501b441bf605b045afa1698a06a8a0f02848b7190e788e7744839b21824808ee83ff077a0a0200ffa07fd83c581f3e0fbb03fd01f9908600b2f0e5b06ec50ffc04fe0507814245b8c87c143dc26b3035cc85b05f0522d180d588d5b57a2a32dc0cbc0616035c01af00c480b1b847d065a28039402d09fc1ae85b8d2eb0421801f181f9f20fe165e0fcf050501132801424996e6423ec5b8c539614e489f209dd07fe07ff03ffc1fdc07f847f903fcc1cb6072e075d81d780f0c0f9703e603ecc0fb40fe6074321dc5125c4fcf429b0404d0e2c8e2f46c30362c141406d106c504284111e07ea67ed01f9115ce6ec6179e4fd742c6323e847722c781ffc1cb6456d815c4119c4fc50fd50ffe27de22b6c15ce057103f221fa9179e0a0a058f28e394720f7f8361236180dd00a4614e50bcf51c711a4465b2a795282d1b39178c0a0a27dba211a3b3c3ff89f6607e44218476787ff02c7824c64b36313309ba5e030692434a232dc197e06ac06bb035cc775e2f6a431825704185491321ffc0fff0234014109f2e849604958e8687ff03ffc1c6c84980e5d3d75023c231a90ffc0ffe07ff93d35100e04040405011f00e348e37038f0392c1c9e0e5a072da39781cbe0732473381cd009c4065a02ba12759178c4f7844259377c39553db114ce053127b993d44395440f50e029f8446c302c9c1bf629c774154f5442c613d680e44cf5b481ea1c051b0c06e80447012441c8c8a7256fe81c915d3e05061c8f49c10e55126327ab13d3c395421de559c100199a28c829ea2072a4fc2103d85930498c966c088f1cad0ffe07ff93cc01fdc0ff2075d81e181f2e0fb3074331b8e79b410010e2c8e2f46c30362c0de20d8a0703071e4207a18bc4dd48ab282c803ff87c0e46df1f05072b6384410010ffc0fff277ca1d701d740f0a078583e580fb00fb207f381fd01fd48feb03fb01d090cb405740271077b91bf686fe46ff237fd1b0c06c406c5836380d84070106ed037980e1c4f0344230212c1f8eb1d6443b840f49e00881e459381119ca8d3bf89e0046bc1f8f1c79081ec8a782c60f6bc1f8e8b2723ce87ee8200216c90ffc0fff275d229cc14f40a7b03ab03bf80f880f8b03ee03ee80fbc87e003f0839f90cb40574027111b8c9dba858c235e03ea9164e479d1f5f4ed607d522c7c9caa47d6259b0223c3eb53b15178c4df807d7a164090c048761ebd8f81c0f788f66638421418137404dc079fb3a403d4c15590de28de646c30362c0e2c0dfe070d816c1840408fb90b1048003ff03ffc9d10849903a483bec1dfe078903c503c5d1e36078e07392f7880cb405742371cea2855b837dc1bf60b4b0b610c1764260c16a4300164092400ef75f038f8440f08c6df1f0501e0590ec470843bd226e809b805060777a3bc90a300522053921ba11bae8d86036401c01f18c1ff81ffe4e64422701d280ea80eae03b001d841d8c8eca0765839b90cb405740271128fd178c05901ebd8d1c47b5c4860243b0f81c1d64875243a831c219994850604dd013700e028e9b67200e9e83ff03ffc9c6e0736039c039e80e7c0e8703a203a291d160746032d11b8c91373952163f1aea1ffe4876073bb38f09c7c8fff2430016407af6073c5f03814188e1089b604dd013709994873a473b21c050a300522526f0fff25590e7f87ff82b6c0ae42c3a67150e7f83ff138a515b61de8561d215d010960ffa03b103c581f3e0fbb03fd02c7e42841ff89bee9013432d01c591c5e8ffa03b103c581f3e0fbb03fd036181b1606f106c51383d0b184e144593924803f841ff80fcc884b05e78b91c96f41ff89c1607e64425cab48200271e49bf4ce0302ac22ac908420542103d07fe05e3016407af634711f0391c21111c04dc0f5d07fe03f82164a490530bc9be805909bdd0c6a43ff01e201e2c8f1a26f08780a69b3379d0c18076403e903efc1fef247e18d487fe26eb21d611d7e07624271134dd0bd44cca4380a1c093f08888f06c301b10164f35260ffc4da826dd137311f6e0ff647e5ad1c59a6e8bc69b6307fe26e1934dc1f7634714330219841abc4d3c9a7f0bc626e027e126df41f509b68d1c60ffc103d07dd936c5a38c1ff81f360f9f43e3213883f09332a9b620fca07e73d7ba6d6cd3f851f01184110c123a09c41f842665217c80ff8f5ee0ffc4da042f903e6c1f6e0ff643fe13561a38c16c50ffc4d8d429d014f01f0e0fb607dda1f519a6e8b2705e303eb92e1015d80245040fd167e08ab15ef0478431a231a90ffc3471432e2198119740661068b835789aba8a1e050f83e7d0f8c84e2269ba2cb8164e4cca42f501c050e048e07658a836180d880d8e03dd2372c1bf60daf037201c480dc2088a0249022380922091e04b982d79538e90d34283031e80c5111020ffc4d5603f323f281f9c4d3745e33d7b863522c9c9a784d3f4271133299a6e870143812223c0bd40d860362037ec0e180e1602490223816bc90d3463d032581814182a0ffc0ffa03fd3d7b83ff02f1876bc4d3703fd3e0a82714d1983ff13445178c4d2f427103fe80ec534ae0ffc4d151daf134741f3e0fbb03fd4729a6908207908008dfe46c583798104e2aca08008dfe46c5837988edd34650fa40fbf07fbc729a51fa3f2d887cccd138f307fe075f81d890ec928fe08f0cc7f427113405113c089f047b81d611d7c0ebf03b2011c199949f8445938f8ac75b411e199e88f8707db03edc1f7e07d4666527e11164e0fae5f1585762515418d199d0860c031d031d80ff80fce666527e11164e07f1655b3e2ea663933900f8c0fca7af94cc926689336108008f9a044502238103c8f4e443b8203957261e7a7af885f2266527e11164e0fdf655b080e83612363d1b0c06c8038601c1021f4103d947f07d207fbbd7ca661b33050fa40ff7995107c607e54ca8a65ba223c08800f8f42a502318111c0f4e4e59a12b0d1c532a10be44a3f481ea1c051c0c8d8606c5837ec1c5e420207efb29303966088e1eb54c9944af0107091120471466b2336d196e066106bb01ae8775e2f6a43182188610c5325891124c95992909ba8da5486f260b3e07046311c5d08e28a5e066b2335d19b48cdb465b832e8197e066106bb033ac19ee06ba090c213050c608c26094907fe07fd01d881f3e0fbb03fd1222498c83d7c5ee401f05911e04c24260a72cc136c09ba052f01eb91e94cc5203dc321bc68268472465b8273cae5d311098a0047142392231c0ffc07c143ff0f81c8e2e9cab04db026e809b8419907a521eb90f708518028337f782d8a335919b6abdb1715832dc0cc20cef06bb01ae809688bb35ed505b143ff012b012bc041c1ee401eb96eb6047143e0a26ec0b788cda6437832fc0f708cf70283074841e9485186fef07fe054f0212c983689be04dd813881ff40762078b03e7c1f7607fa07a521eb9163e46ba17158ae4c5c5d180a0b6287fe25ec21268126c093703a401df01e1e0788078b21e301e34040202dc128fd178c04c14679a33dd0cf88cb7065f81984199e066e034081ad81aec0cda06b9834a868b60b1f023c231a90ffc0fff0239211c5966c1cab046381e0911f48887077b222a81de6af6a5f0f24861242405180283030fc0c880bff25ed829c90dd08d86038b01c655b5c14700a4409b20ef105b16558b2ea50a740a76075583e1c1f6c0fb707df03efc100c0b6a05b79283d178c0b1f02aa21a491a4c86944695232dc19740cbf0330819b819de0d760675833681ae6067c1a2d811c908e2be1b42650eebc5ed4863065d501305130c84f4026e04b484e784a4831a32e8d0c740c76076382c7dedfc16c50c68cb4742f9031dc1d7c0ff705b3816d818dc0c72251fa2f18163e47d6259b03f597be684ca25bf22a3c73661cab0407211e1196c8cbb6390032dc0cbc0d6e035c0337c95d6b45b047d27420617c11e11ffc0554453f12d4039564b5b0407232d90cb88cbb465f232dc1974065e065f833a819e6067806a58355819be06a102d50d16c11f48aea02c4211c9115406241ee321290096884dc130d08c6098332b5508e0852e04950fe8d196e0668067992b5822cc335919b48cb7065f832d819ee080e4e59811207ad411e19660889e044f823dc1d7e0764251fa2f18163e0470466b2336d196e066106bb01aea59ac15b97efc48487bb2bbaf05471086031852c7d178c3d7443562356d1abc8cb7032f0198419ac0cdf033002c7c39561308087e8410e44f411e10c68cab24479823d818de0c73058f92ba2589c26e979c4231c0c4813da1ffc080e465b2197119768660465b832e80cbc06610333033580d240d2f035401ae01aac0cdf034b035789556055a02d512bdd14fc0a7f099ba2a38824416c51ffc0fff02aa2bd04151c043a082532bad172c0c2a02d08ac6862f218c1161ef5be118c0a8f2563229f814fe4acf256aa32dc0cd00cd6067981ae0260c8470452f814b808b2863044e7898687ff034f81a9406aa0575016a82c4c15b845901ca0482421a49188c0cb7069f03528e83c16c52a2095670ab081a490d288cb7065f83368260c8a5f0297018c10984898642e64879865b2f7b639042c99ed84111a35bc2c7ded741ff81ff4076207cf83eec0ff52aaa0adc731e94ee8b1f235d12a2112ee4a58465b8335819d4069206978baed0adc4a9a441d8f704983411e10b62880e465da19810cbc0661066f81a581abc345b02ad011c508e4846120cc8bca094ba407a9506841c041d8dd6c6f96f67a0ffc080e465b232dc19ac0cf304c3213700f5c9cab2300011203f652929163e4a58465b8335819d40cf3069791ae808f085b14261226e80a5c04724983020391976865e066f81a5839564600047d306640ab4090a02420129114fe0b97158d0cb6033701ab068b63d7403ff11f58260e9781171581fb108901eba19e6b45c91310b1f1f038f5d009828cf3467ba32dc197e0cb6033703369e6dc16c51ffe4a0f24eb21268126c0e3b071f01d200e940738424c11ec00f008a0a2516a1630163f286a9436ca28250c87669a2d872ae38cd1af4111e0b2a077721e091e0e89ba02b702a28179e0a7e04bfa55545535286490781d9a1096088f03c1215b8179e04c1433e2198415140d2a155505b147ff814e814ec0a77072701ca01d560eae07c383ed80e7c849823d801f5114140bcf24fd9275d164d27b60b1849ed076d2223c16540fab47d7253890d248694465b832fc1aec0d732ba5047844258223c0aa88fab4349234990d28856e065b832e8197e066e069b01a6019b4345b1822011c911f48484048505608e308eda823c23ffc937a88070435011f00e348e37072f0399c093047b0039532710141449c5458fc9c08e30871c82c60282a4e0415b9938cf7a039151af40e4489ba8ebb063447ff926810c740c76073503b1c1d9406360745a12608f600fce64d4a163076bc0a0a044783f692a1c676a93428504042582c7c76bc088f07ed215ba3ecd20f03ba43ffc913c07360737039e81d0e0e36050503ffc929c073a63db812581ffe498042c612631164e0b2f2490874187ff839fd93080741453f0f57424c63d7b2ab70fff0595039bd1096f6c21ffe1c1d02d822d7d92c20e6f42c8016c91ffe4964649001d0591cc420264542305d182c8e2f442302fd81b163e0707030f8288e2e85c6426e0180873b43ffc1cfe884b7c4b0fff02341253c92aac94305a3039fd5b8c049004772f574108cb8821ffe0741649b039fd14fc3d5d2bb50fff928d0fff04dd124a9124e493b42c6125081cdec93c47ff923a534c722a268b688db046b011b08e643e0a645d0b1b0e83492e07ff92489926a0e6f4d31c8f99a2da337d0cbc0cbb06ad8d1c47c1522261ffe4922649282c9c3a0c3ffc91e20741648d216301ffe49224597c92187ffc9068737b1e7568e286605ebda19841abcf82a092c4904058d83ffc8f3a0e6f6484124291ffe0a0f028481cf11ceeae48449f92385f0543ffc7e29241a1ffe1a63073faf57645e42118163648f5647cad1c5196c8cbb4330232dc0cbc06618f070fff0737afc5111f6b71a1ffe0e7f5f02a465c8d2523690b18049607ff923ac915123a61ffe48e8058f0e7f87ff81642466c1c310e1c8d8606c7037fdf18c1ab11abc8cb70330833cc0cc01aec12fd0fff24662f5747c148e7f459392345108c04969151049607ff922a17c0e1a631cdf0fff24598c7785c90073c574f839dd0a0c48b9245e22a78092c3501245426bac8da439be1ffe0e7f424b2ff287ff82c9c16540e7f4737a4c19ebe43ffc108c48ac459382ca81cfe884b1cdf0fff024b122a05fe439fe85a48dfb46ff237fd1b0c0d8b06c701c041bcc070e823b04981eba823fe424cf8290b20f81e14bc18c219e68cf7465b832fc196c066e066d011c911571c6219e68cf7465b832fc196c0cda4c6d05b1452f814b868b6bfa343372337d196e065e067981ae01ab6098642612317d0b98ba520b628cb603562e7f82c8121bc7af63e072384220390a5c4c160b628634466b2336d196e06610356035d80d743baf0e648bda90c60863c4310124c82c80231c7c0e3e0a238baaf6d310c35297cf4352e18d48ab7060ba3059192c484c45a5b1c8438b4f81c8fac0a8a1eba0aaa8635216c121362d7e8f60482642c61210d0a080b1f8f990478641f223dc1d1c8a0a38c3483c05054805823c31af4111e1bed05050711438c29bfe4479823d81f1e879e43d82211821429caf4361233cd1b0c0cb706fd819b88c4416c50c68c7f42401828288f98c805635e8223c900c8be702fa031dc1fac8f474e30a15b813740b2a07efa2f3c14fc0a8a0a7121a491a548cb70330832d80cf811a4180f04c2a3e4c7a7876b81dca3d3c11e111ee0758475f03a39111e0eb342b70282838c28b2a075b22f3c14fc0a8a26eb047842d8a11a00a0847cc44258223c8fbe889e044f83af81d66847042b70335919b48cb7065f81ab00d283d743981063463e7a31dc1fac856e05e782a288fac2aaa1a5e158a0d248694465b832fc196c066e066d4602a3d3b1af47c3e1e7a0f8c075807e547a7876bb1af40f3c89ba044783e3d8f8007c6421846d1a3dd8711437da2e8244231bfe859502f3c0f92af3829c70dfb46ffa36181b1c070e8d7306c25ef5c74da368ae16038f286c246c3037dc1bf6070c239b0c17a3b8a1c310e1c8d8606c701b081bfe4780444791e6c8304f81c7c14f8ca0b18044c235e91b440914478403d0226e88da888471a38a486919768660465b819780cc20cfe066f835787c1446dd42fc2ce08425c6bb835c01af01abd1b668ef446bd2368841810b1847678ee708460850871e40edc888f0830216323a741da113751d06182e8c1663b3271851654476763a110a185e78b9f11374bdae11f71a6a8e7e088f23ae11af48da2076843b7226e8163c0bcf5fe5084623a9841811bf68d860361071e40edc8b1e648b058c23a3b1d3438f2076e45e7adc886c52363d1b1606c8071781c1234e41da1137447414e3ca2c9c8e721b0a0edc8bcf5ed746e7442311ccd38f286c25c2c036181bee0dfb063522adc11f713620b211cae0d588d5b465b8197819ac0cdf1a2d846ea38b31ae9ef54f81df05431a9156e05b045afa32581696907946c30df7823c232d919768cb7032f0335819be9e724f3423ea77fe11e27af71c220b648c6a636a81e8117ee0bf61f038f8287af64708426e01ea9180e06027aa705b1637a8d16c4c6c8cd6466d2336d196e0cbf0330835d819ee06ba1dd7813095ed49212031822ece10c416c50cdc8671465b8198419e606b806bd813095ed492185dd782ecc244618c28d7a088f236891b6168e286604330835780b203e0a7af704785c9e023e9145d19967c14bd320b2046bb03d0226e87c0e3e0a18ef3231820031139101f14a20ffc0ffe07ff83fb81fde07f847f90396c0e5c0ebb03af01e181f2e0fb30743224ac8d6d1ad610ef11a2163ef6be5d5abe077ae90701038b469c9e6d0400843b446787ff11a781e5eb46503b8a282c8d408a9e05930f6bd108c12f1465b21981196e0661035c03578111e07ea42b733e887ff110743f2425d811151a66182ebf35182d2dc637630a0a07ff11a280ee2adc60dd8a2118214284301f0c01f910fd48b1e02b702f3cd4cc100108f08ffe231081228111e07ea632aa212c108e07e4440731351196c8cbb443b832dc0cbc0f464339033f819be09ba1c9e0d16c11f4c62905171188d1b0c06f6038082bac8cc644e9060ba2fb809a284be7af7040047ff016300b1c08da0c5e23f79121686f242a1016780d8806f802090b06820023ff88c0007e4626a221dc1e8c89ba23149188d1b0c06f6038082bac8c6e858c02c7062f11fbc86f246f3215080d880d8b037c01c201c360c1742090b88c2c24f81c08008ffe230001f9189a8887707a3226e88c52462346c3113a48c50305a8b0717f21ffc0701038b0727c8c0c1eb2080086f189cb0ffe04230223c0fd4848a07ff118000fc89c794361236291b1e8d8606c581b200e180e2f03820305d182c9c9f1f9a81eb11e8c84dc02c80f81c7c142b9319170c778101cb45b260b0b1f1e720f5d15fb414184fd423ec080085b24249117391b0c06e206e5837380dd006f106f90383c0e18103908ee02ac9182e8c164439010480b180bee05df015b0884084910447024780ddc8dde46efa1bc10d880d8b06c701b200dc00e2e070b837280db023bf04b991660282e29ca080085b2463522adc1b7e0dc706ed81c580e32088f04390209c0922091e02a722de8177c05e202f0030590ca80e1a470da1c39190e86c406c5836380df80708070f81c600dcc0de606f981c501bac05a40559216308b3645a00539252f80c940632166d0a67064d218c40c3c8509166d0bee1084029c909fc459442848142859b43ff809c807b644fd8728939be8f7f467f233fd0b320cb7065d01dc50cdc121a466b8211da3141508080085b24635221d808240826024911534182e870c470d2386d0e1c888f06c301b101b160d8e06df8371c1bb606f6038081c580e320dc6037c01bf00dcc0de606eb0153915d6119e055921244123c0bbe02f101780165606540643b15481614864a061b91100539431a927e2064905393110a22f416c9156e453846c3037bc1bee0e0f03860b88c182c8bbe02b6015390ddc86c406f701c0815d605c64585217e85a5416c918d48ddb037b01c580e32088f02a722bac09220bbe02f0030590ca80e1a48e20c8782d9313b18a2c0c17460b22ef809003858047d831a9156e056c0249015391bb68d8606fb837ee26bc10010b648c6a455b81c311c348e1b4387236180d880d8b06c7036fc1b8e0ddb06e301bf00dcc0de606ff821d8104e0412041302ac9165e0b2e059381200111e0492221021244123c0b5e42f10178072a08b4b62202299c0c93110a0800c4e8060bb139c70dd135a2724362c1bcc0827155f0400463522adc10ec08270557a1bc91bcc86c406c581bf01bfc049221990b5e8593848f82ac4100118d48ffe2233a14440a240a2605138392c1d4e0efa07c501f3108fc0f266249b12dd164e43b7040f312e00ab08de646c58386c182c844005fd44aa82108400a24c0305917f404004220112a8103c86c246c301bc423b83e4042b611e8820021058084204460445820fc08403e4047a7a361809b80dc7038508efc13f60f7644ab828e8a2dc10010e18c47c46c301b08cd0410010b648ab7060ba1c311c348e1b46c301b101b1606c206cd036f81bb40de6040f2108410fe85584557a26ad164e05d4150f05b2455b8386988dc386e0e188d86528505b246352b88d0c9005d00384a30e91b161c420d880d8b06ed03798155e85d1150f232488c30ab72230a38690d880d9a1192444f860ba3059111511720b2c0b2b88810400455b820790d848d8a46c7a36181b1606c80366038bc0e083f35047d887f8200216c91114081e43612361d7c300d86036201c307c8086ee2e8f050604e504f1850d213904fdc10010b648ffe055b81d8416f60b7f07f7a43e90930070c470d2386d0e1c888f06c301b101b160d8e03610376c1bb40de606ff84181164e4420040f22a1c08422abe0800880f0413c3968200216c918d48fff04bb02f7c88048b8705f581d8416fe0744487d210c40e188e1b595d236181b160a0e0361036b80db41dae04c5a1080111c12ea8800048087e1040047ff03ffc1d740f0b07f321d09093004310ef72c7591bf68d8603610fccd088c407e1ffc0fff21ca8396c1d76075e03c303c381f2e0fb30743210c412560ffe1a3281dc5141643b04507014201efe87b642c843ca822b0185887a8bfa85dd6396b85150fea176048460023104869848c8cb704f38343dce3c3ff80914088e03d6228e8118e06241600102ad101c8cb704af8335813de8d17465d03378202cb45b57ef06c246c7a36180d9006f1038601c1208eccae9111e32b20b470305911f60400463524c1127ac049104450361814e486c206ed81c0426d28c97040f236dd190e88270364018000de8054e155f040042d923ffc86f0893a049d820580b820e72424c010c413168db246d9a1b691b6e8d8603620362c0d900ddb038b037681bfc0e1b037a10808182c91da636508ff86b70d77435e232e80cbc0d4b035002ba82c5411e181c68cb7035c018b914be3baf4238a35dd1af6b984465d019840a940d4b033882c5d169e23ea118e0616022b4271824b03ffc7e24431e4423010c87c6c843103612361d1b148d8f439b01ce01cf4073e074383a2c0e340e6f46c301b101b1606c80374037ec1c1e070c070b038bc0e080c17460b2727c84043f3503a0a1ce9141605921f014331864b0b4b82d9231a97c64be5b2192a2de818148ca6065382d7914e4848959690c6a455b817f142100c960539224985af43ffc7e343f331f8490b4884f20e7a0745839bd0e82858e031a21ff81ffe4277613c81cd80e70073e074381c680e808741611e90b5518540c27209b90ba875de42f5046fad16d19bc86714aec232e80cc205e846a5835ee176c18d10ffc0cd65f15a32dc0bd08d4a06bb015240c788b4e162f0634445582bc823380b1646a5a1a9924d68cba032f0d7ed19bc0d77033a0235c7308882e0838a18f1169e0520091d4281615b90932164c2c9c7c628d86037881c30182e8c164e4e2aa82101422ac81c68cb7035c018b914be3baf4238a35dd1af6b984420c832e80cc20d4b033882c5d169e41c60b62863443ff03ffc0c480c46031081cf1141c2941210101d0508ac08ab073bb0a0d196e06b2035c01af8850486714aec2198418ae05e845c7835ec0c78c297459f01450647c16c50c688c6a43ff03ffc775e063c431821910167c05e845c78321d191e8a470517829c90e7486ea44a5108a833701228838c3ffc84e2425143a0a18900e788a0e14a0c2029f8aa283a13943ffc1cdec1625f8aa27980a11046e0b6286345d7790945188c0621212fa32dc0cdc06ac06bb0d16c0b78863c446fa1500167c257619af05b1431a21ff819ac0d46046fad16d7f46867142f4219840b920d7b092c0afba1260237d14be345b55f2062e866b2336d196e066106bb01aea11f411e111f4921a4338a32dc0cc206b806bd8eebc31743ffc117c41d3211b3048d0a103f1582410fff1eed1049d82c4bf15039e2a504118c420203a0b086484383558211084869196e0664066b01ae00c5c8a5f83a90586057d215f10a800b3e826f0c2a0613904de109422adab1c16c50c6886ac06bb016f1184c18f20b62863447ff907f9196e06ac06bb01b00775e420203a0a30a8184e05bc431e22fee0edc31a9164e05b048538b5f87ff8199019ac06b2035c107dc68b707520b62863443ff03ffc19bc8cdf4338a32e80cbc066106a581b040d400d7b1dd78bda90b9005e842a48175883b6063c461382ba80e8285884593816985afc3ffc19360b4e0328a1470147e241f1ced042608e509cb20919049d82c48478431a21184118c419920d2231180c4241bf20dea28ac0a2c08fa431e219c50cc235ee18560614826f047842d8a18d183548cb7033701a100d580d76047d2271c0b78bbaf031e213a917de05a00344a7188647c3ffc0cc80d0f02752271d084ce4d6832c4197430b105f41a1e06b80275218b9138ebbaf4ed88d0b823c222a880d5058e0bfc11e10c6887fe052b8292c14560516047d219b919bc8671465b832e80cc206b2035c01b041af6062e57b5218f1185629180bd1416c20bb232dc0d080d7604e38eebc09d494f30c5d05b1468781ae013ac84ea4317231790b9409c74655c14a8615818508294415044e3832dc19d40d0f04a304e88515415f87ff839bd82483b5a118c412d209aa30ac0c28413720a8232dc19ac080e5cc2032ed08e4865e066fb45b82d8a18d11a7c0d4a0356035da09e416c50c688d0a4685a1a191a1c8cba032f032fc0cc20d4b035e01ab80d44063c42de22ba8169c05490b1105b1496e8634890d8343c820c89d6458782c3809441337101d121a465b8343c738e89c75cc2393587ff81d011ef68a0e7e2b0fff04f31047c118e39be68ca411b7e2b0c174e4e0c169c2c102a00ecc0e8e03b901c701db40774076b83b790ed48edf476b2185816360624205e81da11454410544650e4a8407421c808f0c0f64527814a01476062e435c235c9196e0cba03370339811f488ae736540db4457102d881c68cb7067f01ae00c5c8a5e1dd7a35dd1af48cba065f8345c0cfc04f64264013984cdc11e1196c066e06a50203911f4854a05a78b1782d8b0329196e0cb6068b01ab01aec09ef5dd7818b91ae48cba034402759094405bc4259080e82d8a1ff81a1e06b2035c0275918bc862e42510eebd0bd08d7742ec397291920305d182cc02b46c301c040e2cfcd681568cb7035c018b9775e8d77435e232e80cbc0d17065dc0a9865b034582cd8203a806e9060519201630111c40921fdf1027c8005024e08f0886e072f0399c0e448e47439221cb1145408c7022b0eb1dcb55015e043c11e10c68850e050f0287c0f9287b043dd2e25008ac08c771ab3fb0203c83ddc1ebe87be479da28a87f188456030b0eeb87c563fa31dd208df8463811e180a807e847d701e891ed48f574312028a81474405f44551018d6f9ab984420c027bd1a2e848a065d0337847d4f5ec101c854a04afbf4ea02d0aef811be8a5f15e0345b9cc0a24a88018df360b62863445f3c00482d8b013914ec0f3e43d92fb41fa3411e1807c07a65fc6218901474404344558e61108303cee66fd39b11f9b2237d08303f5319ad04561fc6218907f86b9b11fac21061f9b431a9182e8c1645f702fe880568d86200da16300b608b5f464b38958200216c91b6406f108ee02abd23d08826021082ef81316854e44d9812e90de086c80db10701038b0727c7e6a3fed800905b142d9218d118d486ac06bb016f10c788b8e0322187e824a0d16d58000cde465d0345c101c841813df3fbe2000aff8c75b4fff97faebffb0f7507c903f883f7dfd0411e10c68bfd7450f0287c1f0e0f9a03e88e250724c08c703120317921fe13da08f0886b021b021b80e448e4743922391914540a3a72070478444f0227c08a00e9a43a723a7d0ea28a3a0312028a80c2ce3520b6287fe1fe5a231c7f92bb5e1fd022d9c0b6c0f6e42f421159d77c1f000f84fe82118e06241fe183db81ee43f6f7ee50456030b0fe8c18bcbd6e11bf05b1449b012701e0e8778477723bcd1dec88c7022b028a8147409ea5c6939c79daf01fc568200f7243e12f8ac08ac08c711bf2bdb1fd1811c911be846273090a5f1a2daaf903184fdbc7f1807e847d701e891ed487be5f03828a8118e06241be58f7bc15d43f8f093586be458b4df21125408aa73033f8307afa3ced08ac061605150e4d47c2009c709d508c703120e6c408e28cd6466da32dc0cc20684068b035d80d743baf03172e6950c2c0a3a0f4d05b15f19229d9fa3416c57ece8a76040303eb91eeebb460463bf469cc221058105e0419020c020b87e9cbf525f9ca189073623f581ce521e99136efa8a08ac08df5d812335914960cb7349107a243df23d5d136efa8e7e8c07be47aba18901474126b058b2aee84f7c11e12bb03e2b1a2d8237d11560456047d21ed1592c8b4f0312049ac58bc3d7d1e768a2a775d08c7736b05b24c400c6a8200216c91bf686fe46ff237fd1b0c06c406c5836381bb6070106ed037980e1c0c17460b27271164e11da23d705b2426322639646805d20b8d04fe07ff8fc507e2a0a0b1cdf385873910b2f0e0ebee587ff8aedc7c303e361f4a8fc1d111e0a0b0737a2cbc383afb9e1ffe3ec64386238691c36888f06c301b101b160736039c039e80e7c0e87074581c680e828dba0380836681b7c0dda037e036980db40de61f73839bd0b1c3ee41f198fa5839d42858165e19c011dd040042d922adc7db4081e454d02abd150e85d40210098b87ff8e611105e3ece04c7214207d98be33073ba1ce914540456760504005f2f85b287ff814201cee95d81f1581159d74c3ffc7ab63d5f460ba3059111e073a46c302fe8180c0604039b01ce01cf4073e074383a2c0e34074146d901bc41cec8b1b04db8fa6c1cdebe965f4f2f9d973088a0e041781060105c073c4312028e813de84d8490f068c8200220791534f90218d48a1605978aa8d192c16c27d28f8ca164ef7d61ffe3e5a5f370f57d182e8c1646c3030180c080db20378839d97cec8a0e028401cf11cee88c70312028e87bde080e44af827bd1a2c8d17465b832e819ac0cde68c504004635226395546882b064b02abd15ae2d7a080085b247ff81c311c368d8606c581c047c6206da06f301d057c043e5b04c7212a0105605c642a60aaf87ffbe438200216c91ffe0ab7040f22a687c808d861eafaf8c41c348e1b43a0a1b101b163e0206ed01b681bcc0aaf4543a1750131c8a0e1b95a231c39e416c9156e06ec037881c30155e8558460ba1744164e2a1e0800885e042b081e9f18be019ebdbe2e8593816c12f762d7e2bb0345b131b2335919b68cb70330835d80d74574a1ffe0e7f5eaebdae87a72110010e4e40e67461e4a0f008eeb59d18eee8793a1f5167463cfa0d848d8a46c7a36181b1606c80386346399aa3dae8687a1a21196e0cba03370335dc93c16c50bc805e60b79375b4463107c87ff839fd7be8bdae145ce5ae18d48ab7047d82d5c112c0b5e426482d2d146c0c9604d5a252c43dc2d5c5afced79eba4f6b91e8e879844dd3195865b2b001196e0cd639570d860e19048a047daf3d84dd2ff283ff03ff81ffe07f842710e8683ff03ffc1e2e84e21ce507fe07ff838d909c4399a592cf70e19ac8cda466da32dc197e06610356035d80d2806ba1dd7815510c608c5f453f833b80cf8f6b608c42bdb08e30cf315eaa26e826141e450a0c1e4268b699ed7b0d05b1431a2f6bd18340c1b1a080f6dd178cd68a18bc86b8435d232dc0cc20cb6066d930785e7bdae9ebc0f6a9ebe416c50c68bd650b7905b145478231825e0b75b1be5829fc14fc05bc45750311825082c5a08f085b147ff8f5b07b0c1306466b233695c560cb7065f81988199e0d4a034a0155114fe0a7e02de22ba812bc2f68420f22468222416c50a5c345b4337232dc19e6069202612155112bc6a02101c8cb656702b090a874cdb166a888c66eb70438080105b145e502f382de437ed656037fa14be11c619b686610d75056e0e63815b8351cabf6434a27588e3b418801766063c4261213050c2897520e0207162a370fff05e78e7382d9231a9182e8c1645fb82fd8180c06010643aaa802e343ff878e23cbe44230f34c79e29c72595d2cac80d848d8a46c7a2fb8182c8d8606c581b2017f40db206e701ba01bf60e2f03820546c393e3d2007f70396c1d7607b643d62cd5114160bcb05930d0e81ab4b3915bada3d19197408bf020e01068136e1d5c4341028fc26c411e10b648c6a447d8512816be8b5e42c601678192c0c8745250180014e485c64a7022fd8129e098a44ab011007a023d004435821bc1cbc0e5659aa215b80d5890980ac50a0b66c93cf24505823180b6286345e79a17d01fac856e0545015a5083cbbec0d39375b66a90a0b67710e9703cc01c81e73c337919be8cba032f0345c1a1609c613d50a0b05930cd510d588d5b46af232dc0cbc0661066b0337c0cc0345b260f081e4433ab6c03614124409240a72546b8b5f827f0f2d108f08508164b23db81d3e0e4705930cd516eb686ac46ada357908c00cb7032f0198419ac0cdf03302c01823c2f2a8795e84fe1e5a21420592c8f6e074f8391de12c11e11d2e079803900f09c3c84f21c725e0e9703cc0f2a43c841329e35c3c794648043c043b81100182c888e05fd03c7d14160b2619aa21ab11ab48d5b46af232dc1974065e0330833580d040cdf067d8198068b6098f0978811c5101c8416020e0a6dd0a3826ca111e392d1e35821c81d340f4703910282c164c335443562356d1abc8cb7032f0198419ac0cdf03300d16c25e2130666a705b2463522fac0f328f6f428432ba823c2f16d10d6086e0390239781c8e8508195d22fb817960bc719aa2814c0d5891c109a10ffe1e230f0b11d2e8ebb474fa1420111e0eb3450582c9866a8887202b70cd910d588551054f832dc240c0d2f678b05b1431a22f9817ce05f405f502d9c111e0fd6450582c9810e4044002b70f0cc67708a9f1c502423c2b4c15180ad28d36465b833a819fc39ff09a104785df701e41782c84fe028301e4566a88b2603562356d1abc8cb7032f0198419ac0cdf03300d16c25e204715364345d823c2ea4814160bcb19aa22c980d588d5b46af232dc0cbc0661066b033a819fc0cdf067d81af00cc03bfd04a38749510e608fa4e3b080e831a231a917dc0bf2060ba18f10e18870e464d836181b1c071606eb0321d0a34767a75240a0b77d7065e198f047845e582f1c66a88b2603562356d1abcb75b465b819780cc20cfe066f833ec0cc0080e4231022fc40a62c96047d2cae910e60bee3a4b063459aa218580d588d5b465b819780d7006be035e0eebc0c5c8621031e22cf9b4942f2c178e205304390d1940ed4b354428401ab11ab6b2ba465b8197817dc0cfe067d9d258793ad19476d41c8168ca1c722d8c18d2775684561dd23b02823c216c50c68bb5a443702fa87746882f73093b8a44558ee2d196e0cea067f0e7fc77188cde466fa19c10ce28cba032f032fc0cc2068206ad819f81af604c844db8ededdb2ccdf823c4dd2823c4ede011be8cd6466ba32dc19740cfa034081ab01aec0ceb067f81321136e3b66431a22fc83968ed92149e052e1a2da19b919bc8cdf4338232dc1974065e065f833a819fc068206ad819f80990bb641cff821c8268c16c5171e05bc42eb01760088013620b62863442dd018e9ad14ec4508d4046904178ed0c76a487205d4bbb3d9da3aea5c1e4e04610978a32d919768cb7032f019c819beec7e730885b143ff03ffdd33416c50ffc0fff1d9d8ecf474cce612101439a10e550478453f015487652880a0435821bc0e408e5e046381c9166a88a0e03562cae9196e0bee069785619d8d232dc0ce40d461d8e020391976865e066f8118408f088fa5c9e39b282d8a14f1616416c5196c06840978a14f0118e09c7161626409ce3c16c5754084561d81aeae90a780e4e1616235191a8e8cb7065d019b819aeeba6758e05b143ff0ebbc0c2c3ae8465b819b80d08345b046fa335d197406881ce3a2759138e85ca1d6e217602f441ac91ace8cb7065f819b819b4345b11bf05b143ff033581a1e06b2035c0237d13ac8a5f02e5018b9175c17a20b6287fe066b2335d19b48cdb465b832e8197e0661068b01a201ace06ba030b027590b9405e845d7027bd0a5018ba1ffe040103952109973288616066521890197e0cda06b98237d14be18ba754c8e5e19aa218580d588d5a4357232dc19740cbf066b0343c0d700d1703430237d09d48a5f05278e6944e3c4bc5196cac00465b8125019ac237e74d83a7d5d4b81e600e400f27752506604330835799aa4ea410a1007b207b70391c66a8919725e3168e195d2cac817dc0c16443901100727e8bfa0487829c90a3804da1c8181ea01c8c0f5a05e58cfc0978c3d9d1e5485080b470cae965640bee060b221c80880393f45fd0146414e4851c026d0e40c3d5416c50ffc0fff054f0e991100c0b6a05b7b9989d230e9500f30072003c82e9710a0c3a500f233a555cd88e6d511be8419066b232ddcf2ce7f83c8ce7210a102c9647238e6c40c4839b5446fa106019ac8cb7034203458138c27ba08f0863444558235c746eb9c842840b2591edc0e4703120e611105c0418020cba2b823c218d10f30072003c82e611105c0418020c8e8380f2286241d0aa32e819bc0d0a06bb823e9138c0a3b04f7234590d188d1a465b819780cc206b8033a0353c091c8b1642d402bc89ba4345c1a960d7204f7a2c590a500af20c5d04784283021c86e96e82609242d7a19d40cfe1cff8134113368bee04db8305d1e3e852272a139e60b6305b15cc2220b8083004191cf2a32dc19ac0cea067f0237d149e052e1a2da337919740682026b03c7d0a443950060ba2fb8099c85ca128f066e06a501ab01aec345b046fa335d19740ce6043939da84db89ae823c216c50c68b8ec5cd902e3c17e408fa42de218f1175c05a8162f0cd6067f0237d0a5c266e0800b9c61e7504917287061609d52324043b810f0182e8c16440f213480d848d8a46c7a36181b1606c8036f037381c5e0704397939b1046fa486c66b42cfc485c297c149e345b43372337919be8cb7065d019780d700d170685818900c5c84f6430b09c684178e674118e3994730905b143ff03ffc16d605b80213217a1199686610d6904784435810d80e40872445070e50d6564392f595d214700a440c1645f70391917f4e40e24360fff0332042682d8a237d19ac8cd7465b832e872e2868802e5017204eb417a1149e345b42ec033792fc827be0b628d3e06a501ab00b788aea6f3d087372a70478431a221ac0e408a0e028401c911c8e861604638189008ac0470466b2336d70dc8cb7033082fc81aec06ba031e232a8317424a81156e4ea23b447a218d48e1a438721b101b1c06fc06eb037fc14e4849205af245ac0c9846560862168e05392243c27ac04920248b43b823c221cc80d42cfc08e4890b466ba32e867341a111a168cb7032f0335819bee49e0e408722595d25a381354767a0c688cb64b658cbb9a2d8472823c218d118d4850e050f0287c0a200e4a03be031bc0f928a0b1c8022318118e07ba5c7d81e4908620a0e14a08cac86574968e060b22fb817f4088e0439011001e9cb90303cf22fdc1354b98e136e112e48ee899f9c4eae30c71b838fa442381799c5ec1e49656432ba460b22fb817f4087202200e3980f60b3f103cf2e3b11974e3a20b628cff1c502172826841a08225cdf9608ac04ea4687a1a21196e0cba03408335c11be852e6fcd38d103c921420141c07b043dd211580c4804ea427b243f8687c211c12f604be0407232d90cb88cb7065d0343c1a2e04e904f501ec10a0c1eea0b6285c81c5c2e2500f2488470407219810cc20d5e02f2104882d8a18580f60b8b242f20211c8ccc16c50ffc079259590cae9182c8bee05fd021c867e2044003cf2e2811974068206b3017a10bb0e21619d60cff04a384d082d8ae12d175c05d602ec0e1f97126b89470b30ca6232b0508210305e4030b01e490f60b2ba45f7021c867e2044003cf2e21119ac8cb70340826c9bf2c11c508e0852e05790267d23bede7a70c605e403c92cae917dc08721c3301ec167e2079e5c37011c514be052e0317249384cfc335d19b68cba0330833fc0d74099f452f062e822b011c138e813aa0bc807924284028380f6087ba422b013d908e09d111a2d05e40f250c6a45938dd9d0b44351a4e3ca1b091b148d8606c5837ec1c5e107716bf05b15c1b011c519ac8cd7465b832e80d580cff082422e3c0b9405c81bf201ec10bcc07924284021c867e204d00f3d05b143ff0297c0a5c37f602de21ab11ab48d5b46af232dc1974065e03308335819e60cfe0697834ec0d640d6a035c033180d040d4b034b0198008e085e8422b01ec1101cb80a1c0722bc815e6057a062b0db8523382c5a0c5c862403dd21419c02c1ff817e688721c01a25e84cdcdff512f40440020f213580a940f4e42240f8f8267025f90f3c84ac028c03d390a44dc060b628b8f02e5017206fc28cb703408df900f6085e603c92142065640c1645fd01100135e088e1e9d04560274a71d0238433f81a1e06b80267013a40f3c87b04635218b90bcc062403c92b2580f7484310e9e2cae952820a4705fb8c879bad8dd25be4c34f96eb21a826ea8047842d8ade7408e28cd6466ba19b119b68cb7065d019780cc20cb60337034ac1a7c0d4a06bb01a600d520d7e034f01ae811f48aea1bcf016f10b920b8f1bd2816256da6863447ff0de802d0c18d1169e05a81b70a18f1191c0c8a6f0137820b6305b1452f8295868b6866e466f2337d0ce08671465b832e80cbc0cbf0330834bc1a7606a8035c01af81a960cbb0350034b81af60aea1bc0016f1175c0baf162d05b1463523ff80b920b8f02e40dd850b3c05a143220dd9d164e05e60317218900f2c87be42188283865642941136103059190e8ca616bd05b046fda36180d8407010e3cb518831a2db85191e063c45a706be42c4c1ab11ab68cb7032f0335819be345b08e3047842d8a1268126c0b6b02dc0d88808e28cd6465b819b99bf416c50ffc37285b95a1268126c049c05b5816e06c440471466b2335d19b48cb7065d032fc1a2c0688067b8359c0bd0897e4527014a813d40ef6428303bcd08ac13a20b6286345b9235fb82d8a18d16c9ab6801b6122d980b920b8f02e40dc0008e28470452f8295868b68aef03372337919be86704338a32dc1974065e065f819841a5e0d3b035f0352c19760d2e06bd8db4c6dc28c8f031e22d380c422c5e204829ca08f08634466b2335d0cd88cb7065d01978196c066e067381a401a560d4a06bb01b000d300d7e034f0d16c11f4b6cc1b6eadb78101cb6e1422081239149605280290218f83ff03ff81ffedb3a6b9818d20c688b175b69a2cf80c7885200247220dc152e8acf3bc307fe07ff03ffc101c854a056f0156855fc18d10ffc0ffe07ff82d3c0b500ade02ad018f1167c2afe08f085b1431a21ff81ffc0fff1b4fa2bb815e4057802382335919ae866c465b832e80cbc066e0695835280d580d76034c01a7811f485bc45d702ebc162e8b4f02d402b780ab4063c46458abf82d8ada4408e28a5f1a2da19b919be8cb7032f01ae01ab605bc45d7062e85f90c8f823c216c519ac8cb7065b019880cdc0d4a0356023e90b788bae02ec02ebc162e891a020f080e823c216c50ffc0fff024d024d816d605b81b11011c519ac8cd7466d2336d196e0cba065f819840cdc0ce70695835d8199c069806b5833dc1ace06ba047d217a112fc89ba052f0293808743659031722c2c0880123a0c6887fe05770309c0af0063c45f9816a0158c8ac74247215982ad411e10b62863443ff0d7ed09340936024e0100816d605b81b11011c519ac8cda466da32dc197e06610337034580d200d4a06bb033dc1ace06ba047d217a112fc8a5e0527027a81decb624462b0309c162c858a431e216a454bcd8690c4218ba0ffc052e1a2da19b9196e0cf30359025f82f4418d10ffc0cd6466ba3369196e0cba065f835d81a8e0d7e067b8359c0c7885e8459f025f90af889ba02950137008ac0eee4647a1de11de6851805f701488182ea7bc14e5047842d8a18d16b948bae1aeea335919ae8cb7065d032d80cdc0ce706a501ab01aec0d471a2d823e90b7885c902e402bd9167c080e431e21940193e048e441b858982d8a18d108e2b45b43372337d0ce28cb7032f019841a8c0d5b06bd816f10b9205c8057b22cf80c4218f20b62b5b80238a297c68b6866e466f2337d196e0cba032f01ae01a960d5b058b22ebc0b7885c80c5d047842d8a18d119ac8cd7465b832e80cdc0d4a0356035d81a8e08fa458b21629175e05a802de218f10b9205c8059f0af6823c216c50c6887fe07ff03ffc16ec060c060d0306c0c1c0c1e063b0399c1cd40eca078d83e980fc00feb03fe016d016dc0636031c03fe91fe48e8b432d0126009c405741a3483f3968e08a0b1a080d3cc6a388b2703f8ad5786ac235275ab1811c519ac8cdb465b819840cdc06810348035280d6c06ba047d22c5964fe8b4f048d829786a142a5e08f088c66a5108ab059f8d4e02394d55d105e04691a9522cfc0af8921b1a8d047843ff0d4ec6a6ab543465b81ac80bd0884704072197119768cba032f01a441a960cdf058b223e9169e2a5e08f0866e03480352811f48b1645a78106454bc22ac167e08df42be2335d1974351e0ffc35275a95016291a948d4b465b832e80d64065c1a3885e8823c220bc08c2406a08f0b520047d219b9196e0cd61a7b04718e55a118419ac92100b1535010e3c87e1020c0840042d9237ed1bfc8dff4447836181b160d8e06ed837980e1c18bc48f50c1683ff02318162c854a041b820ec1fb48bff026c30a48361236291b0c0d8b0374037ec0e180e2f05afa305d2894305a19be865e065da635823c21ff81ffc0fff1a602335919ae866c466d2336d196e0cba032f032fc0cc20cb60337033380d100d1f034c01aa41ad6069e06b381ae80bd0b27f5a41814a014ae080e5a0681f090a0c0f724274a13a9127e0456045502fcc08740541047d21684158e8ac6456f215981596c8f20ffc34a8079b217a10a100a0e0359235991ace8f7243e1232dc19740cbf0337034580d100d731a312c9fd0a500a57027b211a42754d20c08e4847143ff03ff81ffe08c703e1214181ee4b413422b022a8196e06660687834781a5e0d3b0354035a80d70054102d08c9fd14ae04e9449f82fcc08741c66456322b7915940acb0463049d44074211c12f604be0407232d90cb88cb7065d0343c0d700d17193fa14a014ae09eb027481f090a0c3dca108e203a0ee88b2f1a3286fb4388a8f3642810f729a3201dd168ca0bcf1e6d085f2ab50a0b68ab0e2f596b04785a2d811c908e288aa023008fa8aab0bca823c4285c65642c9a0e390726d31a42f3c1e6cb4101a1983dc90a1032ba45f70d0f119ac8cd7466da32dc19740661067d033ac19fe06ba04a3818b914ae087219f8874947a5cd0d8983ca954539431a93a788bf706538c8784390cfc467ec3d2e684a3417454f84bc5196c865c465b832e81a1e33ff46a5828a809d48469162d0478466b2335d19b68cb7065d019840cdc0688035d018b914ae04ea4455337e823c211c91154130661530cb603370cfe8407411e10928092a68050cd6466da32dc0cc20cb6068b01ae8101c862e4231014a027b4297c11f4abe464ff0cea068781ae0128c32d80c5d04784e3b011c9115423ea196cb3f0465b8295c0d70c9fe092274f2196c8cbb465b8197819d40cfe067d8251ce92ccf9567c433e31e570ffe03f52cd5104fccd5067bcb3dc504f8e5783ff0827c3f64196867b2a09f1fb733d7504f875a99e38cf3d0b648c6a45c302e1c0c840c865cc533cd504f87d699e5a827c78345a383776209f03f4ae62850709745717ccac865748c1645f702fe808800ac7456b216780b4c0b5e46fda4df46ff416c50c6887fe07ff03ffc66c8339145f3817d018ee07fa47f723a1d1fac8f4742ba013880adc33a219b481e61179ec8f608f088730407232d90cb88cbb465b832e80cbc0cd6069b8337c11f484940238a1230122c15aa08f0863443ff03ffc66fa8c7607fd23a2d1e9684e2195f22f3c64a2b34f4439820391976865e066f8122847d41ff81ffe336d456d815b81f1e07a143a021fb109c4336c19b78cda4647ac9460abc2f59101d336b483e3354883e0cc6d9b4425d99a9cc9480b628aab592b1a80823c216c5113c089f075f03b1c1d66847042b70335919b48cb7065f81ab00d281cc048ff05b199a783d2c1e8e324d0f4305b1431a2ca8917cc0bee05f9017e06614893e02d8a18d10ffc0ffe07ff8cc7518360c1e073503b281e3607e007fd23fc91d16865a02ba0caf9178c0c17595d21c311c368a0e06c30362c0f8486c2036d071c8101c898b465b2197112ac0cb7065d01ae01a2e327f429409eb998b8cc6964983e3e0b62880e596a119883ff03ff81ffe0adb02b70395c1fb607ea43e401fa40eb40fd707c7b2fb83ff03ff81ffe325b1975a2b6c0adc0e5707ed81fa90f9007e903ad03f5c1fb40740478301f580fd8865a19798cae9178cba22141c0f7b4407216c50cc0a505433082f1ca01416c50c68880e465b21981196e0661068781ae01abc32ca596ba142065a805bc460d0307864fe8f72452b84e982d8acb4c0b788bc7657f07fe07ff039a81d940f1b03f003fe91fe4865a658f0fff07458c92c3a0416c50ffc32bf45e302f1c0b788ffa42ba32ba9225a16c50c688c1a060d921d860ba1c311c368d8606c581b080db41c7225ed070c470da36181b1606c2038081b6838e44da60ffc0fff071b215d0733410010b64893a049d898a993d877500b628634594ba2fa83b9a04d04295099e86c583628e39416c5101c8cb6465da1981196e065e0330819a019ac0cfe06af81ae019f606bc06af0749514ae3066453f0c9fc646c05bc45e3af4c82d8a18d118340c1b0c5d047842d8ac97511e6092a193a22d9d931416c564e085b464c50a8a154f04784407232d919768cb7032f033580d7006be1930a1af008e48bcb04852f52890d8335819d4047244550947992ca3e680fa2324d1f1f121b023c23359854c16c5101c8aaa45d918bb890d86928795a3a5c0f300f3602b7020390b6286604e63a1984178e0bcb28050ed703b901dd01d1c0ede4767a2f3c1414b0521374c6c238ec8494045f83359091c8cb719cf0bcb06150b9a82d922eec177e305a08f0b2261796216c50cdc8cdf465b8197819e60cbb06adae81823c221cc145c092a0238a11c9121408ab18fd2c86119e68cb7065b263583620dc682d8a18d109849cef020e02039196c865c465da32f957260cb7065d01978197e0cfe033c0352c19f606bc0350812d109900aea02a482ecc133e858845f902d3831e4c7d80984841c174f080e83ff03ff81ffe0cf3433d233d9196e0cba032f034ac1a3e0698034f0156815bc056242fc011e110e6092a023922428115605410ac105b1466b23369196e0cbf065b01ab019eeba06080085b2463523ffc156e0eba03fa023f818fc074247e3a77b91bf686fe46ff237fd1b0c06c406c5836380d840ddb0380836680e100de60387071e4207a2e4b460ba21fd0bf8880f041382de8155e856c0a9d047842d8ac2690ac83195440581018113c089f047b83af81d8e0470466b2336919b68cb7065f819840d580cf7034a01ae809849d2102de22ecd7ddc11e10b62b13e429d029d814ee0b7707c383ed81f7c080605b502dbc0aa8869246932349d0d288d2a465b832e80cbc0cbf0330819b819de0681035b035d819fe069806b781a3819b40d73033e01309130c9caf18b3a2658132e0ac64e55823e91254c11608f087fe18ac8c51110e604cc047d21250629c047145ff8245808c00917628b0478431a22fc81334063c58a7023e9125404724455830bcd91411e10c6884940290011c50a608460048b03278135e12d208f0899f452b028b808e2846111f5047842d8ac2c46254849a049b81df0130c8cf3433d233dd196e0cba065f819b819fe0cda1796221cc145c266e61960478431a2c41d0a1c0f9a0479823d85e702ebb58888155114fe0a7e055d02aec61a8afde065b81309196c066e03560203912bc412a621c04c24e90b0c68679a19e9196e0cba15aca33fc0bf0422e0b62863457b5a2f9816ce0c6e187cac31809848cf3465b832d80cdc30a3101d30d4465b832d80cdc080e58702335d19b48cdb465d032fc0cc20cff06b7833dc0d2806ba0e5782aa90aa88abb053f0267d185e0a570c6104784e3b023e910e60a2e04950267d08e28cff420e032e80cf4130a0cd00cd6067f01a4815548554455d829f860cc267e08f085b1431a2144017d4bdae08f085b1431a217681076107c0407216f120900cb6465da2f9817d40cb7032f0335819fc0cdf0e55823e910e6bc0a0b62863447ff82dd818340c1b0745a4dad854472ac80d432d8101cb09b0e59811207af411e11074083b0261233dd197e0cda0e3b308389280cf782d8a18d1610285ba05bb031d81d8e0fda42b7011e115140aaa434921a511a548cb7065f81984196c066e066d019f05e5c203a11f4892a08e305b158038c17460c48cf3433d233dd0cf88cb7065d032fc0cc20cb60334833fc19b40d2a1831a15b85cfc8aab424d024dc14fc3066026722af84cdc295814540a2e5f790782602f05b14261272bc3a420936607f047842d8a14e814ec0a7707c383ead0aa8856e0349234990d288cb7065d032fc0cdc0d36034c03368608808fa4439824a80ac0890a08e50478424a011c5122c048c0ad105b1431a2c05d0adc2e82516402f9817ce05f405f5031b8603c883b0407232d919768cb7032f019a019ac0cfe034901aa019be0aab453f0c08910e62f2920bf0ffe180aa267d145c168615548692465b832d81a6c080e441b056987c783f59755416c50c6885da041d8203920f80cb642de232dc17cc05f407eb234bc0adc158a08f085b1440581018113c089f075f03acd08e0856e066b23369196e0cbf0356033dc0d2804c24e9082aa90bb416f208f087fe07ff8bdad10d6086e038d238dc0e3c0e4b0727839680e6484010479011e85f50884b17db2fd485450aaa833d233dd19740cbf0334833fc19b4099f452b028a97de416c524c62fb202de22a38188c05544555229f815742fbb46b9235cd0d748cba065f819840cd20cff067b8336c133e9caf052b011642394bda918be8d764655832dd7b3417e009401d214a89099e83562356d196e065e067f01ae00d781218451782fc84cfc1c7138c28b2a0396229f824c614e217cc8bdbd0d588d5b465b819780d7006bc2ba50a8e0623015512508084617c4235cd197e0cf717c5825fd095c072445079bb1849f8391d0a126ec61ffc121217b52317d18bc8d7646bba1af10a500a57030b032dc1974065e067f019a81a2e0d5606858266d0b5409c6025e02c5d13d6232e0b6285bc42fc01280ee0cbce1797c18d12d8c317e118c0a8f0b1305b14679835b80d701caf0e90813090b7885da05d98155118bc8a7e185f0cb6465da32dc0cbc06b8035f01af059c0921842fc028bc184c0cab191f05b1431a262ed2b82063c432701881757c1ff81ffe07414e3087f082d8a15512ac20a8e57172dc3592907fe07ff83fa938c21d0a0b6286924695232dc0cc20cb60356019f02348ba065e02bb260984841c5e571cab11f50471424a2f1c822c9c8a823c2bc6d19e68cf7465b832fc196c066e066d0203939561306449508fa823c216c53a4204c242de22578151c0bb30e54020390aa88cb6465da29f815740abb065b819784dbe8cfe066f833ec08c204c8047d228b84cfcbbad0d588d5b46af232dc0cbc06610679833f80d700cfb035e01980243091a4051782fc8101c95104e5982aec0990267e0b62aee0435c235cd2ace8cb7065f829fc0aa00cb6067bae8082d8abb442348080e4a88229fc0b78895e06230130918be8cf34655832dc1aec48620b62ae9e5670254390aa00b66025003098ec9c16c55d7c8cb6567025439196e0b66053f81280184c06b83b2711a4040722a3c555416c510960aab4555229fc56b28cb70679813090bb4083b2333091e26e505bc4615063097498baa85b8e1e860ffc0ffe07ff826e85d0407ea43a021fb1093004e2032d2e85973d063482d8a32d90cc098bb465b8198419e60d5e0e9081309176616f21ffc2e8e44dd0ba0858741faa0ffc0ffe07ff83d190e7485741e95048a047d8b89554141001087004405cfb2e580b631d2102612449c2de472804074b9ec58281e861374b9e239128c6b5c7b2e75173a2b0503eb4b05078343ffc5cb82e6e03a0239d90adc93e20ffc0ffe172d8b0501fb607ea43f623d595c902e6015ad0ede8eca0a728245023ed64a47065165407e84931ae2484472e5a960a075a87ff8b0503a0415b8398e080e4e5021a491a548cb7033081ab00cf81d210261225782de443e80b648ab723432dfb39df056e0e638afd9351c8494034a22039197e08bf066d047182d8a72bd39128cf3467ba6ccd19540cb7065f830ac0d580d7302de2188062fcb0087bdc19b9196e0cf34cc30cd6466d232dc197e0cb6067ba66196e1ade6853f29ce82d9231a9156e47f25be02e15424903ffc0a020a0a039e239cd148c2dfc4b5e15ca820023ffc5bcc8b570248857291b0c06c2044b039d95bf80e73426e057450820140116fe81cf1119c2dff45950a6b83a0c2d7d268a11da5bf673365b9c10020c688cf3467ba32dc197e06ac06bb035cc39d6063c431118a58248adcc83ff03ffc2026865a0717a3a291dce8d8b06c510a1863521ff8156e2dc856e8a24985ba490a14361236181bee0dfb038602d7d16bc8b2a05a5a18f823261d7b0fd90fff5b9f0fff16e60b71c3a0410a410b6207a214286c246c301248ae543b790adc6a66141e0509050b1abe87ff811a0594e2daf16d6213f85b640740444703d595b6e2c2e1e5729ad07bda14180f6898c753ef088f15f7abd286c306ca83ff03ffc0cb4b2a25954849207ff8b61514cc0534093ea138809bc04e1028201d011ceca9ad039e2100118d48ab7041f02478086886ca46cb2365d1b0c06c406c58574553888dc6037e037f808200411027922d7d16bc864902bf0b4b87ff812445b02a0a90e890400463523ffc0880083e048f0b42d111e0896073b2b57c1ce6843442820a6b40d948d9646cba1cf11b0c06c406c581c58538887080375037f81c360a7245af219300a300c8746032b1295db82d795ab48d860505ad3f8200216c918d48ab706ed837a81bd60701038b05745156c123902088546d1c36870e46c5836380db40dd604c5229c90c980c87460302b690bc42a6e080085b2463522adc0d940db20374037dc1c1e070c0433229c90822064c05a5a15d85a36860106030321d1c5e8d8b0703048e40b8c898a45c70255859c0080e4547823185442841e49092540c33143ffc182cab12491ca261c0a3007024703a39dd0d880d8e15e501b900dc2073c427209f682d9231a91ffe0ab703a0222381eacacd846c3036c81b9c06e806fb837ec0e180a7245af219301696857605058498c59be9c725656036291b1e8c1646c581b201c5e07040643a53811936060002e322e38129e098a44ab0a884101ca8dd0b630f2b54fa0203953b229e703d0a14603da4100118d486c206d70371c0e2c07190e39020791e568410020881410535a0f7b54e22b2f0190e851a053921ba51bae86c40364037180e0004f243248b5e8635231e853a0097304fd2a750187e75ce0e08546e18d48ab70374037dc0e180a7245a5a325c60bc71c9204c48e60ffc0fff096f0e8a823c215b8398e1fae434921a51196e0cbf03370336811f4892a050593078361236180e1810fa38df0a0e02840f5f863521ff81ffe0ab7163d23fd90c7c0744432d015d009c410fa5054a38690e1c84920362036380df80dff05afa2d7916968b2a07732282d60143ffc576a84fe0535014d8585a8adb161d2b1a557ec2c3245070b1ad0ae82c290e7907fe161487c183ff03ffc58c42c32450b03b9d0ae839be0c6887fe1627215d01dce8a0f028481f050f709a9848d2221284a0a901e4635832ac0c2824c8028b016810cbc18d11ffe0e6f4507814240e788e774d4c24691196ca5054c9ea32dc18d60cab030a093200a2c0a7f0c91a19783ff03ffc586a0e8a456f874083ff015d00ae01fb20ffc0fff0739a15d03cd4b0096034afd5610c29f808ac061615f5056e1611232d9327aa505465b830990abca44031a4498c58262c17160c22858141c0ede476b215b94724af70767c25d857b80ede42b728e387ff8b0080e80ac060795a212c57d60f7b428301ed153ce18c714faa9f88284028380f68abca1ef7056e413f26c811f50478465b232ed196e065e066b0337c11f4892a045508df82b7280382b20223c57a4897615ef2212c1ffe126315f181cf157b606240463811c531760a5f15e01d108a81866e87ff814181ceea9e70c63aa8d87ff839bd0a12711a19b69d6b4330832a80c4406ba18bf0cea067981290260c3ffc1ce68a160284028381cde8e77439e211e153ce0624046384bc4577c26c80238a23e914be066e4a818c5f866da75ad0cc206ba24250aea468ba32e869fc37ed55c637fe0ffc0fff14ce0aa081d148740432d02d5c15be2ba04505049f41ce6aba60b228e6f87ff81400140c073c473ba2919573c3ffc56a689b60533049f509bc09bf073b21ce956d28d86038b01c655c5416c5196c8660465b8198419e60d5e0e54074842de416c51ffe2b7115bc039bd280229ce453f8110053a8080e465b21981196e0661067983578395016f224c60fff048f0a73914fc07414595260288d2231a92a1c98bb4322030fc190e8c0643ed0fff06fd82d7d08802b5f4425846911cde8b2a0ae8074187ff8ad681cde8b2a15aa87418931a9d982d8a32d80d581900101d0a7e0a00a9ce87ff8ac801cde96450739a12440b648fff055b857291b0c0dae06e38376c1bd40deb038081c440e2c0ab6044b039d909b82b37056d2112815368bba2c7505b2463521804180c05c64643a19100880044a048f025cc56528598090ca82a87ff818a02a1c09fa040721cf112b608ca051d1a368234012441ffe0ab715652ab9c1ce6884b1587236180d9806e805392146043f416c9182c860a45cda1088200231a91ffe0ab706ed837a81bd60701038b01c64156c0896073b2a6b00e7895d144078abed0a34abae18d48a724375237591bae8d8b06c701b201be60714038701c0029d00b5f45af2a6bc190e8c0614e802a6c56d4ab7814e486e846eb236181b1c0701038b01c38b20414680a302ad346c30383c0e182aa34603030590c148bdb42110701038b048e42a368e1b46c5857450db4094e131d0c6a47ff839dd553c0e735557236180e020716091c8546d1c348e1b438721b101b160d8e06e781b681bac0dff02632263914e48b5e4326028dd51b291be18d48dce0374037ec0e180a7245af21930146eaaa346032a9f86352321d2a0298951c5f09aa0c150c6a47ff82adc12ec084b1545a36180dd00df706fd829c916bc864c05a5a15d824c629e714fa8225873b410011ffe0896073b2a6b00e7895d14407824794e24a690533a865a02ba0138837620492031a231a9111e0ede550183cad27ac168e022001244123c088a0447021c814e48f56428a0a9555426aa4444e5814680a3012f14643a1e85196c8cbb464d826dc196e065e150ca33a819fc06bc06c3094a8c5f4a94054188d8606fd8a71c5af42adc0a3429bc46c301c0426d28db3436d21b101b1606fc06ff13b98200216c518d485761509aa6dd0a340518045d82098190e8c9b150ca36181b7e0dc7038084da524720db3436d2751d0d880d8b05c7018701b8c0e1b0278230591394865204fd2255853aa8ffe0547823182684841e42d52331d0cbc355e4a9ca258493182a3841548aba25e12a0c46c3037381bf6130445af28cbced7c1c0426d2923906d9a1b690d880d8b06e78386ca704212c5398857614fda1490148c0f5654d60f7b94f101ed153ee088e1ead126314f3820391ffc0a8f0e59a544119e68cf7453f832dc197e13424355035cc242416aa196c950e465b832ac0c28572e0880088a04470a6dd1eac84dc0a00821dc0f4285b154e7229fc53a828dd101d0a8f0e59a12b0118c68e2189e060043ed05b14ab0a9ca83f4229f8aed4544039501d2123330c6a437406ef4869c16c91b5c0dbf06e38139013ec89f742f089738374037ec14e48b5e428d10d3820022adc103c86c246c301b300dd025d210ff05a2166f0a7e2bb3084b0e66a33cd19ee8cb7065f832d80cdc0cda3a210a0a0505849f4533a857412928223c76f41ff896f41ff81ffe056402b70a3541d14a97b45378404d0e2c8e2f46c30362c0da20db206c503818530aa986549a8282c51d23b9e0ffca60e0ffc298014c0a8ea84a71d398ebda8e983ff028280a02079a499287c1823c218d118d487fe148b2a4e852728a5b02948282824fa079a42808281c141607c143dc23b9d148c29410595074f00fe08f4a54a3029f815140a724a71214680d248d264643a32dc19740c9b0337035d80cd20ce60675833fc1a8e0d7e031e223e9167c0bf20e8f9d3084c721319129e094e205906e84e9c23618129c06c23a7307164717a36181b160db206c503818992ca4d40ffc1d7b52230a7246c306e882d8a18d10ffc0a5b02930282824fa079a548a22e3814160ee7459501fc114fc14e2434921a51196e0cbf0356035d80d800d7302de2311818b68c27031e22fec169c19460924290c52271dbd448507fe148688280773ca3ad18d61d743f5d089a376307fe04db049f51376280303d723b9d520289ff03e0a2339478416c50ffc0a8a1478222f8119c07c14a0088cc129c48660453f829f80cc226df46af031282de423b91b4c889b06c5a64293e48c6a92359d82904f8ee783ff023b9119c07c142808498d30a416c5151412630919a5e0514fe06604c5da1984188c500a129c094b146f070043640dd7863523ffc156e065a13102a1bd136c0a66093ea138809bc0e7653d68a00c1cdea87614438a2e91b0c06d106fb837ec1c4c08ef42d72319d0c92a0e208008c6a455b81b080e020716144f8321d3a06a8a44713a1c511c5686c406c581b200df80dfe036a016b911dca80511df0fff06332319d0c4c0c36511505b2544d0319d511e06180b8d0fff038a238ad1b1606c806ff01b500b5c88ee42d10233944543ffc18cc8c674627018640e78874144ffa87887ff8124011dc86d1436a236180d90107947158319d0c340619073ba1d050a040a7e0a0094e28607848650e028d860368837ec338223ba08008c6a47ff82adc4d8027990739a9eb450060e6f5428248650e02870446c301b200da206e806fb837ec1b1e08ee4477a1240123e046602d7229c9103c864c022e0b4b936b8a129123e27ba447724b3038b4a0dc50888d8606e381c040e2c9fc218d48ab7036881ba01bee0dfb0713023bd14e485ae4633a19280b022d2e18d48ab71415236180dd00df706fd8389814e485ae4633a1928186c2d2e0b648c6a455b81b080e020716140b8319d0c300c3602e80321d39a48e1a438721b101b1c06fc06ffa0018200231a9156e0e27438a238ad0d880d8b036401bf00dd40dfe036a029c90b5c88ee4477a193008cc1ccb16970478442581410398e1a8e4349234990d288d2a465b832e8197e06610337033ac0d300cda033e099a447d411e10b648fff02e329f401cde884b02820731c351c8692469321a511a548cb7065d032fc0cc2066e067581a6019b4067c047d29b204cd8892a039e2149008e2897206271d31863529ee83a060c8753e2a1c511b1606ea06ff029c90c9816ba0b648c6a46332319d0bbc064a0324029c90c128dd646c7070e86352247c149408ee4643a36990da88d8b0364037f81c5605ae43248c67823c23ffc0b28059803a0a39bd15140a7e042581410154c8692434a232dc197e066e066d023e9125408ab08e5047847ff82f784e2c0e6f53c1a16500e828a8a053f02a990d248694465b832fc196c066e066d04bc411f4892a1363880e82d9231a94eb28e26438a238a91b0c0d8b06c701b080e02070a0375037f81c360db604c7213194ece05ae53b4017193a9a8bbf04a581825192c74663ae21002080085b24635216b0124c107945392325c0c128bbf02e3230290950096b103d0c6a46332319d4e8285ac049309d284e328db2436d236181b161079437501928539431a90e028e0646c30362c0dd00e2f053921928643c16c918d4a72a46c3036c80dd00dfb070781c30131ca71942d722e9c1c0c864906c5838bc190e8a4a0329029c93ade21080c130c6a455b81c040e2c271946d9a1b690d880d8b037e037f80b5c86490643a2d2d14940c3639cd05b244c729c10263416c90b3026d71377236180d84070113812369d0da88d8e0364036d81c56098e42632319918ce85e105d385c68200231a9156e08ee4477a247c08cc081e422e01050131c8db3436d21b101b1606fc0375037f814e494d80b5d05b2463521b441b640dfb070f0389811de898e42d72319d0b020ba703248276c61f41971197c8cba065f8352c0d42741e4a2408ce11dd0c6a42480249811dc86d146d321b511b0c0d8b0364041e50dd40e2b053921928633c1400e85c3ffc0b2807414463022ac46f437ed265437fa0ae81bb1131a022384d200ecf532a23c7d14b40a8a1164011e10b6286345328053890d248d26434a232dc19740cbf065b019880cdc0d3e06a5035d80d300cda0978823e9101c8442046302379083c890a0242022ac09620ac74575016f117de0b1642c4a327c31e411e14cc08692469321a511a548cb7065d032fc0cc20cb60337033e80d0206ac067581a6019b4067c08d2023e94cd8852c0293014100ed2880e42d8a12b0088404c0426b21361131e85fe025005bc823c299840ed2892a0238a11c91154090a024202039083898a23966203a0b6285b24c5788b20101c9cc744258538914fe0a7e02de2992876fc3b3d4c8222c80a71216c50b648a7f053f016f10f2c8bab02ca07e10243205c6461b0319d247a1c521bfc2d7e08f08692434a232dc197e0cb603370336825e208fa4495011c5118c203a17bc13d60982236180e021369436d236d91b160d8e070d838a8a74416c5098484c144dd0129114fe0b97158f052e08e30fff1283896444bc2240b493183ffc4c00127d0739a98100e788a8a0a712189015548a7e0af384a10101ca43a4417832ac162c8c5f457521ae1196e34fa119c251248fb08ee49a28b5f823c216c51ffe18af0407232d9197686604c5da32dc0cbc0661061f833f80d700cdf067d835784ba208fa439e22918119c247d5271226fc0e748a2e0439874950940748a0b62857402710974029ca25d34931862bc4590080e4c5da5389188c6a0213741292413e3b3e0a3029ca39d6941608008c6a455b825d827ac13d10b47011000922091e024902238111408720539214504a9c8d860361036fc1b8e0701038504da5103c923906d9a1b6910ee0826020901b101b160dc606e781bf01bfc0e1b05af2418129c08c1642cf019301696857e04e582fe8477e0c8742782326c139489e604fd2255840d4209f03b421da54ae889b70f9c1e96852d814980a520fff05050281c0a020a0b093e895290c882574039e239cd1cdea5120467023b911d48b2a1285a11500e828d26453f02cf8184e0cba06a38afb8635215d04a4a0ed64767a1da9148c13d60b470321d14e485ac022002478111c0872028c01da14a9c8d8606e381c040e141369491c81b691b160dfe070d82d79182c859e05fd08efc13f48956103507ce0f7e41b3026089d9805eda20a831a231a94a488574129283b591d9e876a452304f5810e4168e0539214680a300c8743b42326c0c788d7646bd232dc197e0cea067f019f83a4a893e12952361826088bdb43b5070109b4a48e43a8e8b8e128f13d129cb063447ff81cf11ce68e6f4467094484a168692465b88fec1aec06c0073b218f10c420b4e05ff06518368a369d1b0c0d8e036101c041b6c58921ffe08ee45950538c3a0c2fb80922940a0c688cbb4ebf98bb87ff88cc849ee89b6093ca1378141424c8073b25548398e8cc20b62863447ff892e41ce68a0a12370932031728c3f126b81cf149c4247d1254239bd0bf0248a4349232dc459091360da28da646c30362c0d9c0dbf06e381c580e3206ea12690a72831a21888351a863c4e6e91a48200231a913f489f742722146808400c8750fb2301c44bc16c50c688bef0645832ac0c6086b846b9a32dc197e0cb6035601a5023481ca90b790fff122d2132848f224a845038140414160e77439e239bd119c08ee4eb902ca80e828a7e2c43063447ff891b848fa0e6f524ca322c1956063046b9a4871197e0546021201a50555416c50c6887fe124521a491a4c8694465b832e8197e0d7606b5835cc0c78a47e17e7248742a301090555416c50c68921c0407232ed0cbc06bc1225a18f1172c6c8a1ffe08ee45950554c3a0c1b451b4e8d8606c701c041b6c123904c721319129604a63a9b0fff045f091a9205c1518407418d11ffe08ce039e22a2824c606240553262ec25080b16453f090e915d48c8b09b58d3e87ff81ce917e405f811c428fc947f6242a122083ffc4884073c51ec23f386bb072c82de416c50c68880e483e075cd197685bc432f01880ebec64f521d41b451b4c8d8606c581c041c3612390c13063445450498c0c480aa64942029f8101c936e446502d38162c863c457521af10cbc1a821ffe0bfa03030301c4820241f039e264f4101c8546046524078635225a8098c8db2436d236181b160dbf06e381c580dd409f64643a29c90a3413921ffe08be120501cf1119c209f1cdf193d04072151824c60624055322aa925080b16453f01570105c0aea42b4a423c69fc3ffc140e05010505839dd0e788e6f4eb901124b0d43ffc47a68bdb091ca1c050e088d86036401b441b6406e806c7829c947b28a0702808282c1cee873c4737a23383ae408ea48160276826248f59151423902b430400440f21058ad0c10011ffe23ba46c301b381b8e070a048f0225d082c0420026321b691b160e1b0304a8efc13f4073c4280a3bb82d9231a90ca405de1815193d101d05b247ff836c81b9c06e8038602639098c8a724304a2efc473023ab039e214051d1c100118d4902c44b70253c103c8a3751c88d8782d8a3ffc0e78a39c420b041f0399475ce0800881e425d275846c3c16c918d484a804a701719146e8702463d120987ff8498c29c4933a053f039bd0e828b2a269f040047ff88d4446cc8d86036101c0424720c17470d2386d0e1c86c406c5836381b9e06da06eb037fc131c9325053921cf10a02193d0b4c231a9129c080e451ba15180c980b5e42d3136e831a23ffc0e18060a460ba48e517ac070243620385818148c9b02d6018f12b940d764737a32dc14160692105522588200216c909240449119f848e4182e870c470da36181b1606c2036d02079131c84c64254012d82e3431a90e028e0646c30362c0dd00dfb0386038bc14e48b5e430521930e4ec15d009c48cba28026a3a465010020800a2fb444708c90182ea325491ca1c11111472c629ca8c7e0800870c46c301b081114407e0800a2be048f0222810ee081e43612361d0d8c8d860362036380dd00e0b06d781b900dc20a7242f8a25cc0a300b8e0272027d8460a9d7046010ecf476b2282824c6193d2f030a0b04072731d327a084b0f23088e02d8a8a3829ca22ae515f08b951b0c0e0b0386017c50c14844005c702fe8459005bc454588b8545a4862005d9a26982d921c040b8c8b8e45b907684767a2fc814140c46317305b15164016f115160c46116901da11d9e8bf2050518b9850588b2931760bf2097883c790f389cb5155518bb0c569f39835623579196e0661034901980101c98af02a307ce4767c16c918d48bb702ee018290e18870e4249036181b1c0716038c837581bfe21f649bc0a728200216c918d48ab7060ba1c311c34870e4249036180d880d8e036101c040e2c06fc0705037581bfe1d39453922d7916be8826041381930190e8b4b464d815f844b08baa2a05097609e881100450e0c17498224df470dc48e517ac1dbd0380a1c091b0c06c406d901c301c2c04c443052255817f40c0a464da269823c218d1143c051003cf23d39136485f804db81a05196e0cea067f0251c4cdc18d144b08a8b0f98a32dc0d240aa64555215700ad28d37465d019701aee12f1031e22fc83b4416c50c689ef345f9017e096dc18d10f8c0fce03b721e810f548a0b05f9017e0136e063c50c7035d9196e0d6e035c030bc318431a90ffc0ffe07fd01cc80ec40f1607cf81f401f760fea07fb01fe1111e07ec5110077a03c8287e64fc221c051c0c8b2706c30362c0dd00dfb07178404c09220492053922d790c98434e153c056e10ff816c90c5421fb46c301c040e2c071902e322edc0bb80bbb026221b690db88d8b036481ba81bfc0e0e3fff05b143ff03ff84054849a10ed01f401fd40ff603fc222690f9c404d0cb2071646c3016c91b640e0b026222eec2f8431a9190e90790ca905b2463522adc11f61ee402e321c051c0c9f8446c30362c0dd00df706fd8382c1c5e101302488124814e48b5e432602d2d0b280b270be10bd605ef885144294040042d8a31a9090008fb0aad0853d0cb4218b0395077ac3c828fca03ea01f180eb00fce03b72223c27ac088e0380a1c11141607e243d5236180d90044004450124409240db206e701ba01bf60e0f03860363c103c8a72426222d7910ee05141084025580b3c064c03d021829190e8a3744db82fe8193609cb10c70865d0b98205344a3a483d035c18d10c6086b846b9232dc19740d7606bf0323c31e418d10a500cab3b89040042d8a31a9409c214242b7082a42472888f0380a1c111dbc8eb307eb03f681f560f8f06c301b201416088a0248812481b640dce0374037ec1c1e070c06c78207914e484c445af221dc42100956032601829146e8bfa04e58855840a68a7f02e604bc1151e080e465b25439196e0cab2b9705b145b302a38188c094745db2758c67543ff81cb607e450a12223ce5343ff815b60574072d885083f243ff81fcc85743f15040042d8a31a91ffc048002408122811f620d607f703fbc1fe40ebb07d9876e90e028702470321c111b0c06c406c581b201b640dce03740383c0e180daf070b038bc1b1e04c4480982558111e07ea5082a2d981516089a044701eb11114049102ff0207914e4887710840182918148c7a0f95a28dd196e09cb06750947863522adc192e17f211340400423c216c51ffc155a044701dc50f5888720220022281416081e425d221dc13cc0f4644db883850a8c0424055521a490d288cb7065f819b80d580cda080b216f112540a7f023922428923c16c52438107c0407216f1196c8a7f02e6032dc0c6085283bc104004635215d00cb4155a1054082a42472888f0380a1c111d660fd607ed03eac1f1e0ede46c301b2010e4088a02488124814160dce0374037ec1b1e081e453922d7910ee059e0326028dd1396126310550814d14fe0ac74555a34bd31f84bc6151c8272111e3f5e0ac8209942f903afc1f360fb703fe03b9914160a8a09318768915548c460c5d92f18200211e118d48ab7091ca1c050e088d860364021c8111404910249036c81b9c06e806fd8383c0e180d8f040f229c916bc84c4443b816780c9809560bf1828dd0bf809cb030522fe840d488f7074723af81d8e0a0b05450498c29c48a7f04a3a814d400033aa40ac8a7f04a3a33a919d68676465b832e80cbc0cb6069301a64101c856242a302acc155492f103ba07cad029c491d158e85463bab05b142de2251d0d588cb719d50400423c23ff810d6086e04378396d1cbe0574032d048e5111c088f0380a1c111c8c8e5646c301b20111404910249015b80dd00dfb06c78207914e48b5e443b814500b3c072242b1226dc3b8c267e0800847843ff03ff84008886b0437021bc1cb68e5f0399248e517be0574032d01c050e08872a4447836180d900e564374037ec1b1e088a0248812480adc081e453922d7910ee051402cf01c890ac49dc609a11e80454f02268ffa42d2c2d7432dcf95c31a90ffc04910249029c90ca80c87428d019300f709da80b5d08720feaa18a8fd64100118d48ab70380a38190e088d8606c581b201b6406e806fb837ec1c5e0d8f02622404c08401060440f221d809220492053922d790c980b4b42ca1fac820023ff81d76078607d983f983b74955a0380a38190e08888e044781dc51b0c0d8b036401eb10fd486e807178363c0adc088a02488404c103c8a72443b814501e8c89b70268a33f919fe8cb7065d032d81a4c12f10c57080e820021ff83f141f8b42f903afc0f100f9b07db83fd92ab4065a087d23b990e188e1b4505836181b1606c2036d01311111e042007eba20790adc087703d2222381eb689b705451f0684471f7d83ff03fa93b68865a0380a5f9cef741c051c0c8d8606c5837ec1c5e101320c1040042d8a16c918d48ab7024001204091408fb09e887b900b8c87014381238191b0c06c406c5836c80dd00dfb07058383c0e180daf07178223c098885f0480981100084004910249025580974902c453922d7910ee05140326016780bf817e3030522fe83e421f45449b81de11ddc84d044db833f9210e26ba3e289f38074d01e780ed087a1450582a2824c60c460af3815b825e22aaa3e521f30465b81a043e620f5644db84d885459f2b867f01ae009a28a5e02961f228358831185db41498149c05280268a33fd19740d7206230c5f82d8a18d10be80bea075f02d9c1fac8f4742682483c0adc0cfe4843056982d8a18d13e0a8c760763816d00ee88fda47af23d2d241e0a0b02b7026dc2674764608f086344f6807bf10a20079e47a7226c923ba13423de69ef54296026dc1eac874e0ed807698f77a4704268c3a680ed087a145059db082d8a1a040d5804d802de23d590e9c0769453f82a2814164bc20b648c6a45db81770177604c446d921b691b0c0d8b038b01c640dd40dfe08098124409240a7245af21950e0d411e10b64863443ff028780a380a4b0293029383d7405c6491c81770177607ae4262228e81b6487c146c30371c123c27ea080085b2463522adc0e0287024703236180d880d8b06d901ba01bf60e0b070781c301b5e0e2f04478131120260420024902558177604ba453922d790be089e603260321d0bf80c9b030522fe83d1e8cb7067f013441d3407684ed807a182d8a18d119f40681068d81ab01aec052142de218f1135c8a7f06130263d394a764e0800847842d8a18d118d49de54ef4077ac3c828701470321c111b0c0d8b0364036c80dd00dfb07178363c0988901304390110008401bbb0ef70207920c0887704470124409241e3c453922d79143c0a4b0293029380a50064c0869a321d164e0c9b03c003f280fa80fce03d02788009a28cfe467fa32dc197406ac06bb035c80b78863c4613063082d921ff80b8c923905eb87e6863521ff8156e07014830236181b6406e8070781c300988849102490255814e48b5e428a0193021a685fc059381f990f4087aa4305226dc09a28bfa23bd040042d8a16c918d485b605b702dbc17560b6602e321c051c0c870446c30362c0d900db20374037ec1c5e0d8f02622404c08400956040f221dc3bdc088f0830212440924088e053922d790a28064c0869a2c9c0eb007a043d521f89136e04d142ff04670188c0cfe4eb18bb686352167016742d7a0ffc0ff645ef8fcb83ff015d015cc1f9a0ffc0ffe03fc22f7c3f2432a8328c1a481a5e0aa64407215850cb88ace065d019e00d04096709b1121b1a5f0478431a214380a200ea603cf21341243633fa0b62853a053b029dc154c907f0ad1069a43308680826c218f135ce1a0a0b6285bc4edb230a8e52c76b11b0c06c23b5d07fe07ff03fbc24721fe20b629d8b0b7907fe03fa048e47f54197835e415b8ed14168851bc1001104c4dbe0d9806e8047d87660ed0c1ff80be08a070ebd82eac1dce9d703b0f0400441307674092229ca080090134717a362c1b144dbe08008ab704130269843fc291c643c18c119567626101c8cb64a87232dc145e0cfe09a315c10615018d125ae6c8e0b6292630a712203914fe46623af09d74431118ad8311019780d7818f209d823aa0ffc0b2a0aa987f0855522a9925e28a7f327b1cf70c6918bb101d08ce2c1904a825110a8a26751d6044d3836180e1818260c688cd6466da32dc0cc206ac06bb01ae8e78432dc358c32fc66d41b106d7c269c129606094ea69647831a21ab11ab68cb7032f033a819fc0cdf067d81af0128e1016431e221cc17e47496080085b2436101c04103c84b80b8d05b2455b836c91b6686da46c301b101b16070103840386ce944146012941d3814e5136f080106e84375236181b1606c2036d071c84c7422f84fd4168010e60c8f461381160128e090b429704d182fe017190c00182609a284d044db84c8862305bc84dd012804c3411e117de0c2e0923a2bed090822be156e0e27438a21b101b160708070d817f0304c32dc66b411e110961d0b047d21180e3ac24a808e28462101d08aa08e50aea162d08ef447721170e67416c90e02187d02d921c040e32121902e32736c189608ee42480654834921a51196e0cbf0356035d81ae61ceb0c7909ba04c321309094063fe0b628cab062fa18c1188e488e0b648701038c841e40b8c860006258654850d21424d5f41af10cbc32ee0b6486d1436a236180d9007010715817191896319a18d49219063321948304c119840f4137012ae130a08b8207a188e16f2195606140c6105b1465b21981196e066103490357815568aaa453f82a2c2de416c918d494e0060ba690017ee61fa0a6c6ec609b85006147e18f209b84fe60c4018f20d900d8f203f09ba049f8986826e022383d64125008c211c615162aaa09b8095a0985056e0fd50b9a46b9232e8358428a8127e13460adc62be18d498e406038c8788e985b2820022f78142e1c6f060b2305d10ec081e4210013191b648db646c3036380e02071607151235824a0472831a228a81374093f04c3233cd0cf48cb7065d01a101aec068804e3818f10c2813a6103e100208008428042d081e845f81250238c335d19741a220800884f0216081e8361236291b1e8d8606c581b201c4c0e2f038214e887ff819981a5e043a158f065e1aff1c5c0e0e21d800f9c0fe7383d0c6a45e307115120c0511028903aa81f3c047e0df68713510be0430079322f3c7c7410012d2a89760e23029c90dd09bb80dd50a0f34930c6a4e0fa167016740b3b075d01fd011fc0c7e02d826fb41bf686fe46ff237fd37ac8d8603620362c1b1c0a67050b014300d840dba0380836681b7c0dda037c0387c1bcc070e079722f3c21420fc74dd71762847f86fb4e0246de063546fe811fe70660c98321e08008c6a4df68700c38088511028903dd9141e0a72437421ba91b0c0d8b036103698214208ef447721048119e207a08986ffa18d4859c07bf216c1141e6f5a2ab41ae80de72283cd12c279837e68eae07c501f601f6e1bed372f1bbc047f86fb41ed60f6f03d89b97863522adc0a121bd605afa16c116741bce423f031fc377686e84374a1ba91b0c06c406c581b080df80da6085082d2d117423be08008dfb46ff236181b1606c206d304284dda46cc016be85b04de484284dd8c31a90d848d8a46c30362c0dd0070c0717843e80b5809260643a19305394272cdd8431a90a22051214e50d8606c581b081b4c08ef447721048dce45568a72c18a809026e6e08009ba8481e846790ab0882733410400455b86e750824081e4da3021fd1116058242648690061dc691cda0c20fc40f46e490e940efa03c406e202ab41ae80d9806cb05afc6e1011fe1b8c47cf03c9910be5a5635d01b3005afa6e1910be04303657155a03cc9b2c8200231a936e01b3242290229809040eb243b0810c02fd408eb4368a36991b0c0d8b038b037f81c36109e16bf0a9e024006cdd3664840042d9231a9089c04520453838dc0ec20eca020406d050b441b4d46c301c58190e9b5205afa1bf91bfe86c406c7037680df00e1f03871b4882d306d0d10940b1e031217de82d921bb01bde070c070f06d18365416120b648ab708ea8a8685ab06a703ad416c9156e05b0437f21b101bb406f80583a2c19174c2a1a3664844e071b86afc75bc6ca431a4124816be8dfb46c301b08214267ba092063ee109c6a76348430ee19e68cf7465b832fc1aec0d73031e232a831843ffc121c0b4705a301d050c2c0624058d857402bb0126b0d8526be120e28dfe46c3011901b160701058ba3798207a05440ab10c6a47ff8643035f08d86038081c5820ea8c87429f02d582e3287404312049ac08c80b1742a5080e8368823ad117c06240aec0317920e286b8451d832dc1a2c09ef44ad880e8200210a8085c207a35986b66197435de0ffc0fff039901d881e2c0fbb074521f0535a407e6421802cbc35b004880b610dfb46ff236181b1606c206d31ac583ff06b350b180b2a0cff87f08d61a37ed1bfc8d8606c581b081b4c10a109bb81218475c1ff80b608b4603f821644cffc1ff81ffc0fff0d24a211808e81aa007fd01cc80ec40f1607cf83eec0ff407f8474521e690f8287b84218042850fcc86c245e7836181bf60b5f45ab86a703f6415b8d4c4698c0800883e02261a7f82b702c78d4c432e866f42a2899c46a3519560614031821ae11ae68cb7065f832d80d2818af101d05b1431a262e50c440c47031e235d90d788cb7032f01a481ab60aab453f85bc820023ff81ffe0736039c039e80e7c0e86474383a2c0e340e73439e239dd1cfe8bcf0d35a36180d84081f103d0dfb05afa16980c480b1e0942068a1151e5f7a08008c6a47ff03ffc0860042a0217039ec1d0c874403a3020790d848d8a46c7a36181b1606c806fd81c301c5e070405afa16c1207a05ac32bf0480344b0d1613df040042d9268f1104e058442e80173860bc16c917ec0c1745cf89ab820022adc187612360b09041e4c868cf383ff0212809848cf3465b819880d020d16035b0107909b089ef42a4018885ffc2c5d33d88464318f0c6a43ff03ff8156e1a1347fb218f81fde90fa470d21c39092406c406c701bf01bfe0b5f48dc0b5e83ff03ff81ffe19fe039901d881e2c0fbb03fc23a290f3487c143dc267b90b180b2f059501f990fe08bcf053f179087ff03ffc33b2860c039a01d901e3407d207df83fdc1fe68746479ba3e1933c28b2f048f18bf880b8d5b89358162115d48d3e4350232dc0cbc06b8035e031790c2848621f9e8bcf044783f6d0c480b1e0c5d8498cbc0c3ff81ffe1948039b01ce01cf4073e074323a1c1d16071a0739a1cf11cee99c8073fa2f3ccaf42cbc336299c0481ea1c051b0c0dfb02480b5f82d92119809200b5f46fda37f91bfe8d8606c5836381bb60701038b037980e1c651e0800998146c301b080e02070a081e8667c16be8dfe46c5836981bcc08eb42ac22ac910540421103d0400483ca2d5c0b58198c470d2386d0e1c906e43620362c1b1c06d006d3037fc11d685b044150168822f416c918d48c16460ba6390192c0c0a42d822ef81bfc91ca0ab1040046352367c0da206f106fb837ec0e1808eb45afa16c116ae05ac0cb2a40f50bd40702470321b101b1606ee07178321d0b44045e4407820a80a9c2aba18d48ab7060ba2ac9192c05801697107d182f091e07ff81890163c12630c5d855102f02074047ff8122816ae0b5f46fda37f91b0c0d8b06d3023ad2ba2845c0c638741848f18fb82ac230592a36615e0adc0b1e0c9c229fc327a080e493198af82d8a1981317686610623940282d8a18d1321c080e465b232ed0cc098bb465b819780cc2062206238357c0d780d5e031e216f10c2804a105f78b9a82d8a18d10d240d5f0c5782a99101c8a8b065da19813176865e0330818880d780d5e031e216f10c28064602508b9a82a31257865b8662831a232d9197698bb465b819780c4406b8035e0570431e41a910cc21a2a0a9016f20b62895b02571199865b8cb687ff063510b1818bf07f703fc81cb60ebb03c303ecc1e5e8f7f43db263b10c58619a1ffc0b1e03f2262511b0c06c2058d863807ef416c9182c8c17430112218200211001114088e040f2117011d68da646c58386c10e408772a5b05b147ff0629109340936049b81e191dd68ef64c62a2f3c317e8b2f0f010616053f17198220022380ef084dc051d124b86c317718249180a831e22fc8268c40f42ac432d92bca62da315a18af0407218d1196c8cbb465b819780d7006bc314d084a02a30aaa831a21a490d288cb7065f835d81ae6063c46550c5f87ff061581fdc0ff2072d83aec1f2e0fb30797a3dfd0c486262111e1faa30cc126b0af3987c86c58e068200216c918d4870c022002228111c08720a96a21dc103c8d8a46c7a362c0d900e2f0382040f4182c8c1745fb82fd8190e86000b8d0ffe0447822380fd487ac44ab828e8101c88ca02a5027bd162c8d16468ba32dc197406b8069f835dc18bc8aea4613921882d8a3ff80bcc05e402de235691abc8cba03308345c0cc0088e03d62255c1474607a177c153a303a8bc60bb8a36180d84177e02450612d0f308bcf0bb98fca823c216c5306a8bcf05e582f1c0f208f36039003a5c0f240f2703cb216f114fc06ac46ada32dc0cbc0d46066f85c2447d412480b62976207bd21ca80eb007d407e703ca9111c062402f3017900f5485bc44ab828e81ab48d5e465d019841a2e0660094509ef8bd7a5f982fd40f7a47b3a1ca80eb007d403e303f381f940f2a43120579c111e07e24249060251654088a2f9f0fc6430b057602e100c5e435c232dc1aec06c00bfba36181bb6048a0445022382e32853e02a0173c831a237ec0e1811c005af2182921a68bfa0322018f119540b4e028f06518597840f524841c061b0c37ee2f6017c52fb10cba1a2f05b1429d029d81f56856e248f047849358579c101c889f0228858a8445012482f9e8b2a03cb21cb01d6c07c907d71783820022d7d1bf68dfe46c30362c0d840da6040f21048475c16c50c688be702fa01e610f80888f07eb215b815145eea0b4441e60880088e02b4a3d691a748a3a04ab813700cc20d0709b105762e0506344bb8a36180d84048a0bbf05dfd2f128a7e022002238111e17970bcd239281d4c0f87063781e490f6086162adb1798430b178b8b89178d82d8a2dcc1cbc0ebe03cc21f011edc956703120185862f45e2d0c2c5c660f6415580f690796439603ad80f920fae07ef81ef924c657be0adc0a8a234b17722ee9040045950124816be888a06ff220791b16045c06d308eb87e321248bb1415d8bb741c30182e849223810ddb024502228111c0492044785d881ece872a03e303f280c2c5d5a165e0b5f437f237f91bfe86c406c5836381bb40de6038704768559416c50b6495d00aec05c202e32853a029f015002e8a173c079522cbc2480906e02a722ef860b411e1113e045103a8a1d610c48124049358151058b411e10b628634447d22039167e08ae0515815f10c1c1726465b8343c0d7004ea4ae08317924308624035e2271d0cbc342e0b6286ac0358816f117560c4604af02a580a9c0bb648e781ea90bfc1f8a08f095d80b8405c2411f4889e02288afa823c221b80e408724472321890147404dc04ab9514859f969786a32351d196e0cba06bb035c8ae9416c51ffe16e4424d024d809380efa0783a3c680e70955a0775a556414140bcf0779a53950c2c0a0f077b2189018bc86b846b9232dc19740d160344027ad149613a60b6286344b0105a542d188bc605e582f1c2d8a84fe050781424142c079143c823cd80f240f2703cc01e590c48061602de21ab11ab68cb7032f01ae00d78062e4655137387ff85b041ce68f3729cb0fff0b5da1d192526930446c306c282d8a3ffc27dc0736073d01cf81d0e0e8b038d01d050b788a7e03562356d1abc8cb7032f019841a8c0cdf03300100108f08fff024501248092208fa459f857291b0c06c20b4b839dd2c1811fa103d061604570afb8635214440a240fa707932285814e486e849be86ea87ff859ac0e400e9703c903c9c0f300e73479b81e5914fc15590a72a1e4109fc0a0f030b0574024c607914a71018901e568c5e422401ae11e3e8cb7051d03458101c88ca04af89ef82d9231a91ffe0a160b2a218400c2207d207df83fdc0e8c87f2453f0223c1fb694e24931a14041f0c96274248836181b8e27de1ffe155a039b039e80e7c0e87038d01d0514fc16300931853882c8a1d021c369089098d163d46c301ba01bee0dfb2c7f12392a37049105ab95c7838081c582472049105ab8546d1c34870e4362036380df80dd606ff95c787ff81404140e073c473ba58302c4295d146c301ba01bee0dfb2c471239264b0a46024915c787ff81d0129c48692465b832d823f40400440f21b091b0e8d8f46c301b100d900db206cf01c10112e923904b504c6845b8253811d486d146d3a36181b1c070106db048e44c7425d8179e0a0a02d8a3ffc2bc4853a053f01fc80e82872c075b01f241fbe07ca093185395141e07be43120223c0fd0856e054502aa91094080e465b25439196e0cab035c0c5f87ff856fc0e6c0e7a039f03a1c0e340741493185440ae2419b90ce28cb7033081ae01af615c1243115c608010cb64a87232dc19560c27035c06308374037dc1bf614dc14e506c20225081e8ab3820392a1c8cab061386308200231a92b408a1b0288814481c960ea707c501f380f9492630a71054400f9084460ad281ec50a120a72437421ba91b0c0d8b036103698967418582ace0630465585438407456102ab214e54507856602b2c8fae4abf07b28723a55f83964563d2afc07c907ef8498c29c4088f0fd10e9f03d803db81ebe92630312054402ace080e462fa32aca8741f481f7e0ff7093185388111e3f6e111e14e54507855dd1c9c0f7743121551823c255c908f80e56472f15588aa8a18900f7407c00aac0f7b8ab3831790c4807ba0a870498caadc1ae11ae68cb7065f832d80d28556e19e6867c465b81984196c0d2a0a88080e850b13ee828494e5893194e2865b86ac865b866e833e219846954498ca71c54388d2429f80c2c0c5e435c235cd196e0cbf065b01a5029c41510075983eac40743ff81ffe0736039c039e80e7c0e86474381c680e788e774739a2ca8165e0741473fa29f80c2c0bcf03120498c18bc951024390ffe07a321eb11efe8a2a04dd024fc1474095704bfa33cd0cf48cb7065d01a0419fe04d8484c84d182d9231a9182e8c16430083018911454444cdc31792110135a29e819ea23ba135a10940a8f0aa90cb6465da32dc0cbc06b8035e1218854703118176c8c5e4358a32dc35c42eac2e3416c918d49239060ba30590c0205c642fd01748190e898e438b236186d9432e867fc493434443ffc0e700e7a039f039fd1d0e0e8b03a0a1d01298239ce24320c17491a8c16847d82478a6bc29f80adc0a8a154d05b246352305d289e305a18d48ab705afa4f405af419305a5c1ff81ffc14be07fd03c581f3e0fbb03fd01fe10f34888f03f624e411b0c0716080984dc90b180b2a059781fc10fcc8a8a053f015b8919c31a9156e14a5432d04e4126e48b2a06c301b082784049202002223c1114081e4a568104847541b491b4c86c406c581bf01bfc0e1b08aa8b5e8200231a91ffc0ab707f703fbc1fe40e5b075d81e181f2e0fb30797a515d1b0c06cc06cf81b440dd006f10386023a911dc84400447822280922088e0209016300fd487ac440f221fd09b80d8746c521b191b1e86c406c5836380d9006e4071781b840e081013053921460146c09aa0272011790f6c8c87460ba182915fe119e028101948178c0bfa03f2227dc0adc1263054503dfd15548a3a04ab8212809b0880e4341232e832e41b081b5c0dbf06e381bd80e02071608099445864b8321d146e860005fb05c6863522498194c0a72464b8c87820023ff8111e088a0248822380fd4881e43d621048104e0826043b8137011d486d246d3236a90d880d8b0364837181b9e06f8037e01c200dd40e1b06fb029c927e2141745e3040f40fc88a0a02b70500428300aeb054502c78160c0aa6453f0fde82c6140882d9231a9156e0c17460b2325c190e85fc451ba18000ca405d00278225cc13f4272a1ffc0bc6090c840f40fc8856e27f10d5e0b7906924695232dc0cc20cb6033e02039109404ac098505b242cd22bac151412334585217388dbc31a9156e064c169507fe07ff025d8091408fb09e883fbc0ff0891e044504f7d1b0c06c20380848e4949c10010da213044475248e508240704440f21b206c7c1c591c5e8d8606c584de4982424789e7c19308dc431a9156e139046c301c040e2c101309b92163016540b2f09dba4ee10c7c10fa470d21c39092406c406c701bf01bfe0b4b16bd12392547063443ff03fe80e640762078b03e7c1f7607fa03f821f99111e12a3453f01fb1178c0a8a02b704d99154c8b4e0349234990d289263465b832e8197e0a5b0337035d81a8e0d730855218f1167e0c27057b22c2c62dc1001156e06cc06cf81b440dd008ea447722228092204120595021fd103c845e46c5214601b164a1e1654117a1b0c0d8b038081b689b4c381891cc19305af41001107e4dc224c62a9a0c5c8cab0c7908ee491e8da6843b081e8445081e846512c38467825b827e432dc0d70317a247204c64818898e83ff03ff81ff40732073301d881d8c0f1707cf81f780ff0879a498e229fc14fc07f0499b82039082c13420773a285816544d3a08b823be0800934446c301b080e2c081e48098104824764182240e37fa0da2091e11dd05b1450582318250a8c4602de2356923921aba1416042409318aaa82d8a1971197c8660465d032fc0cc20d4b03508357815d405bc4623058886c30362c0d840701036d010010b6484c644c7225bc12dc05c64254081e846392c382d8a1ff825c40ee7450584bc117960bc702de21ab11ab68d5e465b819780cc20cd6066f8198025e810aa449502039084808c608e30400455b81b301b6406e80263226390922103a44130362910fe8d8b04d312878263240e84c741184092804714212080e82d8a498c0aa884240407232d919768660465b819780cc206b8035e0357891441ff8142c12cb42b70223c3f641884188c063c42de21af10cbc356e0b628d76435e232dc0cbc0d5f06ad816f10bf02e6a11d48412103d0d860da307fe09030122811f612c1445f023380f828501031212858951a2f18154c869246932498d196e0cba052d814a40cdc06ac06bb035f8215485b1431a21ff80880088f044701fb10f5c8ad642ff02ff80b78863c42d003098944c1001156e129446c301b301b3e06d106d9023b911d4898e4209021fd1654094a08bd06c2020022228103c84120413023a9131c8da746c70db68465080e85f78c8f8210081e87178404c53942c5d0b628d4b4935a32e817960bc706ad05bc83ff049e509c004e20f3507fe07ff83a2909c239ce0b628634432e219811974066106a5835780b10860e0b790d4a46a5a32dc197406b806bb848611956317e0b628634434921a51196e0cbf0356035d81ae61218431b1227859f063c82d8a18d124668aa6460d0306c0d288c5e465f8d73867fa32e86b9430ac2de4135912fe8681465b8cf38563a2a990d308cba1a4d0ddb46c3037ec83042cbc155c8de646c5837f8830437f9240e23be0b648bd605ed85c684138a8682d9247e4635416c5179e0a0a055321a490d288cb7065f81ab01aec0d73090c232ac18be86304623030982de4321d0bf4171a190e8ca714e5065e1a0d0c5e435c232dc196c203a23da16ca0b6286344909018f118340c1b18bd0caa03108c5f865b8d4a82d8a29d81514078007e503f388ce41b101c2c302a1b16369a0b628d36469ba32dc1974069206ad02a99178e0bcb0b79064802e805fc820b080e88f9817190bbc0600031921920643c16c918d485d002fd018c90ca4321e0bd805e90b8d0aaf45df010842a7410010b648c164557a2ef80842081e42a7246886c3c47046a541361210e33fa0dd8476a08421562080085b2455b8209c150e85d105cf0c178559215610ba20bbe0b8d0b2f055722d7d1bcc8d8b1bfd0d8b1bcd0cba065f8352c0d420aea0b130c9603240468c585432dc67f431a9156e0df706fd82d7916be8488064b02ca85a5c16c50b648ffe081e817190fc88bab05eb015b814fe05bc4797a1ab11abc8cb7033081a480cc00aaa4425080e836206f8836206ee830523059173617f2207a0596156505b142a501524101c85bc4330219846af431a920a4434e214286c246c3a36291b0c06c406c581ba01bee0e160717917a88218411420e29073084184214215484e2087a843f4212e10f80820a15b88b3c16c918d48b5e45afa2ca808e8116b0643a32580c980c174305229c9176e052418150c6a455b831e811f62d2e08f08634487da169811f48b5e45afa1438143c0a1f028803e6818de058c059501f251514111b229905b2463522adc16968c7a064b0305d0c148bb7223b0c6a4220021c821ca05b243ff0305d0c148bc605db82fe8154c86924693232dc19740681034c035ac20a0912d0869a36180e02111d42e32301c171c0f4e45f9a26dc4d7c31a918f4064c088ea36180dd0449a12bc203a0922088e053923d39141e0a1604d921ee912ae1e4a0e14088e18150c6a455b838690e1c86c406c701bf01bac048805a5a19300922088e053923d3909fc0a0f0284828580f7487b043c9218900c2c0bcf04ab8317913d686b8465b8d16823c23e6c47d42a28879c16c921ee31aa165e418217d605f60c150478439308fa823c218d118d4849205af22d7d0b180b2a0866823e90a1c051003930434117dc0c960869a36180d8404004439041410d34888a044701984103c8f4e4340021dc0f3c89b7133f0ab706fb812205a5c305d211c8bc621010400423c218d118d48ab70386238690e1c8d860362036380d8406fc06eb010e00880048805a5a12441114088e03260207914e4887705078285811f48a1e028801e491e9c879e43dd22f3c853411e10ffc0f9f11f505a220ef09ba05532255c09ac90870d25040044270215c40f416c1182e8c16464b03298643c2fe883b432dc697c11e120c08b2a05978410514fc07c911f50d5a465d0d37830522fe808802b5a0940133a131c8d8b0db506b8465b8681865b8d36823c23bec47d411e10f8823ea0c2c1ec2154c8d36465b8692864b0c8786af220390cc2198218d4871602d60c8785f7060a882ea40f4837411e10ea823ea08f08fff073d08fa820023ffc0e188e1b46c30362c0d840de60559210c00854042e0737038d840f412485afc29fc1516412a18d48b2f081e82ac916be85b0460ba30590de28ca6064b036180e2c321e16bc8b5f42cf02cbc158e856e20830478447d216c51f3407d10b79047847cb08fa823c21f4847d411e10f8c23ea08f08f8711f505b245ed017a82e3440bc200410010b648dab03860305d104c05d2026a04a9820021b08205a0826103d04200801040042d9225b812de081e42e32363d0d901c12080086e846c301b0811160877103d047843ff03e7c1f76080e447d232ed0cbc337e08f08ffe07cb88fa863521ff81ffc100807f781fe11fe607cc07f301958195e321e18d487fe0657019600cb40ffb03e803fa81fec321e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20913 25008 == neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20913 25008 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 3] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 4] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.upC 18 0 [22, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩, ⟨(m.upC 19 0 [17, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [40, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 50] (by decide)), ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 0 [33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 58, 10] (by decide)), ⟨(m.upC 42 0 [46, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)), ⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.upC 61 0 [60, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 2 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 0 0 (by decide)), ⟨(m.bitC 3 0 3 (by decide)), (m.bitC 3 0 4 (by decide))⟩⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩, ⟨(m.bitC 17 0 2 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 18 0 3 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 22 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩, ⟨(m.bitC 25 0 4 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 2 (by decide)), ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 30 0 0 (by decide))⟩⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 2 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 2 (by decide)), ⟨(m.bitC 38 0 4 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 40 0 4 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 4 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩, ⟨(m.bitC 42 0 2 (by decide)), ⟨(m.bitC 42 0 3 (by decide)), (m.bitC 42 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 46 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩, ⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 51 0 1 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 4 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 3 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩, ⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨(m.bitC 0 1 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 1 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 5 1 3 (by decide))⟩⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 11 1 5 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 4 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 5 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 3 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 3 (by decide)), (m.bitC 27 1 0 (by decide))⟩⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 2 (by decide))⟩⟩, ⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 43 1 5 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 45 1 3 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩, ⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 51 1 5 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 54 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩, ⟨(m.bitC 58 1 1 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 22 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 25 0 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 0 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 90, 121, 141, 143, 155, 159, 193, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : assign p 45 = false := by
    rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b43 b45 b60 b70 b71 b77 b79 b96 b107
