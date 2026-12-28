import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 1275109379)) (.fork (leaf 2348851203) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 40133315338245) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))))) (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))) (.fork (leaf 10671579275) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540137479)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412501)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 105015642742935) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 55530236715013)))) (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 59928551710733) (.fork (leaf 51132727140421) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 121509793849485) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434513))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1761367))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 1794139)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121)))) (.fork (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528306077753)))) (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 17114816755) (.fork (leaf 16846315755) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4235779) (leaf 4268551))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227417))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4522451)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1531923) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1531995))) (.fork (leaf 15033917536) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 38790381618)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434)))) (.fork (.fork (leaf 39730249820) (.fork (leaf 40535769206) (leaf 5620291))) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 48995361355) (leaf 49800766029)) (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6341373)))) (.fork (.fork (leaf 6423303) (.fork (leaf 6505233) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b890b0e4f0a62c3a1d3904458322c2b661db3043585dac15560cc31be4c7f8c4f930b5d0b4e4ef263e1a17f495e4c30443d360cd091e4c20442d113dc98b0e85bcc13e615f30ad982ecc3f66086b0bb585aac3bd637889364c2ac412113ac984ac85e62559308310aea8be2245932e490ec18b3262ee608f30579856cc17661fb30b75829ac15d639489ba4c30243c520a2904844ad262de615f30ad987ecc10d6176b0ef58e526198617e30ff187a8c7c9309530f494b9262c3a17731db88587415e63d890fd982d7415d61fe29a24c30243b120b89044a82d943d26162313a84be262a421fb49bc4c7f8c2d3a3b8985ae8588c198617830f494f6262c3a1773047982bcc2b660bb30fd9832ac2dd60a6b057585a7419861fe30bc188a262c461e929e44c2ecc2d552c89847982ecc3a9524898f0e8af8418862d709844c7874156a0aa10f5e87a326e131e1d05ee8c822761315290bc687e8415e20c75067985ecc2d952509852f822fc2fce1fbf0ac78587c177e16b7056f8315c65e2162e9904c7f7413a522098b2087c8419712c098f2187a343a6608a10ae685ad260130a5f045f85f9c3f7e158f0b0f82efc2d6e24f10b1748fc62dd20ae905324b7c63f6615729af8c320c15d21dd89cf8c787417320abd0b4c487c63c162ce09f78c5e343f42357118b8831d275e30bb9043c8545a65e3178d127848bc63a261fad0b698303269e30cab0b4e493c65cc235611478c29cc2ae615b30fd9832ac2dd61e6b1d704edc62d3a2b718ad9832aa66e30b650f4948dc64ba208ea9eb8c768c2d392d7184de874ca6ae315290fd085e3412a1297190b8823ca62e30acb10b8c2ecc3ce53e718ad985daa5ce315b30bc54d9c63c3a09bd0b5e8223254e315bd0acc4c9c63a2615431df04f1c6150609d29638c2f542e6a16749238c766c56a20b1b0fd6881c62d0e0a1c9fd8ceac410da2b91050e8546c190e1687048d8256c3c360b1b056d8766c3a9209310b2085d4416421ff09b58c546c3eb616889d58cfcc44d420c1d0ff88221c2d0e0a1b058d82d6c3b3616890ae485d427e631d13129885a2416b60cdb050d87c6c110e1dc71698c28743f5a29d09298c5f24179217510ff88566c7c63151b04ad4b8c63c3a08bd0f9e874ca74631d1305ad8336c14361f1b04bd8221c3b8e1e55050e830743f5a2c509fe8c7f2468a21e550fd685dec143a1f1b0f4348f4610ea3dd1853582ecc159535d18676820a24ba30bb305354e7464242168894e8c23b42ca531d186088293a43a31d130fad875ec150e09c715c885a24183a1fc905768795469a31ed30b294934618221d4e9c68c33443d361d9b050d82c6c16b6168713c849d46140617529da8cb9443ca92b518e8987a6c3b360a1b058d82d6c2d8e16870b448594c15da0c1c9f28c546c2b352e518f728594a6ca31e1d0baa8235410da0a1d1a0885fd278a31e1b05fd4b1462a6616529a28c744c15da1fc90b29879542d8e0a1b04bd4be462a360a869bc8c2bb42ca527918b4485f2418392b9185438271c47232801050e4f6463c3a1d8704638557473231e13045e8544a63231e1d0e8982ff410061d4f041782abc2ade0c190eb48769411ca1fd9055c874ec51230a1b045d4c2462b361f5b10c087d425e231e1d0ad48229c2aae080f0b87855e47f8216990a8d830ea4a230c090484878842c5209509088c30242f121f890ba94d8463cca08c50ec24e84618120c610530859424423372111b08270a582337210f494d04669c20bfa9208c2f642fba09d89408c5aac176609ea9008c5954500217ed1bf0c5b1c4fc30a1b04434ef863ea6168295f0c23b418861e8c91f0c23b43ca6165296f0c58742de62e610ad9827f42bfa3f4090f0c33b43d193ee18f0e85b743bba15129370c2d9412713ae19b908c38255c309e504144cb86694209129170c33d416e93ce18f0d82cea59c315e9044c4d3863c360c869270c286c183616409470c79b4139130e18b0e89d842bfa3d611f9087a4a4ec3161d056187b0c13fa23618f9987a4a7ac3161d0afe8fe826ac30c090a888268412a22ea10494824227cc32ea104844b9862c3a16f304f9857cc2b660bb30fd9821ac2d561deb1b9087a4c3e663f210f618fe863b06169c97d0c33b42d1137a185b6830724f430c1d050e8ae8619da086d0b4448e8616521f290b444b68616b61f5b050d8546c2e8e1d8710d0cd2842a253ea185ad85a225d4316290588825424d43165b04ad8286c2a3616c705438b28650020c1c9a50c787411fa0b7d0aae4a286181216090f0487a4a7e431f3305018270a6e4317330bc187b0a764317a10f6a831d266431535046687f0410e92d218acd8830419a125218ed9831aa72431799049c4a4862d121e9b1090c286c16b53e218ad985dac2fc536218f0e85464157a16410f6082e6244431649050e4f0862efa1d989610c286c2a360c1b04ad8590414e21ff09010c546c7f8309c714008cf026f83091b04ad8590418e21ff099e0c566c3eb60a8716e0c334411a225c1860e828742f9209490b44487063b4a1d691c208546c3eb6093b0b9d875ec138e0c591400827643caa1fe11460c33942d1130c1850d8306a418308111cc04fd0610d60ac297a0c57742d3137418f62825f419313b41855287d1411293341848d8256c3fe208090638895063a6216409ca0c7f6c14760a1b058d82d6c2ab616890fd887fc274830bb90f1c4a90616ca2c409920c2ee43c721de511804b1062f060b389a20c340c3d4a08d89c20c787412360c3b0f5d876ec3b0e169905cc82af42aba1edd0b82854143a621f7912c0c78642c8139818acd8a6063eb63181846888606132216889f40c78743ed208e90aae8261c3b0e0b87050d8546c3e361e9b0fad85c6c11a230818b44832442c813f018b0e82ce43c721d830bcc85a743c0608d89180c799417ca0b790efc4d4062f720b589280c32b43bde093f059f8a00242031d130fad85b6c3af609c71400879542dca1ee50b448594c3fc2153106368752250031d13055987acc2ca5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166f0f9785fb4178a2f9119a04a3562e5a1e5e986ac30241252162904844bd56104a2f109baac286c17752755860d8246c1436151b0f4d8a6027aab39410ff885a642cb61f6912704a55619ca1fb11a0c485564d421ff09f2ac587411160cab0b4e8f5843bfa3255992c874e244ab161d04fe857f419853455864c82ecc3c1538558f6f8a25250ab09230b348f5e240ab23d104e14fe56173239f11bcac33f42ab92795858d85a1a772b1e1d049682cd47f82151b0f7d8761c2cea157504ee85572632b086d1238486563c3208e90b4c4ba5616da092d059a8a9e47f812a958b638271c1436151b0f4d8246c19a238958bf085902512b201504808259c6e293f159bf08594a5e2b177d0aae4dc562c3a37490b79827cc2be615b305d987ecc10d6176b0b55877ac2fc61fe31b0a85474445136158b0e8905413fa09530f4987a8c1a02169c960ac30743eda1688920ac330c3a3e3d60940ac23b418393015850d85b1a402b09010b0e834042c0233e50a8e87c746e8933e5860488b2415e216f110b2820c4186215890ec4884146e8a1d83049085484144227d90f5189d9471ca15b30445883942a7138e58bb587f8c12a625049072c542c2dd617991bb2c340c3d25276595b48330c2b660c6b05358222c3b660bb30a9c8202c43e20969123248596764a3ba51bd28aa1444b21e9311628588c510a0b4104608971448cb150b065585e647ac208d906618be964a421f0a9bd2cbe646ad22ef89dd2cc9e4434a0b5304ac8eb242a1615b3062585dac2b4a31a584fc87f8a434b0c090b0e8aa144a4a15b30b798542c11160cab0ff5824242f32169d1eb08759411920ac9068182ce43d261d3d04194ec966f8a3e251542894942b663ec505018b0924a4b094b0bb5822543fc60b651f244f8962c3a0b531612856cc12d6176b0ff1827e416ba15229612c30242c3a16f30b758fb1412121e93048e82324545137c586048af14513226c895e2caa1444b21e9311628588c7d8a25c58ad98252c56d208950eb28b1e27d8b0c090b798222c195609091eb08759448d122c58ff185dac3ed608eb0ad9876cc176616f30bf58752c57d208949ba2c587412020d011322827f42bfa1f130661821ac14d615b305d9875ac11e608eb05788e5642fc526458b0e85a7445920cab055582bc42b661db30490856c413620a210bb58322c16d62a4114ac49e163d2609030aea4ae163fc6176b0fb5856cc3b6616eb0bf585d4c3d25298584dd856ec14361e1b05ad85b1c2af623a1160c4aa16181216eb0ef5856cc3f66094b0af98f412710b1d6504844a2163aa61e231782878c27e0b086b06614bc1618121d7305b9856cc3b6616f30aa58f41612121d65044a4d41616061f8c9282c5dcc12d616f106188548a420b161d048e854743a3a0b1d0b8e8e6e43dbe2e49057885bc4181216010ad8826c45df21d8912fc87f8c2ed61f6b0475856cc3b660bb30b7585fac3a96344892fcc58742c460b5d1bbc8896469f217e2977cc580415622c78937cc306c12360a1b0a8d8221c138e2ca0967cc5e64748134f98f498218c3dd61db305b54c3e62c82155d0f9a85df42ae937798bb5823ac2b660bb30b75829ac44513d798ff182b743ed61db304d54e5e63f661e6a94bccb7c43cd531798fff85934149a0b5e973cc2a346cf308d11ecc8201a74f32fa1040e4a9e669b217cc993cc587416ba1e0313cc4b1e618123dc90484491e618ea3dd104e14a1e6196a17cc983cc7ffc3c620bad055285d4a6f7317831eb08eee650221e9295dcc56cc10d533b98bb582bac2b661fb30b7982bcc657139b9860487c042da21ed10b04878242a6e1f3719744eae656922cc9195ccdd242de122b9866087d042de229710aa8492e62c3a08dd0bae8c2e63fc6237104e14fce618123b091f78831d411920a6104658332c159616cb0ad9876cc176617b30b25831cc3ce61d4b0535833cc19d615510f618270c2de217e30ac48774c168215e10eac822543c4a16850b1c87d924fb317e30b9e85dac2b6615aa91ecc33945ab13dd995c88546c123616410bf0833443d361d9b050d82c6c2d8e168711c84eb662c361e1b062d4cb662a362d20916cc234419a2099111e44d3662a361d06926cc3014168938d9840885f847a320ce50b4482d6c3eb60a1b0a8d87a6c123608d10b48859025ab315090f388f4624ab3174b0aea4e5661362315894acc218c2fc531598ad88218a42b3161d0e9a854842d3a0af11d2cc32ac54b315b30bb94c9662c420938912cc2d942f060cc30435859ac2b6617b30b7982d2c6e92089497ccc754c3d4a27998ff185e642ed615b30a8548e663c461e929eccc286c3d352d99866887a6c13360a1b0f0d82d6c17f616890436830326d333c5104cd49a6612f20c11066887a6c13360a1b0f0d82d6c15b620190b444a2662de615f30ad987ecc10d6176b0ef58330c3fc617830ea987a4a7a333419050d87a6c19a208d10bf0826442d2216890b2087d6c2a36091a9d0cc30243de6080b0484830c412d12c1994008795268330b5b0f6d85a2450330ced04c8820a24033086d0ea44ffa618e61df30f85821242eb209e095f4c30243aca1de5048482e242ea535e98b0e85f8c3fc61d3d0f51854e411160c8b0ad9876cc56d21eeb1f244cba645920cf09174c58745ed2163d0bf185dac15d615b30fd985bcc15e6276897b4cad24599227699ba482bc276d30cc9044a4ada62c3a086b0bb58330c5ad3163d0bf14d5a62c3a26690661858f4130617e30f4985dac6cd315b30b75499a610d60a6b0ad982ecc2dd608eb0f4987a8c2fc524698464874e270d30c090fe9822543b1226c89fd4c5f8c3ba61e929bd4cbaa42b6616f30b758dd243d260af1047982bcc17661fb3053582bac19861dd30bf14baa62ee6086b0bb582bc4198617e31ba48774c2be634a98f4987ecc3bd538a98604858742d3a0cab0b55856cc1766177304a585d2c1196096b0bb5827cc3fc637490ed082bc42de22ac9048483324112a1d5304fc8548a54530b650bc18f0a24453) (ReplayFast.packedGroup 6 0xac71ede4960e181216f31fce4a60e78ba24f098c1c5bec3df609fb050d8546c163609870b6382a1c198e3dbc9e41c5ac412ca09849a41c5e34123d24838b79827cc2b660bb3050585aac7e7a0c989b81c30242b1209b10bb84ac0e60ba0a730ad98f9527a071e0f057e8e40a6a071f1b05c38d28272071e1d0ad4876a43c1e159905968d80e3fb60c3b051d8a80e1436151b058d85b1c150e2b9106638cdf270070a7304b9856cc2f6616eb05a5893b4112927fd95fe8302277fb1db306054aff62f121589044a8b2242ee12dfd8f4485a226bfb161d05398bc742b6616031a78487f63c3a171b11be87c6c3efa1d7d05c38557265fb0c49066848bf653a2081c9e7ec5bcc12112cfd8b0e82f0c2f8615849c7ec306c12360a1b0a8d8596c3eb62b9104048edf62c92168895bec287466fb23ad060e48df61836091b137c8286c2a36174704e388eb45721217d8b3c825e4171d2e7d855587aac3b6617b30fc58562c3af23c7d84d88261258fb2b91050e8546c110e0c870f5d8286c3c361f7905ad82b6c6a1a1689059887522477b0c2d0b6f4f6f63c3a0b2d050e83074475a29bd8ebe87df42ab921bd8f96874c410112ebd8f0e8744c2b521da90bd4854142a8a0b231d764b2f62de615b305058b382717b0cf30bd98242c59c120bd8f0185a727e7b161d043e8f7b26e7b0c09065585aac2b660bb30bb9827cc6fb92d3d865585aac2b660bb30435827ac6e42376511084b8f62c3a09fd0afe85b0a747b161d1e2e893b418ea087504e185d7444b9243d8f2a825ec16f60a1b058d8ae343b360cd09beec24246e921eb105784af761216256d057848f762ee63ddd95b88f1725bbb21dd0ad9829cc1196357118eec788410e921dd8604858742de60cab0b758242449da275d0f39855cc5e3a0bb30fd982b2c3cd60c75043a87b0c5ebb175d0f1e85a724ebb09111ab84ed765bc20ac314bc8d58246bb1527052b8b57649e2355d908e8f1724abb0c0916f0824245d420a730ab98bc742b661fb3068185bac3cd62c10912ec24d42d393c5d8b0e829f43f7a169c922ec32ac2b660a73182ec544412a1205d97ce8573a7f3b091104844be761812161d10ce855543aaa1fa70f6b82ed411960acb0ad982ecc2de61e731f30486761812161d0b4e832ac2d5615b305d9829cc2ee609f31d088d5842da21ed10fb84a2763fae09670ae7893c42d2d2f1d8539855cc2b661fb30b75879ac6bd9231d928e8590469421f6905cc494763c3a15a90ed485a62623b15b30b7948476195616ab0ad982ecc14e609f31ab04a87616da0970990ec56cc14e615509e0ec78743a26166304b18594c2aba09c70a8d8761a7fdb0bbb1e768558c2a8927ed850d826ec2a092bed85a68773267db0b6d0ff648fb6602a16fa9ef6c59f42d392ded8a8d8fbb26bdb24ed04e1497b62a3609c69cf6c5b1c2ca529ed84768207263db09c70b298fbb6150e28149776c296c3f7609710ea24ebb62cc616529576c222c2dd62a410f494f3b610b60bbb04b88251249db173311b04e3b61436080706464c3b618320cb89076c7a6c3fb608d106688766417321e1105b0827a43f5239ac96b6c784c108a1d0492b6c5ecc19e5396d8b448a5b63d2208d098b6c7f6c2f0e3e6d8b7e876625cdb1d6904ec4d9b6102217f49336cff0474db16751536c546c3df5326d991a8234244db097b05bd85dec14360b1b0f8d82d6c3b361e8716e04feb6512a1ece97d6cb4c4183937ad8e8985e942c0a16530b318784a475b1d130a898244c11a625ad85198594a735b2a411a2087a4a635b0bb3047585f8a7d5b08091f188ff026d5b09df1356cb63459593aad863885a4411a22a0d0f5789bd2595b0b6f0ed7855bc3c5e1fc50abc8e7342d2208d10f4d8266c2b361d9b050d8786c2a360b1b054d82d6c2d7608070b6382b6c2b761e4704ad830ec2d0e1f7914008d0b42f6223c91be64d0b63be215310b448d06419da0c9518448fa04708137cd8f9087bc42f6216990b44823a4174a3db50e82831b4114539cd8e898d5342a120991067689d5411a216410f4d8566c3a621f69050d8546c70821ddb057d8201c2d8e082704ad830ec172a0c950bd2877c42d3239f10b298b0242e31354d9e26833443d36159b050d8546c1836085b05ad8256c2c821d710b44824c43be13c4d95c68286c2cb6378d0ef8875c418b61e1b0b0d85d6c4719378d8560854c4771b27550b204ae3618360b5b11c6c59043bc2168896c6c78743a260bc5168687f0c10460c23042987abc2af2270d13ea8546c2b361f5b066882344132216890ef083124174a16410e828306c143609ba9386c31c42d221e19046882d146eaa1e9a9686c57bc4219350d8b0d856ec2c8216c1056082412421b377506388a0342d2226f50ba88a8363d36159b050d8546c16b6095b0ef8854c457e9280d8b48855e453ea2ff49ffac22f416892ff5846887a6c14360b5b15faca304683133f5858c82ad415413df58f9187c0c13a535f58fad8276c6ba2168894fac31243be2095b0a8d8566c2af208d0937ac55e43c3208d10f4d8286c153616bb05dd8551c1542177904a282d14156a0ae505b14ddd64a6a0b2e93bac7a6c2b360a1b0a8d8306c16b6095b0b208778415822d3494bac33443d36099b0ecd8286c3c360b1b060d82d6c3db616c7056d82dec2d0e164114008bed42d120ce50fd88a0625f6b1d1304988f6d42a920c6d19dac795415ca16529edac744c3a92081d06328a742736b16e914dac7f543b8131b58e89833443d36099b0acd8766c14361e1b0a8d82c6c18360b5b0b6382b6c12b60b7b0b208a0043a621df10fd885a24174a1e550ea482b947a6b0c6d0b294b4d63be21fb10b44494d62af227d50a8d8566c3eb61d7b04e38234419a20bdf14008d0d2646b1e91047285a24174a1e549a1acc0d4486b17a50f2a83394479130358e898594c15ca1e5505d2886024fab1e1d0aa18246c12b60c3b0edd87e1c2c821f690e9882e6473e216990ef885bf4188a26d58f6e82c1275ab1d13055685ab4153e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8949c8dc55942b463e211fd94846e44aa096f0657821ac18d615b30ed9894ac17160ca50618877e26837161d1675856cc2f160cab0b7587a4c79661e2f0a97894ac134a35eb0b4e82e8c13620b849af5c30242c460a030ff18f5e4570a1f6b125c85bd417121db319dc87d2c3b421d4104ea4b3ae2ee61d8b04a5821ac2ed61fe30bf185a8c4ed63cb3059749dae18121e930f75827ac3bd61db305d987ecc3f16098b0b55857cc6e92246b14d58242458d61e2f12d58329418622301044a4b1ae78fa1e6517d5491ae2c3a0a0f0efb82fdc40d7092305d185a725f570c0914d5824244b5635ab044a85a1411e20c3105974d6ae64560b2e92d5cf82c194a1e2e94d5c5874790617af05d7878bc1246169d051e858f43b461ec30637826345e560895156585a843b420b171dca87eba5e5709f9047885bc4196216a10ed082c5c5d2a1fae9695c31b413a5352b8ad185f8a4a570c090b7985e2c790609089095c744c3af609c715b9879524c571ebb0fdd85de42a89322b860487794194a3fb30484856cc2d6217730bb58c69411e13fcb8efc830c4121137cb8b29827943ca93bcb84bd85dec14361f1b05ad87a1c582935cb9ce8825ea4b9716f30af9856cc3f66086b0bb5877ac7f521ec29365c2d4c3aa630b89565c30244a0a0af106648242259973a310b4485b947fa22ee29465c787453e629630bb48c3e25e970b5b0fad8236c1436151b058d87f6c3a761d870a9d831647de61e1c94a5c5bac3d25314b846883344152238949725caee43d85364b8f0e82d6c2d7609870b448339449c61f790a8d830ec3b7639f105cc854143dba155c97c5c78743a261da50eb48d22c2dca1ee5047285a2416b61f5b066d8286c2a361f1b0fed826ec3d761d870ee38e7c43ef216530aae87c8c2a09348b8f0e87954530a097b0ebd8286c2a3616bb04c3830ec2d3239f105cc830642aba1f791a85c7b742a09250b860485dac677215b306188f3f27c171e930b7587bac4c1715b30ed98252c3c961f65044a4f02e3c3a0b5b0bad87d6c14361e1b0a8d87f6c197617bb0f5d8761c2d3217790bb4833642a8a155d0b5e82ae24be715b305398254253e71e1d061d8761c7f293ef38eb48ab8a5de716911c4a4dbce11a23b231d79c2a442c812af38b7287a443caa3ce304684b3ce112a17e30be987d9271e71d330b294a3ce16b60cdb050d87c6c110e1dc713b9cbeb43a253b738a8d8840256e708650b294cdce10d6176b04e18254c3fc5357384358270a4ae71d6515194e5ce138e29739e9a8ae4262e70c090b3283254546629d30484499ce16d216409d39c306c12360a1b0a8d825ec572234738aa48795248e709c30ff185f8c3ba63e489039c2b6c3a913fb38bc585bac2b0a27b38ad187a4a776709310b204aece3a261d2d1f61859041262080915918596c4d420c6d050d85db473d92eb385b485a626d670ab50e8c82e4415412ab38acd87d6c72d922b38bd28594a79671e2314998c2cc3fc524b38476874ca71671fe30ffc8c2ce3ed61db305c54fcce3e420b2104dc4dcce17660b530ea582252566708d1066882a443d22238c9699c234419a20b21056085902526716c50f1182a9417f13e338f4985e0c4dc136338ed2875a470813a3386088334254670b110b14878e411160c8b0ad9876cc10e60a73043587bac3ca209c31b9087a4c1a0609030af04cf4e3b362795050e4f74e2c9a08d1066885a443bc2164094e9c5bcc2be615b30fd9821ac3bd609c31b908300c3d260d030b7b8584417b134d38f088794249a71ff1040485ec44a8130d38f928769452a616f697a9c30241a061e930b75877ac2b661fb30b85857cc12121f610b5282d6252a70c090435831ac2b661db30b7987c2c12121f611a804c94e2c7a169c9129c5dac11d60ceb0ad982ecc2f6626129429c21ac14d61e6b0ad982ecc3f6616f30565855cc642533938f498a0442d393d938b10825425b271e6904024d64e1782164092c9c5fbc7486082e94c9c78743a2615430bfe8200c133a179d0ab783064157208bb050d8c5b2592708790b4b4d24e3cbe24938b4b85e34165e16c50f6f827bc2dbe3d13120985f8c10de16a30fd8875127a27176b0475833ac2b660bb30bd9832ac2dd60a6b0b6582684747926138b79879cc2d96321384d08c354782708750f108254268271e7d0f2f4904e198a17a30bf14a04e11a21eb91009ca2443d353fe38bf0820346d320cd093f1c786c13353be3846887a6c14360c1b0f6d859042f62082892f1c87442a36095b0ff882f243b922ee3860e879543d0e1f1b0bbd4ab8e73e20b991cb18576279c70b7b058d8766a69c71dc90f2a4938e3a26093b0b9d875ec150e09c7062c857643caa1fc904f28207415a616529eb1c5e8c15992d638f0e875d46cc639638b6e8557252c71e1d0574857046cc6155c9731c2f24183936638f0e859d4197a1d749531c78743a260bfd040187ddc3a9e1e791ed185cb43ebe32f10bcb8af0c2c820b691d9182f8413363ce10eec4f68e6946164105b489a8c2d120b5b050d8596c3a7608090560877624d471fa50508824c42fb20809059d8786c3cb534a3860d8246c1436151b0b2d8221c3eb608091dbe828724e4717190b4c4ec8e17c20cd09591c20247c622b909191c79e42c9d3d238e8982d6c2eb60a1b0f0d825ec110e1e7b0f2a830742a6615e49311c24647fea1d989511c59041836161b14e18286c3c3608f90f4d82e6c7f8632fd04584ff0e3cb6157b0ef8829143ca93bc38f0d820ea57870c1b048d8286c2a361e9b0fad833443fc2168894e1ce3f42e5a21c38e9689ab27d871d13048d89be42a36176d0fad8271c57223d350b444b30e116617a30bf185dac2b66168b0bc5875e42b092f439c7e859043a622c7d04048596c3cb60a1b0f0d82d6c2d7615bb0f2385a243ef21d050636824142dd208a29d21c79f449e12a438a858222c59f1224386048f20c127209090bc1826943d2528438604858942c3e08b3044a4be0e2cb6095b0ead8286c2a361f1b04c385b1c150e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x384f8eae88e3c102227551dc78dc3c73e216c11ac94ee3e17321d990b6089602471f297512c7878646e1e1d9892c7c334452ea1e9b063885a4414360a9b19fa4da3e3a2616530572823b4591e1e1919078a5d2591f1e1d0b4c876642bba370f0eb18b8c44c56151b06134dc3e3c3a15431b074ec3e2c3a1e1d0aa1832ac2b56169d1eb0828f4126a173d04f485a643b3215dd1b07c55742dfa0987050d85e1a641f17e104088ee32781f16c50bf14b03e7ce20caa9a07c7f6c601e0a1b0a848a552601f1fdb061d8286c2a360c1b05ad8566c7ba6168899fbcfab47f82151b1be082a04158229749cfbc5b1c138e1dc7050d8546c3e361e9b048d8336c55ef08d11ee98860245ef15910e898d5dc11a20b6d0f4d8766c14360b1b040385b1c104e16870f468a0042ca60c1d0f6687b943a6535778e898564411a21e9b050d8551c2d8e08270fb18a0042ca61ee512594c9de1812092505bc4f1de18121fff0eb687d243d920894943bc2e3c43821db6903bc23942b220c1904dc822ec14361e9b04684cede181217491db44f6de2c3a0af3166487ecc2c7a0aeb0bf14c6de2c3a1773047982bcc2b660bb30fd9832ac14d60aeb15a385f8a596f0a9504ca8ff1c1a022736945bcc52c133624710f0d821b410222072939bcb8dc3fc6176b0ad985bcc4a6d3d37860485b443da208f0929bcc4dc2c02374911934c4de181216d104e889b1a5c6f28e7126b87f5c67ad3a378bb982bcc2b661fb31e6b82bac6a5534378f118849c3bf21615047885dcc15e615b30fd9832ac2dd60aeb1fa34cf5e3bd225d7112a829ac1042345492ebcab5c4dae3ed71ba48208449053ed784108248457ba0c98936bc269c2b8a1ea6956bc788c4b8e08211ba04f35e2c3a0cab0b75896ea49af2e5719638f19c758e2f570be2832ba5eaf161d1aab8dd242de615b30bb585f8c3a7a15a31ddd4d55e68ae1e850b0e8859c2c460b5d04108dea25caf161d0f118248c7bce2127174b8de5c48ae1d3d1a2bc8c9c2fc524578b0e85a7415561db3060582064104237449bcbc58742c2a3e9718cb856cc2ed617e30e9e85a742d560bb304f98865a632f16f310cbc58046e913e97930b830225d2f0c090b0e88b1c3d2615650ad185f8c2ed61f6b0475856cc3b660bb30b7985e2c14561e2b0f95832ac3fd61f0b05d58752c14d6169d049e82cf46ad208330f618ff9c112a0a29150b8985e2da209d10efc4a85e18121fff0ea68dd2418c2166105ac85c0c2b1a096d0ed882b327fcf1fff057c822943b0a17030b58876c42b1a096c9ef3c339c2a6e22550ee2821ac14d6166b04b7856cc176617b30b79823cc11d60b4b1ba485f8c150a1e85044a827e411e128e785dc87ee4162a17e5050a8c89c3bbe161d19338788c2c463c6710b385f8c2ed615b3065587fa42d3921678b0e874f43d0a169d0655856cc2ee637a69933c969c68ce3c678ee285f143c5d346793d387a4c2dd615b30bb985dac2fc61e851bd3c208415e127a78ad185f8c2ed615b30b4585e2c3af209b10ec24969e454e1e9319538568c2fc60aeb0fd982bcc414e08850f7c823c2654f2f270b0e48a9e2c3a1eeb1163876cc464e0c0b0bf1874f4103120a78b0e8e49c5e4f23270bf18ba6c3a7a0aab1dfe82062464f0aeb0fd982bcc10422527849082bc2724f15a30bf187fa46c7521278ec582e2c2b661db3065585bac3ed63f469913c30242da21ed104e8823c42f8a1f730bab876cc17161df89fe3c3024558e088104e8854dc6d8e3ac70ee28235c723622c714504971e1416090b0ad985ecc195616eb06758fd1a6d8f3cb31d6349b1e71663ac78be285d5a558f09671ea34cb1e2f8a1ea69163c58742dd609eb0ad982ecc2ed616ab0ff1881ac2fc53f47974d87a4a5e8f0c1d13f082d6a4e8f1fe31a3d85f8a568f1dd30f5189f2419853d478b0e877142f8a287b0eef8c11c3c5e152f0ebc85a2c1316158b0ad982ecc2f66176b04f587aac3fc617e305d18568c4b75304786048c5ec6e922187057c833e4194a1fe3048485dac15d615b30fd985a2c15e60b790b58823c2430f208711438568c7af615650ad985e2c136217849143c2ebc16f2168b0ac5856cc2f66176b0f558ba6a410f3d0705bc85a2c131615b305d985dac13d623990ff14f41e18123d7b0ad982fcc2f160cab0b7587a4c3ca61e230ff187dac11d60aeb0ed982ecc3f660b7305c585cac2fd61d4b053582bcc100a0c3105188242412ca16b11da085e1415e208790b5185e8c17460d010b0e876842d3a17c105018f5e413922b85183c829b4135a16f5046187a0c56f60a1b0443820743fda3b7b04af855343d2d3b7b84968797a56f71d130b638209c71e53d7b8bb985dac3fc617e30f7c8321411e1317b8b79827cc2be615b305d987ecc2ed6098b0ef587f8c2fc60b791a3dc788c4f65247b9f6187db44df1287b936d82c542fca0a150eef8e2ec73760b2e9dddc587413e615f305d987ecc2d561deb12ddc8a242d3939bb86048f2cc3d2616eb0f75877ac2b661db30fd98762c3f1615f30efc830c412123c8304374e2ee18120b131c8d82ebc3c5e243b05e987a8c6c762e9b065582aac2d5615b30ed982ecc2ee61d8b0bf9827cc3bf20c3114cd4d8ee2c3a176b0fb5856cc3b660cab05c585a7412460bf8921dc30242c3a17e30bb587dac15d615b30ed987ecc2de60cab0ad582e2c15e60bf90efc8248c1862169d04848260c1562173d061082bc24db70c09108d8d06c1626391b05d7878bc653615b30b7982fcc19561feb1ba48ba6c3ed608eb0575876cc17661fb305c58752c15e63d9b172d877e4112a0c310bb2824225cb70c090b0e87794194a08a5048487e3c16923f9b1c59823c412460ac90b4e8260c10653f9b8fe882ac415e216a10ed082c5c3f5e154d134c4f66e181217d305e982254194a299b848482ac415e217c104e44ba6e2c3a1fe30bf18248c3d46169c994dc58742ee6094b043585dac3fc617e3049185a8c3ba609a30be987a8c3d860c6f0b4e826342d560bb304f98dd245e56) (ReplayFast.packedGroup 6 0x90304e15ce867d5a1ff105248b4ccfb431d130ecd8ad4416361ed31038556861906155cb2d0c306c16b63080bcd0c78743d36159b050d8546c18360987061d876641732176905b4855742a321640b350c246c18761d9905cc828644ce54aa1931f87b0ae5430c09046c85d6418c21f98be50cabcc3caa243d05bd82a441636312eb250c221c61826580bc50c786c2c3558a18e898594c3dca1e5533908321c2d0e1e1b058d831ec3b360a650f2483342ce430a1d060e8552415da6520b590c7eb4143a08870b438286c16360b5b0ecd8234419a21e9111e45548615461e12b290d98842d114521b2c08dbcc143a69218f4d884847dfd71218b638771c14361f1b0f4d8221c19b62dc0a710c2cb4107d76218bfc823043cd1662185ad829941436087aad10c5874c4421fe30bf18248c7ae16221ba1085872844315a30b5882f8c11e21ef90ec25d08618fa17bd0b4e590867a6e0a56a210cedec2dbd78218b638271c3b8e0a1b0a8d87c6c3d36091b066d8accabf830c090e8987ffc141a5541041c85644b08208d104c98794c3d661e9b04cd8566c3b361e93050d8786c2a360b1b05ad85aec2c0e15470be3830ec3df60b7b0b438fbfc4a3a081d0bbc829b416da0ced0b4487a2418ca1e550b32823942ec62bff0abf82f8c106617ff051185d0c17fe32ff058f85eb42cfe1dff04b385d3412fe15ff0bba9490413fe08a5057c87bfc18fe16ff0ebf82bfc16fe177f2ea0829fc3efe08ff067f879fc2ba21d4caea0c7434150609f50f3a8593aaa835e410ae7595061812089528a087a4c2aca176505bc8ff2aa2831e23149982f8c3e0a0b78af20d1904154a1e2311578259c53be1e76a320c7a4c6f720b653e2094904114a3d6ea920c22543cee1e011ba45f10618120a610b30874e298830a1b0fed89472a88337df28c08794c2b9e58418f0e8744c2b2208d10f4d8766c14360b1b045d8201c2d8e082705bd85a1c50026c80bdc0c744c4b7e39f71a978a00445f95381868187d642eb20a69108887b82db030bb304f98dd22eb030af105588942acb0308870b438286c16360b5b0ecd8accae3032bc905c7546062b9e1e1d0e898564411a21e9b04cd8766c14361e1b058d82d6c117608070b638209c2f8e0b7b0b438a004a9026c818b2992c0411aa3afeaa40cfbfcb202081d05808549c14da0ced05b685a243ace0c650f2a82394134e1db1120985e8c2ed615b30515878ac3a9a0ccca580c744c2ca608ed0f728790c103a2b7b0f2a826e4491225bf117b879142a923d18ac80c30247dfe081d0536833b416da16890f44831943caa16650472988043da209d1046b830dc482617a30bb58b9c43b0962018f3b88ffc12461fe30bb5823ac15d615b305d987ecc2de616eb0ff58752c15e637490f498affc10663d7f0ed08cee470d20af095ffc268c2b460c6e91ffc98fc45fe15b3043585dac19861fe306018288c65fd3eff8e89831b43da62af30b444ebfe11da1e430b464cbfe18ca2d2a917fc30242c3a1d130b79832ac2dd61feb048485a743d2617650ae987a8c106616530536831b410393d7f8604878743d06263f0eae8248c3fc6176b0475856cc176616f30b758752c18560a6b1ba487a4c2ba60b830fe9822543e4a08a506528242416923dbf0faa823543d9e1591173c4f6fe3ffe36bf0fba87e324b7f1e1d0ed482ea42bee159104688804c2d7136bf8f0e8270c180630bf0ad482ea42bee1ef70aec85644167627e304684c2fe3a2639f714008594c667e273f846883344567f169119074ccfe3d36099b050d8786c16b61e470be385a2418da0ca304e94f8fe2b362ab31b1fc204419a1263f8b0e8a0fc3d2616eb04f5856cc1766176b0b558c94c2fc5283f8b0e8260c3ba6169d160785f8a6fbf1f19058f88f7a77bf168b05c58752c53bd23df84b38bc7a7bbf088b0b7587a4c2f060b650e9c4a77e18123749044a879943aca0b790484830c42ff12adf8bb48557265bf161d1c2a8857c123a092312578f7243fc61f831ba485dac11d615b305d985bac3a960a6b0f498330c16ca3279044a8f0a4194a0891163c4857e3ffe37b914cf85f8c65de15b304a5820ac3b56086b0f618330c50be35051c0f4a17e2b1a170304528b67c3d261deb0fd9857cc6e922a85061887f0411e12d9f85b287a8c112a3dc91ba44a67e2ed61f6b04758f3bc2b661db305d985bcc2dd60bab0ea5829ac6e921e930f618330c16ca158d044a822942e052f1f860487ffc141a34af0f5a8b5bc495e37b91e7787f8c2fc632ef0ad987fcc1056086b0f618330c3f1a0b030f3b8e07c2da21ed104e8830043cd234369c0fc587470aa2def0f49827ac2bd60bb30bd985aac1616169d0bcc85f046bd12def85b28ba6c3d4615a3055585aac7b921db305d98dd2419161d0b122b8e48265df0cab0b758fd1a79df1fff0bb5823ac2b660bb30a858222c2dd60c2b053587a4c3d860cc305b287e3416063d6f8bcc8c9525adf0c090fff82c4c154a1e230ff185dac3ed608eb0ad9876cc176616f305f987cac195616eb05c585fac3a960c2b05358c38478ee1f8d04818330c2ea63d610ad685bd450aa3d790fd488abc12121f1105a487594676e2a4304e4827a41452169904db8c03a455f0c090b68827442ff134af8feb8c0ba495f1fff049187f8c2ed608eb0ad982ecc2dd60c2b053587a4c6e4217830fc68580c1985352f8b438c8bc163616911897c766c11a1212f861d8c03c2a3609910acd82342745f0cab1eb88ec3a645f08870b438286c16361d9b04688334413222b8c9817c79dc3cbe1da11c2a4bf3e2c9233d3066849f3e73ee33f7140087f343e5a172d0e968870c11f2340f1b478794c459e0bbd0eef85f7c559e3acf8459820fa559f1d1f04878dd3a459f0b990ecc8786452ea27751dc785b0411a2275504c8879245445374f9527827bc3dbe3d4f041f4cd3e641e0c711c6c4f53e2c3a16c518a785b7c3b4609a319c94c53e12461fe30bb5856cc2dd61e9304d185b7a549f16df1c278a354761e15b30bb58f03c107d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b0635829ac2b661db305d98542c11161f2b0ad587fac2ad608eb20248340c3d261ea305b2820ccf0924449841085cf2f0930c090b0e87ffc167a0935157685b2412d940498bcc9f9442c3a15e30ff1874f417ca0938b3c4d36243d0609830f498794c1a06164d2f8487684fe12584104678a1dc199d4d89a45887b0c10d60c6b0535856cc3b660bb30ad587d2c2ad608eb2f44985442c395e898eda875041042173d0f5189e12cd1316350ac1922c43d861db50435856ccbca21ecb117050a262c3a7889245887b0c10d615b3065585a742eba6cd0bc44c7a0c8e1158899a9782872d1131e17042b85e5c3a2e151717c58245afe1324d118c857c26145e0b6f0ba787abc11ca1da53e5051c2617be1fdf0a879542414061e930bc18573c109a09a1336885a5c198a20770437554262c3a169d0655856cc12d6176b3e588768413420d0325788cdcc3cee16970f2787d34482616c50b268304410de0b2f1d568c6d2e413161d355893bc417be1fdf0a87977c42d3a0cab0555856cc3b66174b0465821ac12d6176b0fd5821d418ea1ec33e5882c4c12064af119b985754146a24130a8a827141086086f27c8879dc109a27cf0b4b577c62c3a59f1245887b0c10ea0c6b0535854f4a96159f18b0e878f42c7a0983043a87a4c2d9609530bd9833ac2bc54ef18b75827ac2b660bb30465821ac2d566af1bfc887b0a95e30b1319b9833148ea162f184e1821ac18d60a6b0ad9876cc176616f305f98542c11160bcb0f95832ac2b5616eb0f8587d2c2fd60acb3bb893dc650a65470bbb8c26843b421e7705ef87f7c2a1e169737988545417ca0c15066285b1410de0b2f0610915c2eae336330ed28edcc438145718b0e876d43a820bc10be087f04104227d50a8d9e9c42d3a0cdd04a68f8fc636a15cf05b08fc02f4e3161d048e9f1443d063d610ae78593440ed42718b298328c78e15c718b268d4bc18394c71850d820447d4154718604858743ffe08b304e18815448f2086b0635829ac2b661db305d985bcc17e6150b0515878ac3e560cab0eb582dcc2e5617eb0565823ac3a9a1d350b4e8337411ba16d50f6a892e42bc6151505f283054138a16c50662854843a421e210f1a854d42c627a510431876b455da0bd30fcc99942d563161d050185d7416ba0c752aa8922c2f9631e93131f8774c2d8a15230af1552c63b660bb30ab5823ac2bc63c0f3f28522c611960acb0ad982ecc2dd60a6b127687b0ade63161d045998744123a0ba128e882c4c4d9633730ad985bcc2a16088b0b2587b2c17961f2b3b18878f42c7a17e30fb5823ac19d61db305d985ecc3e960a6b0b658270c3b6a09030ea085752ec630c090b0e87b0c18d60a6b0b35876cc176617b306398202c3e161f4b0ee582b2c11d60b4b0bf187f8c2a7a1da30e9e82e8c12a61e230aa9876d43a8215d504b485f04bba27bd11a209ca8415c23884bde8c30242f3215390fb2828243d9216e10f0685dd43de95dd1860487ffc112a0b393950927443dea17750f0687d242ad949d18604826242dc151d1933492a82c3a3161d386893344162666d12768c5a744c7e2e4b065559b462c3a24b9316882d743fc60ceb0bd985b2cd9a162d184e1829ac17660acb3668c30843b694cd18b0e87a4c66e615b306558f35c2d3a1fe311b88fc82e1a3161d0b75827ac2b660bb3043585dac2d5637c904e155d4667823e310ff851d462c3a5d510b4e82aac2d561db305d982dac13d6086328a8575462c3a0a0305ae8d3e42bc55551846585b2c2b6617b30b75833ac3d261dd30af1545467c9215e2b0a8c54f482a315e33f28c254c2a455e518f61821ac2b660bcb0be085832cca33fe904e482422f4a30c090fff82c4c2ea6086305d68cc8414121d6cbe28c30242c3a1fff0b4e857542e7a0ae30f518768c3d2609030ba9856b411ea09090b068a382ff23161d063a8bd7410e94f91863a96e443e82321d065551e462d3a09830f4956e462c3a0c75043a8ec843e82169d0aa8878f42ae639790f6153646ab226f11057b556461812161d0a9487e8450a609c30f6197244852215b30b25832ac2dd621dd050494a442eba21590b4e821d413060acb0f4987d946e6552919f78828847611429185398232c78255c918b0e9924418ea08750bae88562c92308cb056585b2c2b660bb30bd9887743ce60cf31b8185542fe231db704e29bc462c3a2253142987f8c13861ec304a982d744c7d6b1184e2833142f6d73118f0e8744c2ffa08030b5c5f4464a1215f704598df042c820ccf05388773cf2233d1312095644619da1fecb488c5a7413061ec2b888c5874170615830f498fc842d395e1185de9b84617321d9905b487c842c8166119c768221a8c23151b061d89472b42308a105465a8463c3a62110e895c8462e8e7c111ce8588463f8608230f095f046118e0ac70a8d87c6c150e1d5b060e82f243fe1781190e88546c3f36095b061d8761c101208b10f6095f82bfc31e13048987b74154577e1a5d087a4aafc334a105cc59f863c3a1d13052e8597417fa08030bdf8753c144a09b30f9698d8485c21da523708286c18360b5b0b44833b4183a0c8705438786c2a360b3b04ad87fc4101217b10b2082b043d821dd8a370c2e6c2cb61d3b040498b843bb21ec1045858b86158208b0a170d5d8417b215d90b609638414360b9b0b2d9138610121d6904585638618360b5b0b2085a242f621ff104ad8546c3af60a870f2a87f24183957618e9d82cec14361e1b05ad8796c2af616891a7187fc2c6c31fa532b082f6416761e1b0f2d8321caac32221040459586189209490404828745f22095aa4b0c27042fe971618a8d8231aa2c31e1d052e859742f7e1f7704d987cb46782151b048d8256c3fe208091699991843d361d9b050d82c6c16b61687173185a2298c32d330ff85d1863e5a1e76aa30c7cb45e21646186248bf3a88c308d106688ec8c3fc23080a430c787415060c0d185f830f43fb17fa18e8987a6c3b360a1b058d82d6c2d8e0b7b1be585a22b7430a1b0f4d8b4ca9743) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x155b066387fc412260a71059085af42dda1e8ca33cc2024f4f3165b0aad8756c14360b1b0f8d8261c14760ac72e3cc787469424f290489876642b7a155ca23cc748c3efa1512ac3cc74145ada1f78a43cdeee41012095b0a8d875ec3caa7ce904269fc629f736af104e15dee617aa1640abdcc7ffc2f1a363f0ecb5eee63ffe09310a9885924189215df291c8243c3bbe17df0e8f9b4e4e3b2084d22dc596e686521e5ea2dcc78743a266e191a518287457226ca90f2a85904110e0c870a8d9fc6414361e1b052d87bec3b0e094705a38df043fe21e3b045d859ec100e16c7059d82fec2f8e4de9059082284947257390f6f96ce43aba155d06518af842bca16530b2185ae478e20858ab9cc2454198a49a90ad79a3a2b67309ef0f0e8b24ce2721fd70f4e9d4e43ec608592dac5b4e6131a34a31ac95d4e63c3a24110e89831643dca16531b848220c181971398b0e878743a26155d0651828f457c2169d0b29832ac3ca632ff0ad9898fc18063f04a51cc7874dbb21d12a91cc78743a2616b70b0f87efc2b1e0a5f2cec82634dc3234a3050e8ae44c8c21e550b208221c190e151b062b9fc6414361e1b0f7d8761c128e178d0ff8878ec1176167b040385b1c2f8e0adf059082284dbb37c990b3a855d410b20c5904ee87b9484e159d9a76c821e418ae71d98b2699182a3b3159b0b9d875ec16a209d90f9c879529db31e1d0e899e3a4189a6e191a518287457221e550b208221c190e151b3f8c87cd414361e1b0f7d8761c128e1ff10b3a855d43c7608bb0b3d8201c2d8e17c7059082774f932155d06518216457c23c710b295ed66e1d21652adacdd66443a2151b048d87e6c12b60c3b0f5d87eec3df61d87040487fc44a3a6ca92f2c925644bc64c18a4acde864c4b278e90b448934cded208b0af2cc338c9ed27859064a9ce84c4b216892d748934c3ef208b10f608a7cc692562598e8982d6c19b60a1b0f8d8221c3b8e0c1d050e823b469a178598e898978c2d120b5b0bad8336c14361e1b0f8d825ec110e0cbb0f3d8301c3b8e1e55060e823b42ca61e53384c9e2649b32334117a18228416427c98a6ccd03a4116175998a8497064dc3234a30f2a9fc6410121ff1049885924143a2b9104438546c14360c3b0f7d8761c1176167b0403894742c827b19045082c849ed21e5f3e4cc78742cea157504ee8557457c21f3d284c5126619fa2f14bc4cc33142d8a68e919a0874bae13351d129945426618e21f210b5c85792fe331d130b2d8256c4d420a1b0a8d854cc2d8e2972bd8cc78743a2608090ff8824c42a6216490b208287457220c7104438546c14360a5b04a38231cbd520b5b045d859ec122677e90f9e94fa4132615e4b70cc75ec2ef6151b0f8d8256c3d0e5560bd0cd706443a2151b0fcd8256ce832080920f482a0411615c1985248552456454c199d1885a22e8331e1d0e898246c12b60947046397aa42c8208090f0987a7419a67568bff4c75ec150e1e550fe487fb2efd31e1d3df48784c3d3a0aa2bdf4d7aa4d2d2151b0404859248ed153e9840487fc4dcd2556926f482c842d714de98f90875c2ebd30ced062683074110e0a87050d8546c100e095b0b46857243fe141e98404858143c261747050d9dba618360b5b126985a228dd30947046395482b5d30809297487fc295d324d30a9885a22a5d35e691be058ba63ad21da50a825f3a63ffe15deae74c242412ca3b40a674c594c988216c6aa74c546c3af609c719da5e3a6117e4f69056f5a3a63f5e0a6f21945c3a618da0c4d15c8583a619d21640a074c7b04126236b114f95bda63d8229f2a7b4c7ad4865177698a8d8246c5a6567699a50876628ed31d130ebd82a1c138e1e55162887fb2a6d31e9b3cd08286c130e34a0aeb4c2024dcd21ff0a6b4c2df4122575698e9882a8aaad316890eb8824c418b678a10b205a5a63c3a165b0ead8286c3e36098705639daa2bcd31fb135d45b9a614e27ba8a734c756cf4d21f1b0ebe82b1c12257a698f0e8596c3ab60a1b0f8d8261c158e155d0fbe8244ab8d31e1d060d85c6c14361f1b0ba382e1c537a0912ac34c55347f816869846397aa43afa0912a834c5b1c138e1dc7050d8546c3e36165b048d8336c10121ff13dd4c590410e26ba9849885a2297531747066382b1c14360b1b0f8d8306c130e0a3b0ead85904afc21ec104045e6a63d420898acd4c74442c1969a9861285ada93530cc50b628235c66821756a0d4c29c42c817ea9857e855d2bd531e1d0ec38231ced53155d048987b743c2546a98f0e82cd416da16750aba8307413ba08870aae9f2a614360986ae54c7cd42c816ca985b6942a299531e1d061d8761c118e4f291a508557412c60912a454c7e1417ca0b84a854cbd1c16da21550538821c457661688a794c7874afc234a1041e8544a8e530b6d2e385eca63f4215290fb85aca6118a0984a594dc4846a5e2772a994d5b2416267828a194c58743a265ec90a9287494164a17250ed38203c15de1fef040f8287c3c3e1e550459825ec2af61d7b050d8786c2a360bbb04c382cec18765829391482474af917229ab6482c4cf0525c292ce493b22b8530c0335588780c109e0bd904d0830443e2d7829a76885872b0531e1d04e2833142d8a69c9043b876bc125e155d13ea8246418e20944abe4c7874147a155d34e494744bb920c0306818213c17b20c11378887c5abb93161d04e1829ac176608eb0bf1854f440aa59c984d09bcc2d39309c5066285b1410ee1daf0497886544fa95ec984b382c7ccd914ec9a7b88270aed934ef12ef855b26e1a24cd0b364c777c8d93161d041f822ccc5e2720929a485bac13d615b305d9821ac12d6176b0b5587b0c3b4209a10f4196d242d3a70d10f01833142d8a0bdf0fef8543c3cee16970f27821bc165e164d103b88702b693161d048e9b5242c7a4150a9a4c58748512091d33449d5249a916d4984d0945229a9309a10b4b5d52610a251492f24985242bee15910b26823448c22159aa8a4c5b14de616149af2499e24198a6f30af24c760c3d86) (ReplayFast.packedGroup 6 0x15130aba875d4137a1fdd0aae58d56537a1e1ca1aac759413917d558f0e8744c12c616633aaac55743a461652b2aac5ef418fa6b11372a8747c2c3a090f0eef85a74195615b30bb99d952dcab1e77051685b7aecab1e77043785b7c3b627a558a9485a8415e16a558f0e824643c325255b07485572c4ab1e1d0fb4823a4910a155cb62ac87442a36091b04ad9ae54b0aa24d33c0856156c4b21688b42adef94fa2a098d10e88546c1236095b0f5d87eec10121ff1214a822cca52a7e9539ca9ae563caa25e31ae55ce56e7426ca93292996542c1e175f048f8237cc4b24a150b44596562f1a0b970fcb8225c2c2e62590b4496ba449a61f7912495fa56177217b9043c9d854a52a469539d085a5a8d2b1e5512f1889b477961517364a8245aa52b0c950ee493062852b0adf0bc69885418ad6c958b4482d6c1436165b04bd820243fe21e55357294b92912b161d0aaa875543ede1f1f04cf8247c3b6a48b1046582b2c2d9615b305d985ecc2dd60a6b0675891caa62b096f1209830fa862b087911295f4563fae17df048791854177217b9043c85a5c3c9e15cf0b2689d548a425840a88ac7f8c2fc65a210f118268c77716e158fe0820842f097615847c9dba4b7426888a30ac27bcc82a65250e8f93052942b5ae9126987de46925621584a688744aea23ead12389dda2982b54150f6f97b22a82b155f32dc59056109a6ca8a20ac5534b0d23ead2ba88546c1236095b16999ce843d3625e31ce85bf96ec420bf8a7f2c787418761d8714f99c51455bd7be58626887442a36091b04ad87bec3b0e0b47040487fc4d95228f30b4496ba417921dc90bd88978c183a164104438321c158209c116388286c3c362d630b3a87d8c17f61ff5117882c3456f56ae58fd88306478161688a972c5a2416b6175b050d8786c17360c5b045882a043ae164e58a849fc942e661f33045985c54d8ca7ce9393285adc2c3e1fbf05df8563c2fce0a5f045f87a4c2dd615b30e959d99415be756504ad8546c3af60c4d2e0c9fc643ca975658f0e820243fe209310b248313471fa2b910b208546c11421efb0ec3855d42cea1dd5178a5d9963d6a46c90fff994943e9a1e2cad32c78742dba17dd05cc5c996109a5c64a932c744c2a920c6512d687fb2b8cb5c1929825b1963a261fff04c6992942b7e66a505af90e942a620ba504048596c3cb6095b0ead939a414361e1b0a8d87c6c2d7616c70add875ec158e1e550b19961e4c74b0b230b2950e96cb4a4678bed2c5874f3521ea105f48326418d2169cb2d2c24c42c920a49228287954f40a098705c38286c3e36165b0b7d85c6c3fe2164104509faa2cd4b63250f4d8566c3b360a1b0a8d82c6c130e095b05bd82024126215310b2482924f40a1e54b252d7064dc3253050f2a9fc64101264612d128315c2f1a0adebf92c744cba4a0a490aa4831941012165b04ad8286c2a3616c705438594c864a7ce8b192c2634af714325847687fb2fa4b5fe10f0e57496ed0a56852b629f3a4b24a65258b6f91496107e082d0f2f56496dc4a164904048596c12b60a1b0a8d85b1c3af657c4b712c3134dc320a1d0f2a8221c143616c733e256896131a6e191c7e87954fe3208090ff8824c42a6216490b208ae44143a08a105908546c110e0c870f7d8761c128e0a1b0f0d878ec1176167b040385b1c838957c58f2a99f16ed8a08090ff8824c42a6216493f629621411420b210f268ae44143a151b04438321c3df61d8704a38286c3c361e3b045d859ec100e41c58be3928e2fd8b1d131be082b942a367b58bb62c3134fe3156c5afa29eb14a58a1e54bd62c75ecdc8a151b04988256c101152c58e899131413267e4504988202412b6151b3e74821b48ed144c58e8987ffc2ca6674504988202412b6151b054397512fe8b08590b5c57d162d8e5069050d829c4ae8b165b0ff859d163a266d450ff88596c12b60a1b0a8d85b1c150e16530fff97516c90a15deb6a2c7ffc14e21641060d8286c2cb6088704048592467da15deb8a2c5864784151458b0e8770c17861de2bf22c744c2c667644b722c25ec58421d7abb22c744cb88a1ff10b2d8256c1436151b060d8241c3af616410f2a854cc50f15c458fff829c42c820c1b050d941142cb6088704e6820242c921fed0aef541163a265385050d8596c12f61ff10f2a829c42a6616410b0d8746c3c360b1b0a838781c57d95385860d8581c120e164105a6829c417994d8584c38761c170e0a1b0a8d87c6c2cb61f5b0b8d975a2e30b17df04f78777c2d2e096719788573add0b164125d49c412ed0b48792b42d4a14f9d16685a0428318c9ad17a858f0e857942d7215bd19705ca16157a0b44a942c2134a609628586268237a850b39910f0e5f2161836171b050d87c6c3fb617472f025921618da33eca242c594c16461d04ac42c590475b21d70a442c746c147616410a8c87662810b1d1304c99efa42c660a330f2a875ec2ef6151b0f8d8256c3d0e08090b2487fb2a60b6e190f2a9fc641012164915c8934162a367505861d8761ccc0965058f2a9141612f61d7b050d8546c130e5604b882c306c2e360a1b0f8d87f6cbc0b0b872e3c5b8163a261533049987a32ac0b0c3b3302c231cb8f14605859082d42f40b1e1d0e8987ffc131a49f9320282d7caf724af90acd858cc2a3646e90f4e97aa2c80b1e1d0e89900143afa6df90b19826f42ca623ed0aba500163c3a1d130aae87df4dbf216330b2985b1c3d8e09c7050d8786c2a36165b0ea38246c6f821ff120d48238adbf34e690489971a43fe20cc70b2082284163609fb0aba527e63c3a1d130fff8264c95f20b5f3bbc82f1c2f8e0a1b0f0d8306c3e8e1641223c955e42ab94af98fff85e34af721d970f4d8566c1436151b060d859ec100e1f070aa38256c6f8216410ff8857942d220a71045085bb43d1a1643047197aa2eef31e1d21bc855743afa55790b208306cb8d20a1b04de85bec2ae943798fbe911e46e120cc70eba9d5e6163609faaabcc7874116a1d7d0aba85bec13f60a1b058d8201c3e0e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7704db98732ce5b0cab0b55856cc1766177304f99f432e65b155104a887d844b05432db4e687d6c150e0a1d060e821b42d12721105e48544c3fe20aa30f2d8786c3c8d512d8f0e8256c2fb60c3b0ec38231cb26a5ea90ff8855742a260a79041e856643e42722d8f2285c62a45b1fff23e69a0b4c4423c5d0ec785efc3c3e15bf043f82bdc15be08252be65a0b63ffe0a0f067785a7c2b3e1f9f052f831dc3cfa0825048f95f363c9a4dcd30e651f363ffe6bcd3ee685a7ad79b1fff31108f1742b7e0af721e6c5cb415bd7dcd852f831dc3cfa7e4ca6e6c2954500216c704e3917361436151b0b7d90532d39b151b04a38231ced9951cd8f7d93352c39b1e4d2a6a9cd34b99a151b0f7d9a332ed9b0aa30a8955b363a2616b306598594af59b0a1d1a0883032d59b16f1057895434144225f30b7950b36114a0894be66c28842ee15ccd848d89be42a361f5b04e39c754572144cd8fe29fcd2f19b1e1d224c9a3363c3a1d750aba8775417aa40cda0ea85572fe9b091b137c8546c19da1f5b2f269c3a42d11474d8b798972c2b663372b5a6c27142c5a3f38b9a6c7d6c150e09c722ba8ae42fa9b37e13eaa575362c9a5888b6a6c297c3cfa654cbaa6c5534c36a4414b2a6d35d4f3e9454d84e2879f49129594d844a8aa1466e1494d86269b934a29b151b30a6c7bec829b5af514f95f9362e5a091eaf26cc7b43a256e4d85438a054ac99764d8fd285a22ac9b71b510e85993619524ed4a326c5c443f06160cad26c302412a2155104708fe72a49b1f5b3046589362b422527044c5f136b2221688ae26c30243ed633b90ed987624149615a4a226c78743ad239f105cc85a642aba0c190f6e972d2809b0c1b048d8286c2a3608870fad979d2af1b161d06559a4328f1b161d046582b2c2d9615b305d985ecc19560a6b067585a745ad21ec2a6c6cef0c2b75758d92f68a002ab1b08790fd09cf528b1b718d0aae858642d721f3d0ecc5c6362ed25a650eec586361436151b058d8306c12b61d9b263082022ad1b0b6905f087f628d1b367906465ea36b36a1e1cad46c22f42a896a8d8b268564411a21e9b04cd8286c3c360c1b045d82cec1972448d050c85902891b0b6905f082762b11b0c1926f45a236602a1e9aa446c30ec3f0e16fd0f4c58236150e5e74a046c744c2a4a1d250f2a5bc363a260aad0b5685c3c153e1d3f0f9f87fb49a0a0a86a586cebcc16a1730d8b9d9bad43f4a1fe105ec5f43615e2550d0b785b43616a23e513a825d43618326c34aa86c3024186226c8a286de9e42fe1790d853185db43b99690d8e9a85a72921b0aa90b4b5c43610f209a12f069803463ba520caf06c7c5449da16eb0ef5856cc3f660a730465857cc2aa20875047089442a41b700d186a85bcc13e615b305d98232c10d616ab27dc590363e2a24ed0b75856cc14e609a104a85c036d9ea0950a806c7cb4f4f1600d8b0e8232c159648b10ad982ecc195616eb05358270c2c06090323c85afd6c9ca6854a5fad67d43dca1e550fd285a243d220ced041482d44856a16d91104597d669426274a2fac3044e1e979f5b2729f452b3eb1d130b29884ac10ca16e52ada85a2283eb53691d195fbd614aa28010b638271c1436151b0b7d8a7cc189a5af58f0e900d419fa0c3d0eba54bd62a3621d133da9c6d2f9eb0903249a87a4ad9eb0a730f39855cc5e3a15b305d987ecc19560acb0f359abc2e1eb15910fa8543d62c3a7775245887b0c10ea0a6b0a9e8c6b2eeeb161d2cf8878f440a947758ed882bc2f6eb161d04e298dd42d3a163d04c19e5d2c6eb161d048e82d7410861dd30ef1535d6c9ca7be4babade4d45001557585f085902caeb0a1d22badc754183979758f498254c3bc569758ac8832e292eb1fad06065c5d613861ec30f018f58282eb084d2a6a999d2bceb164d373ac307411da0ced38da85a22cceb0b6d060e8221c150e0a1b0a8d85b1c118e62758489931d42a257c758a8d82a1c138e2772a63ac78743a260a630f319d55288eb081d043685a24612209910afa85a32a0eb20213a82581d618120cab0b55856cc1766094b04f98dd247a0967b598c18b7b499a97bb5864b855342a3d6bb58e89914143caa0c650b2985b1c9a6a09c6aedac258c16896db58f60859029b6b6a550ecc5d6d63b42373caadac7f84a3b20b5105b48ebcab36b0a190b0c94952936b3483044b5c6d672e61d12a8dac33e43af161b5b2308fab2836b1543061d87e1c7cd96eb58fad82aec2d1216e50f4887ae28d6b174705638286c3e360c1b05ad8756cbad162b5afa28a002856b536905f082d42b96b1ebb0edd87de42a0974b58b79918d42b6616031ab95e2d63a261f5b066d8546c3e363d910ee398e92816b1f610f285fcd695d20808af9ac79e4122d6f358590968429e6b0ced04c8885544d4217b1040485934183a26f90b438590416360ac10ecd85d42ba6b0b5b0fad934d61436151b0fed85d1cd26945359e9185a22f26b164d1cfb564d6187669358ec3971e2926b15731afe87ecc13061e6b0f615f8d614f215790a8b5b8d6f3521ea11ec95d8d6f4f258350ff8598d6109a28f2a31ac58742de609f30ad982ecc10d616ab3488588d62aa242358be087942f86b0c4d2354570d62a521770b61ac239412894c358e8987d6c150e09c70b448f4d43fd958358fd88dac4995148358aae877543ae950358fc185c44167140358f0e8246c18761efb0ec3855746cc6177d0aba822d43b7a16410ae085662e7ab0a573eea9b75487ab1d15216a5f7563ee2151506785b7562ee608f30679856cc176617b30655829ac2d964fb8a4eac2714fda971d5a06a8744aa3ab157930ead9394c42941d5845a85902fdab24b93558891e2ddab63550a8953b565f063183266a820243fe2151b0fad82a1c57220c1d0b2482f242d1142d58f8a893b42dd62a593210533563b0e08c733aa553563a2609870ec38286c2a3608870fad8271c57220c1d206ac21b43f5a37910b445bd561a061f58a7aac55742faa5ca8abaac2fa42d3967558f0e98d54d0d2) (ReplayFast.packedGroup 6 0xc090f0e8744cb106165d05fe85ff43ffa080306298294c3eee1d4f0412879e4fd060bbd32c18546c3eb6173b050392a0c16c20bd905ca82f04ebd22a62b2c1c246c12b608090a888794416c20bc10b2082f543d827c6cbf41d9a0c2a36091b04ad830ecdc221ff0b341c30243eb6173b05039720c95071e510f0882c442d1a090906768b7f2b9070b610eec82f6416d20b9521d65920e148217370f269620e106e1fdf0e8999c0c155a16ad0b87875dc129e17ed0412879e4ae07514d054359c0ea606080f04db87bdc9a0608250f3c91842a6074c033a8190c0eb99a7d03a6818546c3df66e6ca681c271c91f975038e89854942e4a08770427820943cf2614d0a8d85cec2a221e5105b082f6413b20c030fd4875a4104209c30497821ac18d615b30ed985a2c54862aed05c58799464ee2932a601c744c177a0c7d3110832ac155616ab0f55856cc3b660bb30bd9821cc3fe61d8b06458742c2b16179938fe854942e4a08770427820943cf2614d0a8d85cec2a220c090f2882d843c8209d90af0879a43ad208210ac48c904125d71fdb0e697334500216c704e38286c2a3616fb0ec39a332adfb0a590f0e9e874ca3a70fd0baa87d5414ce1dd7057782a7c173e0c5f053b87934195254fd8b3a85bec3df60a1b0a8d85b1c91fb280139a65c3f6fd7a08b32a5e972f461aa7d7d0fca83154195216570ebb821dc3eee0cf704db8749c47421e4d31bec2d6c8b9a1f5abebec3024fb7a5abd0f30825843ac20889064487b9c17ce1e4d2d3e8b4f4e2ea086b0ad9854443ca217610fb08242410421d6515768794ca6795a7d863e9888419560aab0b55856cc3b660bb304a582fac2fe60c8b0be5822ac13960b752d2e8544418121e513af687d8414da09090410875943c720b391520879642ab21e831bdc8f1dc2d1a1ee3227685d4c135a2010bedec774417a217090f8485cdc156e165705f887934104a095b13508ac8c2a361fad04f697932fd7b0af7065f87f9c3d6e1d8f0bdf8787c10fe411cbd5ed73349c395abd84599357410aa0a550f5982acca97a44bd2e5ec29cc51e215b3065598882a97b09f3300e8b782897b0c4d3eee9dcf4ea3a0c0905b0831442ec21f61048482f0410421d653d9e5dcf63a26080f0b878263c99d17b3da99e948f43aee0877067b93732a67b1543169e895cce2ea1e590aac8596410d60c6b0ad9876cc17e6088b1576826ac2fd675ed059c829b47ac21d5d0b1185d4c15ba09ad056a85fb4190e1e1b05fd8311ce47b16830606548f6177a17bd063e988847caa0aab0b55856cc3b660bb304a582fac2fe60c8b04f59d7b454820b390f1c829b43d261d430f2c822543dc6175304d685fb4110e0a87050d8546c1836095b0f7d96e72fbbb0c090f0e8744c2cba0bfd0ffe87ddcea3a0b61062885d843ec2090904108759489ba17bd063e988847caa0aab0b55856cc3b660bb304a582fac191609eb152082ce43c721e930ea187964112a16c5066287b8ce6b944dd969e895cce2ea1e590aac821ac18d6166b0ad9876cc2f66088b157685fac16960b39044a8f5842d8a0cc50b119cd76155e156f0ba98cd04135a151b0bfd820329abb1e1d29ce82ef4c4420cab055585aac2b661db305d9829cc129617f30645827cce73a0c4d0fef93cb4f4ba165d262e5e976d4ba4f2cad2ec30848c996a5d8f0e931742b521da904079cd34104a151b061d8566298bb751d0604906b43ec275ed0484829b4178208210eb2830743c7208870543879641436151b044a8306c12b61efb0ba296e762c82080904e0875d2e73b4d9d0e8954e765a7a2de114789c5d410d615b33f4e53676155a16ad0b87874fc3e7e1fed0f268221c150e0a1b0a8d8306c130e461cbf4ec30243c3a1d130aa182fcc111616eb1d70831ac3b6609ab0bf59d47416c241ad0bb087d84ebda0909053682f0410420b490eb28abb44ae60b3906268794c1a061ea50b2c87a0c7ac20c1d0eae8588c110e0c870ba982b7414361e1b04d682b542d360807062387e442d1a1ffd0b419eb32ea3b15110f285547612861e8cb28ec7bf42dce0b37064787fbc3b3e153f0edf85ddc823b0ca90f2697334104a4e1da6e69d876e69a54d50a8d918763df678ccbd0ed3074177e08b3171e821ac3cd615b30fd985bcc2ae630d5399653076b03a0af70b2f87f9c3d6e0ca937f656076803a0929186a8957413e6601d9e4498882803b305d122e9888451e16fedbdf68c17448ba28f1311082ef4fbd97bed84948c3544aba09f305de82ecc2d5662213ef6c32fca4595ded84d99f5b42bde59ecbaf6c30243ca21f61048487f0486a959eda0f682f9c156e0cf70f26832a4a8d941ed8626878743a2662ed052e859742ffa1ffd0f7385cdc133a1d930fbb832a49f5952ed95d083072c5db1e1d207685d543eaa0a670eeb829dc19523a6d39a6513b6100e0c07050d8786c110e1ec713b9543b68f5a736cb076d1db4138540edabb6832a42cae09b70e939c5b44741576da7369c6b4d6d9476da3d68dd92f6db16b90b4a856e2d6db69ad31368749ae6db0a73178e856cc1a06294abeb6c744c155a16ad0b8782a7c3a7e1f3f0ebb87934144a0bed2f5682a1ae2db0b5b0fad8286c2a3616fb048d9b9b63b0e78cca736c310414821dd105e885c242e6e0ab70b2b87934144a2f830bf8589b6144a7c7528e65f1b63bb21ff50f9d87c6c3ff5746d857e829d2a8db0a253236da844118e151b05438287410da7210b836c22ec19760a1b0f0d8221c2eb61ec732ba53eb6144a0afd219692eb4875947ad8b0e87b0c13860983105e52eb617aa21bd0eba9d5e42ab543ad85e085904ebd234a2b6d6c77ac3f6615f320d6556b62aa241ad04a8516b62d560bb304f9906b2d35b54d531aa98732e35b09b70f26828947a0541ad860487d847f395ead8a8d94732dd5b1e1d0e898273c2c9e1eef0faf8337c3c1e1677063c82894109a417516659593410da151b050e833ec168e08c704438321c12260a1b0f0d8238c2d8e0bfb0f4e8594c106a0a83060653cb610ee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67b2bc39c7f5c107e09df058f820dc3fbe607384598a254df66167922895becea4c615cf05e08e254f9c567b3a5d9822b42e0e151b0acd89cfa976752b3054a85f14c7671e1d0e898d4bcf26a273f05b687a6c1336081d050d8786c3f5a086d060d82d6c100e098704138d0641136179b0b2985a243e6216710ae489224641e16410aae833a4536952b38f0e8744c6a5e212f3c9a89cfc16da1e9b0acd820741436151b0fd6821b418360b5b0f6d8776c100e0987041385c1c2ca616893ef18264413ca23d90414892242ce2155d0b2085c6419d21698be99cd4bcf26a273f0612884bc3d36099b0acd8766c90a60a1b0f0d8546c16360c1b042d82d6c2d760bbb0b3d8201c130e16470aa38209c15b60c7b046382deccda616410b48950caf86716410b5a8ff8c3dda088cba19c3064b0655433b4199798c102215f51d3c560ce11ca1544b419c7874afa634a12bf0854643c321f21065085574aaa66e05276955f4e184a6768b3e9c57bc13be0bdf0abc9574ad7a71f510f4d8266c14361e1b040382fec191a1eed0bfa5374e3c7608bb2f515574e163e08370fef95b4af3a7155d048c976d2d3a709190aae5274e11d2172305825474e11da1e430f465074e3c7608bb3fa257b4e6e121f03060653b4e11c6083d0b0955b4e2a1e4552b369c78743a260a810bf09ad4cf1a61e552aa99e54c12e209910676820743f5a165312448557447e257e0bc69c78743a260ce5057285a2412e2165304368f6d4166209c10bbc8b6643ea61f030aae8258ce50a1612b5a9c55c4aaa60c9536a985a24ff420ced0fd682072daa7150904368a7b42bc955538f2a9e54c6831455386129a54af2a7086d05248f6d2d2a748530f0e89cfc425e41f50f4d8266c2b360a1b0f0d8546c18361ddb04c382fec188e1e4704638d284afc21d99352a82f04641e231d0b2085c6419d215c10ade8584c64e2497505515214e7c7e212f0a8d8246ce5c540538f8a893b42dd615b30bb99c98aef2715790612941d2cf270afd06128244af7270a5514009a2343ea14b9385b699844e2c5539384c385572c72716f304798782cbb27374931265b64e106a0bdd04065d64e184a6504aac9c30947a05659384088d9428b271e1d0e899a24cc9423e3f0b298546c3f5a091b061d8761c103a164118a582a4414321e9b04cd8286c3c361e3b045d82fece9260859065c82a543b3271451bca5d24e18224fe5054182a54101a170d04dc5a24e3dca1e1d1f1f8546c12361d870b208c52c15220a190f4d8266c14361e1b0f1d822ec16760cb904dc8216414864fe5060885574132a0c830bb487f62aa2738bd165e8cae28a27083f20898573ab2270cab0b55856cc1766177304f98cae2822708b3144a5f84e2b227c12af09c5a442d196e13850d87a6c4e7d7613860885a0aac271f510f4d8266c14361e1b05ad8201c2d8e0bfb06469c7542fe97c13bc099340c89da67e30a8d8323414b60ced150e5e04e143a28f329765a04e143a3dd9044385a1c14360b1b05ad8766cdfc708d1066883244479157e3861299b8acfc708870b438286c16360b5b0ecd87d44102216890b728d062fbc7636304565778e1022086d1b3687d443e1a081cb2f1c302412420ab1044c82424623a0a0ab8f1c58742ee60cf30ad985ecc1956090b064c8226410d25754b371d07d4171e3e3f0a8d9ab8e12360c3b3971c761cafc234a13d4687662f9c71d130ac887d443d36159b0ecd8286c2a360b1b05ad82bec100e16c7041385c1c2d0e2773045682db4103a7763843687eb42d1216530b728922458123418a5b1c5b1cf0420a1b38c058d8e3a26159105b68207410da1fad0b448594c2dca23d90f218922445ed69638fac85d042eb171638a968de82a2c751d90a8d830ecfcc71d8722265798e2a860c251a5095f843b327a8d0a8c832848d1a0a8d04768250ae4c715b105785498e3a260c1b0b0d8246cb99a0a1b0f0d8546c160e0887060387d6c138e28013ad15218ee346672d0ff18ba6c3c461e9319779be8e3bd615b30fd985dcc2be67d0ca3d1c279c3e6e514538d1823da974771a30ff18788c1246263f1c548eae445d22b492a865d68e115a0b6d223a820743f5a16530f218a2542b9d71a385758942c3f660a2905799d602bd470859065c5ba8e458e2747060485dac3ed608eb0575856cc3b660bb30fd985bcc2d16178b0bf58752c15e63749305187a4c2aca15a3044a83294121216b104789428ea36a1d84b051c30243c460aa5048185d4c2b5a5ce8bb91d948c3c39572391648cb7c3c460aa50ff185dac3ed608eb0ad9876cc176616f31def5748e2a4a1d250b9282b3cd51a084eb291c76a45ea94523b8919d532f2470cdb147987c6c3b8e2800b891c215450023ead0ff896e842d8d5e238e8987d6c150e23a1055685ab417d946238ac88a04af447722332c08c52cc5867da0b911cc52c516e646112385088e15e6624cbe11ddf0c18aa0a550bca829e42af2739d3d5e820bc2f2e0ae70e9b8223c2b3e28f116f08c35460ba16a12ef69bd0aef870bdf3ae155f0e51e25dc2b3e1daf0c2a361f5b054389e82d787091b061d87bec3b3215750eba83284ef715dc38b508c172db8708d10b9085902eb871d1320e182ab42d5a71c339ce85fb410aa5702b8e1c59543f2a570305f65070e86061f9531be88e82dd870ca9041287fc2ed87082f2c6155b0e101e170f05478263c136e15f726818209414f24610b161c21b4143942c38fad82aecdcd21eb91f9982ae42b920c192ab45130e195616eb38885630e3a2608253d5e82ab42d5a0bcf0bf6829e4ae055f438a8d9340ade8708392b7e98d0c3dfa16e7059b8323c3fde1d9f0a9f876fca6871e4d218158d0efa8643438b2f9faf2fa8708b32a5e972f461aa305d0f5083134a48617810fc08210411120c890f7382f9c2d021d090e938329c104a1e7935219990e2a36464385438271c50022772b521c7e6c12b644e114f95490e3c3a1d1332419310c3cba17932c415310e3c3a68430baa87d5415de0a9f05cf953f2d087) (ReplayFast.packedGroup 6 0x57e3306dd85cc96c6273f14009e04c3d36099b38958286c3c360b5b0f1d8201c104e0b3b0e899f78c115a0b8f062c82db4103a1fad04368594ceae616892246827943b4a63b2b8adc744c155a16ad0f56874fc3e7e0bcf04a7830443c3a15910fa887a6c13360a1b0f0d8201c130e0bfb0b46820342c8655a0b62dc277c13de65eb059987a5410aa0a5504d982acc3d66709b0af795e6ac0b716c70ee38aa5414361f1b0f4d8336cdfc5579bb38d9cc6c3b42589b290d9ae6e3c3a1d13109789cfc3d36099b0acd8286c3c36151b060d8201c2c8e0bfb06238256c3f0e6e9b05fe85ff43ffa080304ce85e74b0356e9b8f0e8550c5002159d0fce85bf4836a0b99294d82024c6561ff0a94dc550c3bda15ed2a4d859042d220a19065095472a93715430bf082da42b82723cac4dc744c19ee1f770b295c26e3a266deb3d0d8255c15ae09d70e9b822dc2ca66e130b6359c6e2d8e1dc7050d87c6c3d360cdb116c5cc6e3c3a1d130baa87d5411aa0aef05cf8317c3b3a16530b6387b1c3b8e0a1b0f0d87c6c3bf6084706038336cac36086d04f685a2413220c8cab0dc550c2fea761305fa5e86e2bde4a1aad0dc23a46a160b98a50dc2c7cc436521b85479dcf2c4371e1d0e8994fac17fa17fd0ffe8200c133a179d0bdf9afacb037273f231187a6c2b360a1b0a8d8306c16b61ddb057d8201c12b641b521f5857b43a5a5e133e195afae3eee28952311820baa7d779350fef8a00287d71ff12d74977ae3e421718b6f5c2c3c3bde0c9f3c9a89402cbd741eb0587877bc193e093f059f98aace1e6476b0abb507aec1d650eb3d758203c15de15790ed0821dc104a41aabd75c7874d6d61e1d297585974c55552eb8f0e98aac2b521da904c782e7418ba4d030a8d830ec3f0e15430abc8947413320c250b7e543aee1e672cab075dbeacc2d6556b3db587cb42cbe087f0ec785efc8ed7157938955edae3c3a636b35b5c7d5411aa0b9f062f9c1aac6d762ab054790caafad76a11043f575aef2463fb1040893cd42d11556b8e89854943a4a080f05778207c143e1e1f0f96969aac2d71d133535854943a4a080f05778207c143e08770f0f9c3ccb4d715793ac95a9aea8d655ab387987ddc19ee09b7057b854b489956c6b8fd28276298d70cd118ca9a04aa8d71e1d0faa82354173e0c5f053b9c3cce0d765933c91913b42d120991067683232df571e1d0671822cc935615ef36d5956ac3eaa08d504eb82e7c18be0b81053b8feb42cf27e12b6d5dc3cc3eee15793e95556ae2a1e62aab2d5c221c2d0e0a1b058d8766c9ce549ab85b893aac101e0aef2625506ae811a097b0ebd9863416f54eab8f0e8744c85560a5d0b2e82ff42ffa1ffd04ce85e74b69662ab8abc992aa855715793e959c2ac18be659312388a3cc630164abaea689cfcb8e2086d0f4d833b473a170aba195878742a8633c10a8d8246c12b60c3b0fc392ca42b3a1f9d0b7e82094dd861d9905cc82024c6571f2136da50cae131e7722be95c7874b2561da905ce83174136e1f2d2325514ae3c3a6d930bfa564ae3fbe1e77058f9c4ae3c3a1d13139f8d4bcf26a1e9b04cd8766c14361e1b058d8306c15360b5b0f1d859ec15f6080704c38209c11360adb059d831ec17f617c705bd9fdccd796081d3425823b419da155d0b2985a2418ca081138e587bc42be2093112c7879542c8236b30af25af2e3c3a1d130f7687eb410da60f30b2985a2418b209e51a0c8922477c609f10f78855742fc26acb0f2a5c72e10da79530ea45872e2a4e1f2d0bf35fb2e1436151b0f4d87dec3bf608871848820d4bbc57acb8b5b87cb414ad6acb9af88e6d414c972cb84b39e32c3e5a152d0fbb829dc19ee1d7704db8595c10ee44cb8abc9f4caf19709ef1d67878743a261fd728a5829742cba0bfd0bfe87ff418a60a530b9b826742f3a1f772da5c74b42af20825139f87a6c1336159b050d8786c2a360c1b057d8201c11f641b53e1982a042d220ca1041a9292aa2971e1d2d25876a42aae080f0b8782e7418ba09b70abc9192e104a7a4b996c906d2b4971fdf058f9f12a949708d123469af4c3d360ced26385f12ef09616d7043b9312e2af208252a25d023412f64b8b05bd5e12e106e6f8b041f5a12e3a26081d0476833b42ca6168904089e54cbda56f8b8f6f9762cef171d13055685ab4103a1579044385a1c97170a1b058d8306c3b36438b84688bbcc19a15d8b8abc828346a5e212f3c9a9b42c3a5a4c0b0eae878744e7e1e9b04cd8566c3b360a1b0f0d8546c16360c1b05ad822ec15f6080704c38209c15b60b3b05fd82decfee6155d27859bcc42dbe15b504129bc2cc9e61fa9267985dac6ef215b31ebc8542c11160b430f018f5bade1708251cf853c2e2b9e60f30b2185864104a081d3dc085a642d7241d30476833b415b20cd91b1992182da176173139f87a6c13360a1b0f0d8306c16b61ddb04038209c15b60bfb3fb99b82cfbc61db6b705c744c107208ad05b6820743f5a086d0b299d5cc2d120a8104f288f64c76624890be28fa044e454c0b8e9689cfc3d36099b050d8786c18360b5b0f6d82bec100e0827056d82fecfee662f321f9856cc12d6176b0ff18744c2b9e16df307994454103a23e10a9150fce2c3a1e2b0f95832ac2b5616eb0b4e9c7cce132263f0f49826d43d464448b8f9c744c3ffe0b130f298594c11da081d0436983cc2d121dcf05a48279410521da3049a875b4196216ccb179c5b7c104a54f30ad985dac99e72413288a89ab2a9e73a2f0b0e593ce2cca1e6504378cd3c52ea0c712aa95c3ce16e209ef35b9583ce3a261eed3bb15fdce13221691159f85a242c82086d3ca98752413823bc9040e5adce2fbe67d3233987bbc3abe1f5f066f8783c2fae151f22395d5ce3a260c1b05ad87b6c2d8e65a10b2085a242ca616711570585ce160e1707050d8546c2b364e738468833442fc2081132d0519ce3dbe0bdf2939909cc12ae0ad73239549ce3b1e1e1f3239509ce3b4209df058f820dc3fbe150f0af7981cac8e71da13c39511ce2af2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9130a8985c8c1646155d3c098318c7e2947678f0e85d543eaa16750a8f52d9e14f21eceb9b3c29e42b9d5367b6b3893b4bace0a7929335759e10724d66b6b3dbe8c2dd54d678f0e9499c65e241670baa87d542a3e167524b3c2bf42df61efb1501827ea82cf4d030a8d87bec3b0e08c7266a88c8c6942746704898544c3cca1faf3ea69e04aa4cf1ecf3e3390c0c139d7c678bc695642b8cf171b1a8188df298cf1e43055c5d19ebd8e42ccaa33c29e4c18d64678f0e82144944e61a70ed482ea412ae1ff705878323c3d1e1e0f0aa699e9cee46559337bd59e9e3e3255930ec7855e4116658690a8d830ec4a3a0a95041285f14136e1df721939469c2bed65a78bb582bac2b661fb30bc582bccc64e6b28a8d3dc1b4d2e961a78f0e95a9c2eaa1f553753deed42a3e1579133655a9e8a4e17950f2f85534954d5aa784129aa9e184a0af6a553d61a42a36091b0f7d931acdc4e6812ae53c744cba9a5c712394833b411da1dcf0ac88594c11a20c6d14905c29e3aea15752f9385704187a40ccaf93d5c9c13320ca10b205dc9ea64e1e1cab93c7874e64e1d750aba826642faa4b278ede85572e64f44990f0e54c9e2e6a4f54b193c5be411e1432785dc95c8afa4f164d3c935749e5f161da50eb487f84a2c5552784e7859e4b04d4527a3138797af24f083930935649e1236151b2b26887443dca3a72b093c5644b0825d4d349082342dc4f086d0efa85f8448e26dc30b3a5189e2a9a5a26bd13c5934ef255a278abc945347f814a278f5a85f7ceb8d5227860d8246c2e360a1b0a8d87c6c2e8e09c705c38d2842a267d5504895609e129a5ccd3d115209e129a3e3eb813c5dac3ed615b30ed985e2c10160b8b37f285abc2f8a1d690ed290f1c5002348b0472875bc59fa09210ec250f1e2d8e09c7050d8546c3fb67e62bae3c777ce38d55c7b2509836acb8f175934b1825a2f38f086b0535856cc17666392b8e3d531cf9d151c7a87a93b24d5625328bf63c546c15755ec784a58752c2b660bb30b79823ccfa1946c78a8d9eb1e12365ac7861d8761c858d4ac7ab6687952e58f0a91045c8bacc2c8142c78ecc9ea3417315cc7848d8af0c2a36150915595531e1552164d3fa35131e12360c3b0ec399da4d4aa57e0b863c566c3eb62af6b063c239461d940c78ed09218afe8f1e1d2a1d85d14b30e0c4105208774417a217d10b8487c242e6e0ab70abc9991c3d6e09c50b62833142cae1f57066b910ec2cb61e5b0aad8286c3c360b1b05dd8261c2b760a3b27238988c2ab94e478f0e823a44daa0b98b323c26cca48e1657046282b1419ae62470fab5491e3e5a450cb123dd61c2a361d7b04e391e1cf08e08fd04749274c9b1a0b98bc23c78742aba09870ac38286c3c3609bb0bdd9de1c3a8a1e550bd28f072ef0f1d13064a82b94890947878e898246412c60b7d05a282eec14361fdb0ba387a642c260b2305028ced2eb0f1e1d0edd87eec3b0e49d33ce95661e3a264f070544854943a4a0b250bd38203c15de081f050f97c1c3c3e09c50b628331410ee092f0ed7855e4b90e21c321c58f94466815c878f0e8306c2c36171b050d8786c3e361fdb04dd85eec170e7f070aae82464b51a1d98bf83d686c3c395f0784d9855e4a8954f078f0e8744cb80e0a5d0b2e82ff42ffa1ffd04018314c3dce099d0bce9681c19c609b30abc996aca2c208c50ab789cfce2c664ab0f4d8266c14361e1b060d82bec100e08fb05fd9f0cc15026f35041a8e3643fe95a078bdf827142d8a0cc50fbb855e4b1f61e952c0d5701e3c3a1d13247d8797412ba1fc304118308c3f260be70ace87e742b260b932e7d826ccf9f60cf7046282b1416de1eaf0abc8550cc5f6152d139f87a6c1336159b050d8786c2a360c1b05ad82eec15f608070b23856ec11f60c473a198250cc5d21683237d82a043ed216b50a82832545dda099110f051bee2c8208350f0c8551419ca168904088b662c5f76a1138b08cf02f9f71f2d3236573ee10fe09c50b628331419ee1579302d9a3ecb1f721c332555a3ee3d2a6b9aa47dd4dec13660b1f3bbd930ec3cc209613dc95bdee136e09c50ec75ddee2ece170f065f827142d8a0cc50ebb8eb543a5a36aca9bdd75ec2ece170f054f9de2abaf77bbb05b8971ec10821e6104b0875842d0215810abc87d443d36099b0ecd8286c3c360b1b057d8201c2d8e08fb05fd85a1c4ee61d130e96914ac3f5a1eed0b299cf6c2d6a468cae3dc7874a0f60ce30b6283314163e707b0ed482e7418ba15793d255c1ee438651d4a83ddbeecff76165f2e1d5feee3e5a75bb2bdd5beee3c3a1da92a308763aaf7761d50aca975aa8f775f4319a05eeee3cee09c5046282b142af251bb22dd9e48cf0261687058d8766c45b175bb8f0e87d5411aa706aa2ddc7e0410821e6104b087f9cb0761f50a8ddc2c7c3c3a493b291d856a43b5217a90f4087604173a1df70ec782fdc2a5a78bb369d9bcec2d8e1ec7050d8786c3fb60c5b0f4c825c418260ce50aa25e2ee1776593b050d8204417361fdb04dd85cc43d320a1305825bcee3a266d3b359d855142cc616530bd28a6145d796b3b8e898325415ca0ce50b29825c4164627ed042d5b4ee168a094504098304c192a1e9926c685412b2770bbb3f6587eea92771d130f30825843ac216810ac087f9c3ea2152d0f4d8266c14361e1b057d8201c2d8e08fb05fd99f6aa4777c3b33d9588ee2af250753e1dc54b4fa655c3b8abc9c4acc9554c3b852a99c6c5001543b8ab3820dcfbb5443b8412877c2f0770a250bf8560ee3d36159b0ecd8286c2a360b1b04c385b1c118e16871a508adf2efb717f133218256acfb7452b0fd687bb42ca60c8d0b5a9cf6e11da0c430b4658f6e3f5a0a8304065f76e3c3a6c5b0edc82ee42f727edb0baa87d5411aa0aef054f82e7c18be1ecf18e885644ac257edb8a87878743a26715b2c6d82ff42ffa1ffd04018294c133a082f12688753ce61a151b067d8334413361e1b059d82fec3bb21ff505b4820d2b1b748db0fef9c36a91b75d230e895c36ecb56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x153705cb8a14c1585634f8feb87874fc9e5d4faa6a9340c6942151b1b01944b412b615db046390a141012704f04898781454e1414f853c82e3afc9f6bf52b279d93c14f23008bb27c22ccde21564f862b822ccde62547127789471ad49f1db904129eadc2a366c4eb127c2634892e151b0f7d9313ad89f750535fa5313ea89e1696ba27c7f443b81544f8bc69613ac89f17550faa9d1b42a3d584f841291d9c2a1e678eb827c7874b26a1e791a50944b412261e9d0ade856643d821ee8b3c7deaf43cbd478f8bb587dac11d615b30ed982ecc2de60bab0f39829acb49a732d2ac75363e3f061d650e9c5563e2e0609c2b2c7d2ddc2e8a17953b478324c15261f97047b830942f8a1fbf0b57822cc2d4247a2bb47dc23c10f20b150b8a85f942e2e0817050b8265c172e1dc5061285f14162e0c570e8b9f5dc596e48630fe08208411e265a70afc87f8ae11f600f04c69125c2a36091b0f7d8761cb61e0a1704db829dc2f1a78cd0b3b56c3e1812580f2a8785b443da216090f048255c13ae081720db9e33417ad550fa30785c5c192e1e1704cb947dcac1e1dc5061285f14162e0c570e8b9ba8c974678cd054b5583e3b424303054b5183e2a52178d0b509083cd81e1ff704779e3342ddd420f85878327cf19a155eb607dd03c1166540eba07d93dca81f0c250b2f8763ceb860adeac07c323c3b3e0b970bc69e3342ebd600f8b0e91fdc13fa15fd05cb85ddc158673770a94959da8fef63f70b8b87edc2a5253f706129e1daa7ef16a1363b58fdedeee41f7064b8785c142e099728fb8309418ae474d1ba485f143a2e40c729a182a5aa3ef08b306128315a83ef46f704db855dc14ee56f704599aa9aadef6aa704269775a8def1529287b85a84c5ee0b0f064f9fddcbeed62f7b373856cc195616eb2b3b8eb84ab2278f7327bd218cc6ee3c66bc7bc30942cbe1d8f056f82134eb8550f7845985a84beee6576bfbbc213480ed5f778612822fadeef0c090b6887b443c120817052b90f542a527eb734d452dde109a6876b9bbc2e5c2d421776b1bbdf5dc86ef09b105785f5de15e61fb3057585f8c83ae1fe2aabbc2b14d599657792768d9a4cdcd79778f268783ab2ef6e770ad9829cc10d65a4d04e1857cce96a09031a545b9de2de616eb27735d9de189a1e0eab3bc29ac3cd60bb30fd9823cc2ae67ae6a53bd130c3d8572778ba38331c14360b1b04c3828ec858d6c778ea582d2c176617b30479825ccf5cd7877860487894508568778a87827bc3dbe63b6a83bc761c118e6ed4a03bc7dd4a9aa5ccd26818546c3df678cd0aaf9ad34457224b912ac91e342b66578d043a58ede18126eb70b6887b4413ae15370f9b8205c14ae43d5043c854a4fd6e16b720db82f5cc36f21fd289b506de2f1a558cbf5bc2714c52e08f0b75bdef5c122a15150e8a9f2dc3ced46b7a8a69eade3af60a8715c8830743a26564d10e8854cc68e57cb784e282314158a59370bef87874816e17550faa8767c192e165f3d9b8547c92ce746ca05bd74dc9e6e0bbf3d9b9275a9e6f1ddf3d9b9339c3a5e75370fd75ecde1812178d29069b3d4dbaa2ddd0aa88562414427b28ae9bc315c162e1d173a9bd53549a0634a10a8d8231cefad5937b21b8325c18ae4a37058b544dea39a3183057e875d42aea151b05438271c57220c1d11d685d1c143609873b93528dea9aa4d033c098d2842a36088704638286c2a2609130b639f552c86f1fa1241b8597c2a3e496723b3520de93ae44970a8d9c75c3b0e08c70e9787ebc694277d78a898244c2e460b231e0e5ef5e2fbe63d6adebc33ac15d617b30fd98242c844563d78eef9675c3ced7dd7a8e98238abbaf0ce332eb859dc2f1a32f126c85975ea9aa732730e65e75e61aa5a4cacebd875c2d421696a4ebd0c0c15bd71d7a8e68546c892d61d796499fb5a83af0ba31d1b5fb5ec92e0801316b8325c2cbe152904598a254c52e48630b7882bc4156209b1252b58b5e2d2e1529386b9335c116674d6a66bd5d5cb6ad74d792769014c2dd6163f0ad9891ec2ee65ae72ccb5c35e195616ab2c89856cc17660a730bb9827ccfcae0af0ababc20e4512a25093fa69d872b6af7197272b85dcc11e662970ad982ecc2c5e16eb0535829e4b24e6e4d0a8d87bec3b0e61573076956443e9e28cb056f5855e2f1a78cd056f5f95e18120ab12c0b824229caf16f10578856c414420ab104d89c15c90c64a57be2b856cc14e61d732c0b878c2f8af0c090b798592c12121d892c0b879cc12e60bb30bd9823ac16962cf2b82bc30242c5e163f0bb7829e448f608e52ccb856cc2de6150b3e86824243f3209af0f44856243b1258171de5859cc3caa1db30ed287c2c3e9e1f5905ac8780c7431599785398d5c4fa060adeb8cbde71cad2e08f3067982ecc2f6670970f398242cdc695697860485bc415e20a2104909978c11321589238b8782ac52f177305798f6dc2b661fb3057587f8c636e3cd6b24bd225c2d2d44978fad82a1cdce958978ec38231c434148978a949df9ae12f1d8d05c69c05cb62e38bd2a8982bc443e20bb30f399605ccbc5471785d9879cc14a15b17b30b85dcc3ee608f30679856cc3b660bb30bd985eac18e6080b0f398242c193208990490820042c3a71e30ab482fa42c421f5d05288330c2bc208430fe989ff2cc2f624d0505856cc2de60c090b7882bc4bb26160b0f05876cc17660b730f399605c12121e31046482d0414a1581786048562414420a50b80bd9cb4bfce16f10578830c4cbc55fe7867985ecc12167da4bbf3c7874f9ce79e70baa87d54c7ce178d0a8f9d1b454da6e4cb1f3d9b9c2b6616eb12769340c2a361efb3a368547c65e25590bcf3d279c65e256e70f2f5279eadce61e70bc68797ac3cf66e70ad985bac49da55910f2f53b9eb49a7cf5178e55b9ea5ea614cb373c29cc2ee67ae784a896b9e14420af0b573c5e442d114ae78435879ac2b661fb30ab99ccb2f9cf536739b38cbc4a9cd4ce798c197d0c99a954e78f0e8744ca9aa4d030a8d87bec118e4767266a874bc6942) (ReplayFast.packedGroup 6 0x1f5f0eaf8547c3cce0cdf363f519fe181243bf299f85dd43aca0b65048487a4c11c209030ad687bd2d8ff084d318f9340c2a36095b061d97844dd85587fa43f87cb48799487f8fba9fefca0ff09b32ef68757cbf7d7fbfb7a182b7abf7f4d3f219f92f3c3ebe1e67342f82b7a8f7f0adf0bdf821fc3fce165f065f94efe189a63bfa6e691ada877f17110fc18794412a208e10410830849d7e15b304a5821ac2d860af50481966a4b29a1fcb0ef287ecc15165034a75fde2fc181176bf8f0e85d543eaa0b81042e8547c12ea16fb04fd857ec14360b1b0f8d8776c2ab60cc70b1d9bb0ccf26722d0ecc5e2fe2de6150b0445824242f324d8ea85fd14fca47e0894a05fc30242f32164f0b9698d0ca67e1d6505b2824243d2608e10481879442c7216c2a99fc544410423a40a19fc744c3f26087f329f8337a9a7f0a9f0b2f8547cca7f1f2d2cf6514fe18121de50eb282d9412121e930fb08340cac7e1e51061c858e43eb22fa50b61558fe2ce615730ed987ecc3e161e6b37aa828e42d85523f860487a942d4a1e93048485e0c16221e510f2c875647bbe2bb90b61560fe3a5217290b44520fe6f7216c2b81fc2294112a0b650f3287a4c64ee0d030f118afa42ff157df8fff876641732471f04f4989543cde08af0f3282254768208a51bdc8e482dbbf1e1d38a28ab7c173155df84a582d2c2b6617b3065585bac2cd660ecb8efc5bcc13e615f30ad982ecc3f66086b0b55877acc44260ecb36fd7d7cced27adf9b10977aab5bf1d1337af82ab42d5a1ead316fc21342fda0887064382a1c14361e1b0a8d8306c100e0bfb04ad87fc4101240df0b2082b0492c140df85908228419195f5f853c9ab8adebf475f04d999d7c14f2709eb3afc2ef4d0bd475fb1af82ef414f2084d318f9190c2a365ac6b1afdf47cc93e0a7935fa5757e8abe15c3045b87e7c3b7e2d5d05175157e3a3e6a5f2d2f8573cfcbe15370f9b85adc3cfa289cbf2fc5874423a7a5f044e827f42bfa0bbf0f3e8ed72f4bf17df14c15697e1366425eb52fc7ffc157e1ebf0f1b8b5742f9d425f8feb9317ce3095c5faecf9361469414c5f8fff82ef4b0be0abf0f5f8d5742f9d585fa7cf9a17e109a46432e338d80c953e54d50a8d8256c2bb669cea7cfc744c155a16ad0f5687fb4109a088705438286c2a3608070463944b46ce20912aecfd7d149b0a46b5313a5d67e6ac209a1186a956b4171d799f8412855e4d7e9699f8b5b8315ce33f549f1e2e832ac2d5615b305d9829cc13e609a13ceb55a7ea98e1796b34fd531c3e2d469f8ff285594c1461e92b54fc58b4eb8d4a9f846382b1ce422151b0f8d82a1c3ab65560b64fc564462f208d0ba4fca3543ced549f84d0910bac93f09b3298f99492f13f472932925627e2c9a793522929729ae13f084d30e75427e98ce22b2b04fc5534184a5a26bf8fc2154500225ed27f253c7e10d616ab0ef5983b2ce3f16a123c751c7e9b6a0b98bd8fc30ec3b0e29f33993936d2e63f0a553aba54c7e10aa62b4b18fc246ceb1a4f4ebe8fdbabc16660855052a8a00413660ab30f5985b1c3d8e09c70ee38286c3c36151b0f8d8596c3fb616fb05ed8301c12361d87066d9707c131a621f0bc691d9c4a3a678eb10fd1dbcee7a79350b4b5707e2c3a6def0ee182f0c11260c93054987cdc3d1e085f0e8e85c4c3f7e15e30bb5856cc2de667ef0fcb9289c8c4e08deb3f7c21e461aa431523c78237c2d4208f7399382024858e1d991b1090faadbdf1fd73af7537be2a527eb6baf7c7b7cfddd55ef84e2854a4d69a64ef2148892e43d8609c30ad991e3419567f90bf77c587491de09fd0afe85a4c191e1d9f05df8230c10d60a6b0ad982ecc2de608eb3c77821e461aa64ef0bbb97d14b5d25314b277c27142d425676bc77c2e5c944e46270baf523bef6de0bb9043c91dbccede6f6f3ae385a5adedf09cf0f0782a5c129a7820b3b7c9474dcdd476fb9b787872f6df1e1d25379e9bcfade736f8baa87d54192e4a2737535f5beee7a656f0b4b9289c3cbe154d2291595bef2de7935050b5e5bed2de7935062b5a5be138a7e6f38b7c768493aa54713b6494ca2fcdf7ef53c9a82a5adcdf4dcd0aa68a7cce64e1d993d468545af4df1ff704779e4d42e2d4a6f84f7946bc9f5d526f84e28a254c52e53f733739e95490c6567731bb85bc42b667c57253b87b0c13860cab0bd585bac676e476d3dba89b2cb8994faf8f0e92ebc2eaa1f55046a950bc2a3e084d231752ebe4a3a5eaf0f2f9b3d4a41a75cf186a90a44782615b30565922c4195616eb05d9829ac138673cf041f546be163e09a10f2f89474bd5f1e4d3c665babe3c3a646732c782dc42fbe624f2a97990bc3b520ba904ab87fdc161e0c8f0f0b821e4ce5e5f2f388682094ecee7f2f053c879e42bee1ef714788b78419c230d5211a5fcbe8c227ab6af97ddcbc3c1e797726975dcbe65e2572f842695b0ace5f442f04269c1b4da5e32f129e79b3d4a41a15f70f089d73ca45e7b6cb697c783c9a5f5ded37a195b0aaa5f1e1d0baa87d5411aa09d704778327c3b3e0c97043c8213489da4d030a8d87becf85e462f3317d50bc2a3d462fa9e79b3d4a41a1e113ae782a34a45f30d50f41922c478257c2f84d091d9ab85f0c030f4182fd4e3aa088caa17c7934a9f9642f84269773a885f7fcf0f8a893b42dd61deb0ad987ecc14e615f32d265ff3eb2ee30d50b79857cce96a15b30fd9821ac3bd677e0ade7c7fcc3b162d92a5e7d67b4fd7973cfb6e785872a79f1f15127685bacfb9f15b321485773ed49e45ceb6e7d67c4d562169cbae7c5bcc2b6608cb18ee5173e104a4f4f0f6f9273ad39f6ecf04045273e13de72cf0fba97b3ac39f64e520e7db154192a2ccaaf67df08c3cbd6ecf9a508544c1226704f289685c8c18c678b522665ab3e3a5e47bb0fd75cb3e3d6a7b4f31a787f5c3c3a5d4f35fa9633c18ae0cc50b6282c5c8f761d16ac67ccbc4be86095b040487fc414f2162f3e8885b143a6208cea7a7c306c694626f9050d82f24ae897b4f8b0e827f42bfa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9120e850c559412ca1e93048487d84dea980a198bc8334556421e4913aa67c861342f141065585aac2b660bb30539827ccab5997218fad875ec138e583f256361c86134290213ae794833b64316975610bac862c5a1e76d590c234419a209910b4888e336643a521519074c863e360b87399378c8614f242c6d190c28b4b7ae62970ff185f8cc49a09a30ed18282c2b663cd6c690c7874e64e1d750aba876643baa4b26d290cdd24145a16f30ad985dac3fc617e304d18768c7775c921851685a84f4aa59132c0b8dcf3224315ef5090784863e86e280d090e048418aa75c2c090ef884e73a4302df10c2954eb85de218bf68595417d9ee21850d877eb5c431fcd0b9698a5c3cee7a550ad8910832c439221041b8747d14420967048798a5cfa3e7a5556108edec2b62095ec510c259da441f2218e89953a5ae81d2218487ad083244309670e8f820dc121e7d1f6610ab0851841dc218604828241222a0c0d610c5e34ec9dcc21fa109f47b184328d50b3b7d0862e5a1e76da10df47cc52e7a550496856c42dbdc42184878747c12ced820dc10d289c192dd821c01085e34e3be1fd748107208615ce1d372b4fac0862f1a71df4810cc3541342eb4178a070086944e0816c010d289c2d2dffc18b969afd37f831e1d048d8256c18761fbb0ec389f550f82471f063887864117a39f1126c877c30f831e1d048d830ec3b0e27d5238f855743c322f40c5e0ca354d7e9f3c18472830652681d3c185de879f53b82172d1a0970f06f58e151b0acd9b27b7b83151b6ee0c2134f56d9dc1c6e082634c50a1d1f4ce063706f56e631f0a8d8256c2fb60c3b0ec39eb1cdd8608090ecc91c7cf5bd99c1cb60bc705138253bf054b627071e821e5ef8e0c21e5ad8262210b5582ecc13e616015f60987342dddbec1a9df8593c17ae09cf186a90bfc198a16c504269ab3bad8353bf0baf65b0610727ac70a8d9eadc189a164f05eb8599c2ebe16ef0bdc9c77c2c9a0a97186abcc03a5830839478064b063cfa7d1f0b16b0b062d2ed0c10f3b7f306110e0a87050d8546c130e16c70463997d319835a6b5c607d3062dd609eb0ad982ecc141616ab064ca1d041131f8c1843c8d5c371831fef0f8b9023410f20a7916ae82b3b118308c504377c3062af25c78d860c25e43fb1d0c1bccf9927cfa3de0c1b4e987663418315e1052870306130e1d8705c38286c2a361f1b0f4d87d6c2e362b32c7a0c2aa48c4df7418ed88f58b6e830a8305fa75d0612367b1ecba0c32ac4c160aaad3a0c3094c475c7418f3e9aa7b0e83161d0e9082fa42f6a0cdd0b4e7ad06fb9e0caad5a0c22cc3cfa1f752af77cd062fbedd40d9a0c2d843b4a2e6cc9a0c744c12760abb0ebd8271c10b2509f0f2a7750618122d5d7d20820543c2a1d151276b8a04c81a38030b75877ac2aa215b30fd9821cc2ee615f344a08562414425c34c4a0f3a041811f141a573983b4a1da095170a0db6b42aa1a1418f0e82fb4110e0c8705438286c3c36151b04038261c17f608c71a508544c122636710aae8fb843fba0bf4fd20c2c7c2a1e9a40ed20d89d447799a418f0e8744ddd021fcd3d9b82ef43cfa3c5d053e87ef4195616ab0ad982ecc14e61773046599b9c13e609510aa8955dc2e8a08c50f0882d84835ad8410bfe820bc14f23190ec20f86052f020bcf3acf8333c119e162f0f3c875a43b4a44c704d982e645e96151b102e87f6c474216db0ebd82a1c138e1e89050d8d92d33019781853c9eb1c2a361f5b0b6d875ec2ff60a0705438271c3f8ee381065f85dbc474228010472a6603c70309b30e89b3604155a16ad0f56832342fea0c35056a82ed39b031d1311d0a6604192a1ee5047285b942ca61e2f0fc785a2418da0b231e386660618121e553ca985a246bea0b490658824242b127b28f0c0c744c2e4a0acf0f0f876bc14f25f5f3f639831bdd03d6810612a5a039d0309090af08232416825c34eb40e9a052d03083f0f3eab2034d0309b305efbea030d031f5b52407ea06e6ce75050a8d82a1c2bdeaa818e899788d65027ab6f940d788c9a05b281855682873a503f8813110a1203c50308150f0a8745449da38030ef587ecc2be616a12ad66b2062c5a526ee640c26cc3c26174704638286c2a360b5b5240c2a1cbc4627a0c240c5a84b2edf881865585aac2b660bb30539827cd8101c881840a878543a2a24ed1c01877ac3f6615f36040c5a84b49980818581833859e0215b30655988845e3a6234e780c29ccc4698f01a9a18273ccd42151b04269340bce031e1d0baa87d54153e0b9f33176ec06189a7ab6ed80c306c2e360a1b0f8d87f6c170e6ddef980c29654002622138ef832ac2b660a730426bd404139e1f5f0eaf8547c3cce0cdf33219eb1bea031e1d7c8085d543eaa0a67054f82e7c18be542efc80c744d1202b101055685ab43d5a1767316f624062d4e0a2f3b616c4063c3a1d13620087a543d66ac014b0082ff42ffa080335e18546c3eb60abb0bfd82a1da40234d30f5c658063c3a154331df85674d786151b0fad824ec157617fb05438291c10b21683311ab480618120b610fb08242416921689043685fb4101a170d0f8687ae358031e1d0f7382f9c8c86151b061d87bec3b0e7145241a71007c0021ee705f382c248c86151b052d8256c18761efb376187664e28a7c352c46780063c9a67c2d000e0004bbda4342c000c744c139e1f5f0eaf8547c3cce0cdf056f9eb1c1366151b2e9a940348a0a7c852ecf9eadc12760abb05438271cdd860809393b8216412261513337f8594c19a608d30f2a9ffa43fda16452ab4828641722090d0b5c59bfe3a261ee5061990b0ab5ff08391aae9c3fcf9fe42ff283f91efa85ff74ff31105f3fe3e5a172d23e682b7ce9ff0cab0b55952f4b97a15b305d98252c13d650beb87fdcdfc14e65cbd0ad9832ac9efe1f2d35e653dfe3eea7fbf04d9977b4ed7e433f0faf8757c3cce685eb9bfd61fc19c662212a5e8c17419560aab0b55856cc3b660bb30ae5821ac19161d0b04e5827ac2f3240bf146a919fcfa86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e50f7285b942ca616890f2987a24a49a1fcd0f96854b4944eb4d14460afd4369a30c0960689872c12ee17b70bbb823dc78ba0aab0b55876cc1766092b04f9827ac12121e9305d887e8c2cda15350b667034614ae7acb0b2694c137ea31fd704b3949343bbe17df67a8c7f342a5a4a271e2e9d6d42dbd97518e89831943da67c4ce3a8c23943e5aeb5104898598cd76a7634f5a8c5d1c14360c1b393b62d46ec6a0c711dd96cd4619c608b30f3e8243c3dbe17df0eefa7544f9d209df50a86754616e209c50b16a15452aa208790bc687e8556819551840b8289c2e2ef9516d906154610a2c740fca8c21e4162ac74116498797da2a2da110b4b85e3412ce764ee8a8de1dc2e2e178d29fb685463cbeca510b2a87e5418aa0aa906548549c14ae0cf70e9387edc3eee09b70b2b829dc10ee0a17043c85e35b6420cc50b629ac45b5220bb6e528c57bd7f221db905dc85ee410f20bdf0fef82c7d1d2208376a28ad145e8a28c512a639927cf33d8c518513a5143e8a315274a286d14610c29450ea28c5c9d28a3150f7228c787585821e6104b0855843a4e16270b538329c104a0b510f4d8266c2b360a1b0f0d8546c11760987059d830ec8b19bf918f3b8559c106e084d0fef8259c13de1fd7058faba45fb221fcd5b48821445abaeb91144e82f7c104a5adef5c8c78742a8615a90ed482a3c173a0c5d0afb820949a060a790a8d92233fb23a69104128543d0b22f1910b4bac085584279110f2785b1410de1e790597bba45cc2185918bcbb20843a9e25935610831e4198a156f04728a64be3237d1f0e9687a5c5abaac210ee7833142d8a0a79063785cbccd92ee91bac6aff035d23178d5b48a3a463f9aa6910b4b6da47cd220a8f3b918785bcd230bdf496069a4610a254c6e348c33142d8a1faf0e97b6a4613bef5e11d678259c107ea09106148765447420aa9065482d6c3eb60a1b0a8d87f6c3b0e1e5f0f3e8243c2c3a8491044987cdc3a3a17130fcb823dc138afee0c248ee245a0220c76dc48fa244f69e162d0bbb7a247d642e091052b8285c46ba87213f88911342b6de09184e2be8434123a4110eef8243d6c220bd7046f82a5c123ecd110fe6bec45ae2279f50b3b75c462a52084d2be18273c183208e56e087ec4618126221063e8278c195616ab0ad982ecc10e60a730bb9821ac13e69911186ab4a042d42155104a8906b5da2389410ac49f3339a238e113110831f4195616ab0ad982ecc10d609f3186aa6444138a16a13373664462ceed3c10ed2875a56222151b5fe06c4463a26093b0b9d875ec138e1e55047282b9418b209cf0b29857643ca60c03241f638472c4209c54ff06d8463cfa17df0e8fb984794220b7104e2858b5f423da1156109c5bbb4230c090b6887b44836e0816e508c7f5da42266c90fe69afd3a4230a170426893c43b6e0c190472b70443f9a66c8ee08ca3ccf02608870f438286c3e36177b0f2a87694174a6ae726e96904610a21ddf0487be04720221e7d0befa8045a0220c7735fa9d5c43f9ac4210627740462c5a454cc808c237c123ea011d7f08797b80231f5b049d82aec3af632352f5167f8717821676f7f0fcf85efc1afe18f3e9531c3f9a92c0fbf0c76943ad283e10f2a8339417322f4b0fed820ec2d120a1b0f0d87f843c760b3b062c9b1abe7c3097b0ebd8286c2a360c1b04c3830ec8e3d83e184728d22bfbc31e1d1097883b417321d99050d823a412325392faf0c7ad5ae82151b0acd87d6c2db6093b0b9d82aec3af60a8704e387f1c4742f0e170f087c3c2d1e158f0459b4383c3c3a2e14970afb842fbed0e0ff70d9c7ca289bee18673854dc172e2e3d0435856cc2de630d5457085ddc2e5affc140d082ef43b4a1d690f2abc884173208e51ca08316539418ae184e285a84acee1fcd785064b863f7e0bbf687068b86116608150f0a874543e2a16b70bf387efc177e0c571c01ae3842c5e08e50f2a87694174a08590b44ba38570c1b8e1841c83165fd42e8e1f14085a843e9eb3410aa87c3870142a7a17910743863a26dfa10f92832543b4a0ba50bd2821642d12165305a48574dc6c2b761405085a5b6ec308510487b1d84109a4e21554071d863fae096745b0a068418ee15b748d0a0204e93e6f42c5b0c27142a521d1f2be190bfc3c9de3618b0eb95842d5209a905938795c13ee16f730638306415721e910f418585c5ea630d30b617958734c2c66158b0a258552c2e961062ba45842c5de96184e2b858352c3089748b085b3b12c30a2748b082a9b62c3081705aba45862a9a326cf0b0ff984c44216ab36c0a5d03fcc380a10a8b8245c18320ab938ef9577c3d0637490f618225410d61f650ad98592b8cc3b86140d08285c3b6e154d14b666987e0c2b86140d08295c18ee15270604bb185ff821db70adb9831ce3be736d0f088242461aa40b4f630c3025a78262210edb856dc195660c738ef856cc3c220909186a829cc8169b8618b1782bdcc18e0c190ec885cb43f623d54f830c54a520c2f3c10b1764186138a97414030bcf042d9d8061b110ab884109aaa80efd0c7955e44208e50672831642d121e890636a9e842d2e87a10ae769e862a9a2435066861e862c3aa9a105de9cc9c12ce0b870f8d85c6dc7421ea904d48795c14023172f1d0c30251b42152966d085adc14be2de11478824242d422ea0e6d0c747df1418da18604bff0415ee0a57063b952f4b97a30d5048482c443ca20b610ea482cc46b25a9a1ce50824043a3edca16f508259d2343fea12a5e8c35414ae81a1e9e0bff03fd430af70b9694efbbd43a2a1675082bdc2e5a47bee750d52f4b97ae6a1052b85cb5a782654cf350c30243c3a090905888794416c21d49059882f042c820c1b0b8d8286c3e363df50fed82e1dc181a2a186048318414c217e72e5e87943b94315296c50672863a261d6904ec8576418921f530b82826ec2b760a1b0f0d8306c10763b8efc50d72f4bb85b8a1f450937bbb1431e4d64509cd33d14362211d2c823c3914316a1200e93883e1431e4d55406c2863c9a) (ReplayFast.packedGroup 6 0x987051d827ec3c3a4643062a875d42aea1d9905cc876f4187a155ce644c774417a2783b0b2b6d2262a521fa106168c1743ce60bb304799c98bf1130ca905548285bb113157975046622615a20927040b82aa511130c250abcbf023611323a17504742263cf2414ec844c744c11a61f530406702263c3a1d134b84adc242aba1d230eea877742ca61ff5771085b1b6e131d130519b8c232e131e1d0b9a85af41519c7098e89913b44ee63aff06438594c3c3608d30fa982fec1019f3098f0e8ebfc197215bd047178c261866168cd184c261c3b0e0a1b0a8d8221c3eb66e74ce84c596c12b60a1b0a8d85b1c3af64ac6da84c336cba6a1f1b0ee395b334a131fff05afab6c42b7df909860487b7c18620a316e108242352130a253326724263dbe0aa50f118a77b6213ea095204744263dbef340c884f782502121e1724a682a5b02137a270f0785534ab25de098f5abd8256c121edf0b93beec4154df6098647a70236c13a6090f6f8785da2621516d304c5934f56e151b061d8761c118e150f78607a826163e150f7e04728263dbe9f21186a85bcc13e615f30ad982ecc3f664f1ec104c5e647c65fc09dee09d41378131edf041cbd4c33813ac090fe77b02722620816d604c7b7c3e32bf30c604c30243dbed0a1044a750262e02adb10b3379026145a7262d204ee024141e1d8f56d8b63c3701398090607a15c33013f4f15678be7c43a3e87f156d88599c152e7d270e899e27c809a164d292697534425e79352e38833b411da64670a8d8594c177a1d87063687b4c8e3e4534c3f8c5f9c2d6e0bbf0fdf8587c18ae0adf59f882bddbb62799ed9f8c7b7d0be20bbd1e2e832ac2d5615b305d985dcc13e637490ed085934f56e151b048d830ec3b0e471f0bb782314f13e4376c2f8de27cfa3df9f18f6f8214410f2aef1052f85f9c2d6e0bbf0fdf8587c15be178d34cf8b574109a162f4f78854a43f42f340cf78c7b7d09e20af6d778c22cdcde2b6f156d88797b6de3179f24dab4044123de6f1fd78926d418ee6d4d048f7ebc63dbeadb10baf8599c17ae08df0b77859dd42a20bbd3110ac5c51b8216ab04c682ecd8d2209f3186ab4b04b5fe09ced678c25542a3eadb10b2f7d3c63d6ae70129df753c63dbe087905c6854a5a501c4f1861896f3b09e39c710fef95cbd31e1d8f1bb3b9fcbb31e31e1d5ab8825542eaa1f55046a8219c13ae0c0f04c08767410ba0c97043cbd5c42a3eadb10bc6aa6c42cbe084d2276998d4f56e4a9f3c099c1b42a36088706438256c2bb60c3b050d8786c10121e3b0b6382fed6962aab10527821653ae29f2105de8544d73620b98ceb8c7454c81a1e113063b26c42f5df5718f5ab9c036ae3817135fa82ef50ae2997104c6a37030ae30c810ac7ab6c4a77e160eccb8f25c4da9a8971048f725c6a77ed170c4b8deb1c2a36bb00d8b8c22cda781d1718f8cbb6c415be08b36960b4f0302e30ce36e388243ddce2084d20e77b9c62a1264e52e3282ef4bb3ebbb10f8c97d7d8ea25d352806bad44cd0a151b040487fc4986a093b055d83124126255690486854343e427b6d042c829643a3ed9313756771c6189a664cce38c243c3fbef47104aa8283cb04df471ea3885934ee45d471dc38a11c4ea9a55270f8cbb6c308e3165f56d8b9c0370e31e1d0e898338d8f621f55066a82e04129a6b2139a69c48444da4a9f2ba88fab4cb262b516cd88594c2a360cd104688296c3a0e0c110f489e434b14237ad0eb871ec6ea9a55277dd8c7c65b261bbb185d283194149208090b2d8796c12b61d5b050d8786c2a361f1b0b638791c150e0ac729329f493bb630bbd0b26a3703db63bd3156d8c7ad566a1cdb1a8ecac3042a360b3b061d8786c2d32099b0abd82d4411721e54dcd8c78143dd1d9b18e899c48444da3b50d4d8c21e4e33dc9b18426ba2c414ee0ca90f969eadceb7678133c91913b42a360c9704438321c168e08c7043c8286c3c3616c705fdad2c555620a4f04d0bf2c53e421733127699034e6dae140d558c744da5621e430b2987eb56e81d2b18546822342f2271d50b44858442fe9fcb185de8f17412260cab0ad9829cc12a21e1125c99f75b69631f15186a85bcc13e615b305d9821ac2d563c5d0f61970bc1385e8b1c4588325c2a52c0b0c458c2144155215913add92e4c3f9acdd12513702c6192e08790fd0b75037e631fff5e9885d143f2a0855061285f14b54e16b70bf387efc177e15bf04d7a2cc418ae08790bc69c67c3f4215290426b7503166308516998bf4c5ba61d3319ba4827cc176616ab1e2e9289dfa631fcd2c4f6f4c7ea62083eee98d289c78ba1da133966b4c6129a55c6e698ca0048d8e09c6fa98f64c4f9d223a10fad8546cbebda531846282b143c5d8531b2bb99b9c7bba7b36ec98e10c4f9d209b304b38777d62618931861fbf305b861b1318befb44c63faec130c898c2dc4f65223dd6d08704c6592616970bc6b98c55c621fcd2d6f879db5c6374613e8f82ef4109a59271b0195355c641e6318fd0854a51462ba3129e79ecdb74633c5d0655856cccdce1d150426be90314631fcd5ee08761c69421d870463b69042d8e0a1b044388ef5b863084d38b1670c6195616ab0ad982ecc10e60a730bb9827cdf18215511b81916b512818431842897d7c2a36159b0fad8276c12760abb053d875ec150e09c72b66abf44f9d1a03185629f43380637a792e2f820243fe25569062491813dfa30ac137426bf4765a21f25064ab5f44e8c2524cebe8c744c16e2c5d151e883065a7a2975129138594c97eac011042c82994157215490f1987fb3a7a31fcd251382ef5cda1a3d18feb949343f9a152d25138259c10de17df0eefb374678bacf510655878a42b6617730b6f876848ee9c5d18e8982454118a0ac579689289c177a0a7d73688269c12de1d6f0f178f1743b4a17a5065585aac3f1e16530ad982ecc2ba61ff30b858742c13d61f990f498340ccb8de6d1860c876643fb60a1b060d85aec97eac01126e985de415221e911ff67cb463f9addc0d968c744c3caa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cf0b2783094bebe151b0acd917d379d3cce905549289c3c1ead3104e7733a6152eadb1062b7d3a63cbe1edf56d8ae3a419cef8e9042885e34f69df8e9a51382e5b71d3a69174748259d61d1e8e9860487b7c2da21ed176049eb2b61d3083f50749d18321d31db7053caf4c341d316976074c54a5d71180e985338775c15de0a9f062fab3c4192ecf6984d9a17231ed3172d6eb47dda6165a8168dbb4c75dc2e5a8168cbb4c2cb5bad1e769e9b4bcda514d1c7698f6f82935564230c1107676da62a36c010cdb4c32fc13666f0cd5b4c7ffc2d7e09bf76b47cda63a7e1f3f40b474da63ffe0bef040f8287d02d1c3698acd87d6c88c1fd698acd87d6c5665dd698fefbb5a33ad30c2556b47b5a62acecd68d6b4c338d3cd1cd69be74820dd02d1f5698f6f9f5dc136208f0cab4c2864aae9e5698fd287f84ad1a4b0cc2b4c5c6da642db00dcb4c7d6c11b699698a8d82c6c3b0e29f3399398953e2d3091b0bed830ec3b0e66def0b4f00c42d11a1698554969ab82d30bbd4e34605a74cd21e5eff34c325c15526ea6ef34c20fd3cd309b378647b9a7e4d21e1ed734c744c155a16ad0acb82aa42a9a9269553485fb34cd30b1f5850719a63f2a23a10fad8546c12361d87399396b1b54d308876534df2a4e64d8a698459aef23e4d309b32d356c9a63dbe469f5314649a62a9a15796f108221c150e0a1b0a8d8306df7919c698f6fa86a43f9a083f311085b8c19560aab0b5587aac2b661db305d985ecc10e60a730bb985c2c12961f8b04f98742c13d6158b1ba4b4ea43f32f7a905efbbea410ae0c97585082a5bdf530aa90fefb9c04a6861e5efbd4c30243dbed4f10b50826c4b86af3a9044aa302412caf9090484875e42b1248a90b1082943e7531de52851970d3a7531e653110831f42dc60cab055585aac3d5615b30ed982ecc2f66094b064587e2c103609f30e85827ac2b1608956cd4875e42fd21584ecd4c30243dbe3b410652822943d2637b9048485e64106616c90e9c686a618121edf5254830a43f2a0c55055488e843eb6151b048daf2a43cca083f3110831f54c520cab0b55856cc17661d730bb98252c12d6176b04f9827ac112a802904d2824242d620af10478825043c61bca9da54bd2a4c442087f0b2f85efcb58e162efa54c7b7d2e51b4a98bcb8215c2a2e0c972d63692a7ce520c090f6f820fcc4420c7d065585aac2b660bb30bb98252c12d6176b04f9827ac6e92b7290f32822554c52802904d287a94121215790b589e954be69b7298f6f9f8d52e5316a1386b79ca63dbeb629041f825f4c4420c7d065582aac2d561eab0ad9876cc176617b30bb987fcc2e161f8b04f9827ac2b16374904d8830243dbe7a550578823c4128208217b14859942aca09650f4982424186215890ebc825a4688248a90bd182135a2521fdf7f14744a63c3a1d130bfe8200c105e46230bcb7f8a6163ece291dbd9c7f4139e55c7054b738a68842534304af7d8a74c522e7cdb14c79955f92bc29041fa98a618121edf3110832ac155616ab0ad9876cc1766177304a585dac3f1609f304f58225476820ca50f49908841211bc29d614827ac176616ab5be46b0a63dbe083f3110831f419560aab0b5587aac2b661db305d985ecc1296096b0bb58322c3f1609f30e858562c112a1d79401487a942f3217e91121600a63dbe1e930a918568c17c59fc98ed885e8c6c21afc98f6f858543c5260755be4d8884107dd7c9846290ddb2f931edf0edc82ee43f72bf310b177ef275b921e1cdde4c7b7c166608150f0a874543e2a24ed1c0185bac13d61deb0ad982ecc3f6608730bb98232c2d5615f37ae4820fb5b930c3b0f7d8761ce14df5c985ef87f7df992b6c94f64be7234b930aa910beba8230b930c2564647e727e392084d224b8546c3df61e1d06129913d7711f1c98f0e87e5447420b5b050d85beded9217550faa8547c109a746ccf64ebb24109aeb88d764c309591920c977b64c2135e191b6c9c96487ad575921edf2d53ba82414f2c8c938c26eb263dbe1f95062a832a5f1120a770bc68cbc51192edb10edb64b26184ae8c9062a832a5b19223a0fe64c7d0c78ba0c256464a6325d412b0890654b632529920c972e9a6532618121edf7090b22042d421551768882543b1930a772e9a6632618aae8c98426b9c05e191c8c98554b622311930ba17a607c3263a261edf59c482145a49208610f30825842ac21d61049387c9c174e0c670b7382c25e2920c5506548749d3a92f3490f33b96245aba16a73a828546c2ff60a0704e38ebfdf291f349dd44947342a3617fb05038271c3a26b949484499e4d6e121652cea4c744c2f1a1e67057e947342a3617fb05038271d729267930a89adc25f29390890b296e5262e8e0cc7050d82c6c130e0a3b04fda3483e293fe490f33913b48c86151b0ec39625d81126868ff24c78743dbe178d16ae85a9d47120a7922769190d8e123aff0a8d87b1c3b0e0b4704638786c69420cbb0f3d8244cccea54670471bcc242d7a7a84e924f6e25d412096704f78243d7f1290495c24986dc2cee5c67254fbd125461234a0fa24cd80d8892151b05438271c66fa2b90e224c256c2bb61d8734e76e1262c3a178d5424832750711a8498e8f87b7c5aba1edf053c9757c3b6d90498f6f8295c14f2a90905eb85e34babdbf898a94aee242f1a1fa10feb85875f7120c9d0a8e87c7414f21fcf44988ac0c17cab488fdc4c747dd711bb89b0db8797bb7130c555a8488e83d7131edf0bc6aa6c43f42d108f9c4ef0243b6db389a486a1a25271315790b4b78e262af21626d1c4f9624b54ead88c1c4c7b7c2dce17770654ac42414f25a5ed6c4d625c2a360a8704e3bca043a4e0ca913b9796263f4215290612b1a2418aae68974c485b9d4d11e9898e8987b7d53622d5d79a0855843ac216a72c4b8546c157617fb05038271ca8ce3aff0ad38594c118a63db4e188329c78bae2814f9079a26124ea68996d0ac2238d1366432c4b61a27d41245bb0b136ea26184a0afd283b8544c2a36174706638286c1636) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d7057782a7deb91f1b9c8dc82b5c146e9888c8dcc744dfd72f5c9055685ab50171feb98e89854943a4af268cf5cdf3a41552f6b90447a18e42c1df6b9dd5c8769c10ce0b6705738579c2fce166705969827b75731fd773b493885ba31eab98fffb92e43e020ad1056b8275c146e1e370e9b822dd19720bd70aa6a3da57a720a5704e285adc165a9d68c65ceb6c5804216b70fe6826cd3111e4b9841b82f7c3a261fff739c82ab42d5a1d0f054f878fc3e7e0aa97b9c87ad55b62a691065f87f34136680b98ff68221c150e0a1b0a8d8261c187608c70612bc303ee731d5f761cbdda598729318f39cc243cf9d20aa9519cb74655b6297190fe6a03a43a26d3390a9287494143eee68e99cc20fc13661fdf444468ce63d6a8299419cc338d9872de98de9cc243d9a721fcd7e4c87f5dca71cd39ea9c874ddb472adb16eb4754e7ca720bdf529c794e619c6a238d29cf88e42a1e1d130fffb04e42a4a1d250bfb833bc15de0bef050f8787df9320aa904d987f34b4d5c139be7482aa43fbeb639052f826cd0b921fcd0f9682cb4d6e60c76db1ce98e4121edee9731cf3da4107da6398f5abe8e50c73ea990ac77e8e702d21fcd7e4c768e63ffe1f01044082b5c3c6e08b70b5bbf26413661fcd42e4788e62c9a7ce8d11cc747d5b620bdf041bb30e43ffede990aef7b0e63e7e8a990eaf730e616e209c504ef8777da873090f3e7487c65487309670fefa10e63dbe81690fe6b19642d560bb304f98dd258072efd90fca831541552cce9064bb816380731edf0fe6b1964195615b365cc91083dfb315ef058f87b7d02d21fcd614cb1964177ac169065582aac2d561eab0ad9876cc176617b30bb985c2c3b16094b0bb582fac191609f30e85827ac2b16374976eca4e259db2add8f6ecc771410ddadd98f6fa0b643f5e1d2f516cbcf8410429ed904e79eb1c183208e50a8d87664138e1fdb14008286c3caa16bb05dd87c942ef2583332a09d4342d460cb105f1857e411e19ed98f6f9c0fd92128208e76cc5f142d2e82d90fd7bcb64139ebad90a8d8246c18761d87238f6eb663dbe09c71400be045dfc2098d7ef08593be5b37ac7060cb34c4ba4e08e56db468b67c8123b7b04af60b67f1b21d1f0f6fb1964195616ab0ad982ecc14e6177304f98dd24f9d2092d0b4b87b7d9242ce28fc6cc7ffc3dbe085140ac8747d8532c65905de831f419560aab0b5587aac2b661db305d985ecc10e617730b858762c12960b2b0bb582fac1916081b04f98742c139609eb0ac5858ac6e92b9590457a80c5bab21e6f6ba08546c2b366c9f0be79c0fd921217990f498dee416ca3254eeacc30243dbeb2695314877943cca156504b2995043f321e930484855043c46538162786e5662a9ac169043787b7dae82151b2fe08566c3eb670c761e08233d8ed2c9990bc7605663ffe1edf5cb4ba9646e921ef304f9876cc1766092b0b55b19642d3e092d482ca19638cb36221614c619662c3a1d5505aa85c7dee820baef52cc58743ffebc590eaa82d542d3e092d0aa6a41659832171f05d7a7a642d9dbc59e14c82ef4c4420cab055585aac2b661db305d985c2c191609eb7c2c9f3a582d2086efc2cf5d042a36159b482c9b27c3ffe17cf582cb1da42a9db059e4cc8c5e586d19059d54caf863c0b30c290fef8277dbad21fcd0af7830243ffe1edf75cc822042da21ed10b04878dc87aa0a57494c82aa4165a1757040b85adc158ab8a0f5ccc27bde7327ce8e5ccc29cc2ee6c920f9cce4a6447420aa9633482cb4125a1f5b0a8db5d05bd32a53146cc85c042fce08b37ccc63666759e161d6ccc8755416aa16cf052f85c7d3d320baefccce94c412ced999841fb0a6582d26555058b726663c3a0c1b0b8d8286c3e361fdb05c382e643b32176934e97fa663d36ca693cd077a66e93edd68cf4cc79943b62f7410f15824ac2a5615b30ed987ecc2ee6094b0f458212c11e2089528daa7f233533f7690f0f7aa663d6a9768d54cc295522322800c54cc7ffc2c6eb7690f1f74a66165aa298c94cc315572d223a0d14cc30959901c29984e2bd46305339769041f7f2663ffe1edf6d8c87ad54e32d09905688774417a217090f84824dc2e6e0ab70f5ba9a44182e178d042683095e13216570a9487e850a61f099865487cb4efb5d099860487ffc3dbe97190b6887b4415ae0a370f1b874dc116ec0215348ba3a522627d1f06548295b2e337ce90fefa90634e331fff05808789c3ece15e74c0c76c663a261fff0a87b7465a632179304dfa5da410fdd31985efb0c6326331fff0f1fbdda4197dc319841b87ffc2bbe4e2140b4774663ffe0b5f0faf8757c2fae0cdf5c0c7d46619c608b356d89f3a58a320cdf520c714663fbe0b1f40b487b7dd232ae210b4b7a46610a20aa90aa6857bc116609c57a0ca8463223309c74cb48571b42331edf2210855e54a42de18df0cf5065ae81de19b02d8a00554321edf047c95c8ca88215cf165b87714904e45930fd4821bc2a3617e105eabd5a41936744ed50cc2cbc2f8acc190ae789cfc425e1e9b0acd8286c2a3609876ba09cc9c10de1d990f32827a45985cc19e0609cc9d8781f4198f6facc848841d4198a8d8566c3af6f0e0d20ce60643ebe1d5f0f07ae06702d2084d6f74660675b62a69177f4a1ba4cd3e1e17051395a7c2b2e084d600c680663b72dfe8e00cf7ba4fa3e0c5542f4b7fa61772ac091d787bfa63dbe08790bc68259c65e2150f4df482bbc153e0b9f0426b7ba581d27d1f0654829db37d31d135ef48314c14a617bf0426820bc14f2c0e90fbb832a43e5abbc9650499f837bd31d137cf4b17a4155a16ad0f56832fc13660c250426a850581d21f2d0ebb717a6109a85e9ef74bfba3f3d31d130544854943a4a1e1f05678213413660c256f74b03a410ee0ca950f4c7b7c14f2450546607fba6fa3e1f956f3477ba63f9a09ef7a74876e4177217b90fdc821e50dd2a6e90f77beba34dd34a270f8bbeba30dd3b8210a8f7eba63dbebce90671826cde5d20a970a8b8785d7e61f2e985549289cab26) (ReplayFast.packedGroup 6 0x9150fcb8325c3e2eafc50654acf15bad1afc5e2628285b9f8b08510554bf71410821e6104b08319c3bce0be779e282dc5178aadb10ff3b8e24b54e09b3368662f171ed21e66f9e2f13143a4db3c58f5aab6c5658a083f054a828954e8a5aa6fee2c78743e3215794ae2825542eaa1f5505778317dfcd2adb1731c657175e8aa9c5067787e7dabf20bb90b67bbd14e63e85c952046a7163a26e1c50a9287494143e1eef7934a6913c38bc6c50ba282a54104a0c257362b57e4177217b97b628237d5b621fbefb62e9d1415ee16770f3eb9143cd8b15c353a2833db8d8b1fdf0f6fb57e41772aac50617bb6c411bdaac5d962b2214e63e0ce348846cb175b6297c904d9a4423c58b1fff0b80821843c4e17270ed38219c16ce1f6705738579dabf21db905dc82a9d5e8a16676a04ab023898b1fff67a28255418ce15d70507833bc113e169f0acf87e7d8bf21db905dc85ee410f216cf044b82aa5de8a731f52e4a9023de8b08552c136bd163d6add68e7a2fa9142e8a17950fca82a542a1e083753a2c559c3a261fff5ca2bf5143dfa0c53052985afc2f2e087952bca29a4177a0c250ee2820fc2adeadb14e347f517ca8aed454202821e42b2ded45c6a2876fdf28a0856c6a2f17e410f20c970612ac28599d1e5458fff82afc3c7e1d977ca2c21e5b289b9458428b2513b28ba5790612ae413d28b1fb90abea95e3928b1fff0612877157c8a0a9f0f1f874fc3e7eae69065fab6c43abdbe45fd22857bdb48a1efd0bdf855bc1166adb10faf855350c8a082f05dcb05a57a718645841cb44a3f48bab690f5aa9423b48bdd694d22eb6c4107dea45e842876e4177217b90fdc821e42a1e1e1d0e8987ffd3d0a0a5d0f7e82ff42ffa080306298294c3dce173704ce85e742d7e179704178753ce61a0aa90a8d8246c18761f87335082ef5cf0a1f5f0aa6992846de61e9b04cd8286c3c360b5b045d82ced1f0a1e9505ca82ae4153215d8c7c2f8e14f9421eb90fd28970471a1e7858aa187ad4e38e16fd0616826cc147ee38574c2b5614143664a1060e9f28416b61f6d3b2678e16192a16e53963a861414361e9b0e9db95a42bb21689054c85d6ce6221e1b065d75617d30a0a1b05ad822ec3d720ab90ea887a441532764d66d87a6163d361d3b04bd87955230a1dd94ab485a63230b0b690f6c92c33430b0b5b045d85a24e6221fe1054cb36c33d0b1fff434285d9c2c6e0a9f0f1f87cfc2b2e0aa95734a9a163abeadb14db461a163ffe1edf6942826fc11ce093705f787a7c2f9eab690f5abb6c3a50b08370ab387875190a17550faa82bbc18be0c977f3487ad559e209b36464632163a26dd690f5aab6c4107e09b36c42854943a4a0a1f50b487c5bb10be885042ba8063d10b0aa95602a9723910b0cdf054b82aa4e63ea408e842c543d010a1ddf52bc82ef5fe0980858e9fa1013fe0b083705ef8744c3ffe1edf5c828338d820a0b33052a826cc2d660cb304df8239c17de1e9f0b2985b1c138e15c7050d8546c16361fdb048d8761d56d21eb51e2e829f42afa0cab055585aac2b661db305d9af02412960c8b04f98742c2f9e37492bef87ffc118a44c70f376e4163ffef1050473856fc1166adb104e2b50e3e20b083f0459ab6c4138a097d0ab3a90e3820b0ce35d0282634106e0bdf420287ffdac0a084104448239c17ce9d68eb02df3a43c3a1d136afc87f0c1046085366406e81617be1d130fffa1015c80a085305f382adc3b7e09bf3eb5a95e42e8e0a1b05ad88e85980ae805042b855e5580b164d317d730163dbe374904f982ecc2d563c5d77fc79016106e7ce90ab3b57e3080b1fff0bb3858dc3c7e1f3f6afc7a0163ffed00505338775c3d3e0c5f52fc740163a261fff67fc8214c17ce0ab704df9f5ac118e151b57fc7bfe72ed20cded7fcc21350d01cff98f6fb75a43d6a1fa10eefa95e478ba2d5d0abe832ac2d5615b305d9829cc13e609510aa8906b5a11208370fff87b7dfbf208e705f7bd4c4d4bdfdf9d2fc82224109a9d68cefcc595c19521f2d66448256c2a36084d2321757e613be090f0befa97e612cec5f98eef8744c3dbef4f90a928749415ae0cef0577a95e4177af2f905b8b6be55b623c5d0f0f832ac2d560c2504d9856cc1766177304f98dd243b42baf90554bc9a42af21fcd0f2ab5f25e7c21daedd7cf61e43e2ddaf98f77a6a65eed208b304be827150871f2f9843b832a545f21eef0b96b4da345f31edf56d88787cb54e09b30f96bc9a43e2e178d16aea87a4159df4f98f6fab5e43d6a1fd769bc8747d4af2adb11e2e855f4195616ab2d53856cc17660a7304f9bbde42cbe0a7704d987cb50b920ca9064bba8242f1a2d5d25b37bde6107e09b353bc826342f1aad697c4487cb54e820a16d3bcc7b7d66f2cb79065487cb562120a790f3c9d67c2d2dcb798f6f8285c5aba90e8d9bcdd1850b91d37985b88747dc6f3adb1058f820fc1366d879248685a5d0b92157946bc6b5e63c02f5790f2f635e62c9a7c3afabcc747deed2de991d67b30e50531a5798ab3b3ee4106e090f05ef9f3a43a269679055685ab43d5a0b67051b82a7c3e7e15974f3c87f3548321eb5498c822cdee719e79c0b4ab6c4197e09b30426b03a43aee0a2550a0659e63fae1e1d0e89a01e412cee8790f5aab6c4107e09b3693c87f0c10460853593cc21354531d2798f6faf1e577920aef0f8b85e345abaf9e8de3cc57bc2d2e1edf0bc68b5759412d4796c3c96a9d30f1d4798527821343d9e0c796074829dc144a0ca97504761e6109ac0e8cc3cc21355ad1e8798f0e8744dced281696e8c87f0c104608530f26b4a650672087ec03cc7f357f71ffb98459b30e37f739fb90f5aa5c633f73dd192710822cdca71cfb9842887b7dd5720b330459820543c2a1d150f8a893b4700616eb04f5877ac2b660bb30fd9821cc2ee608cb0b55857cc106e9eb904879289c3f9a7ce90554ab6e5ab72083ed6dcc744c18a60a530573874dd7791d5b9c2dc8769c10ce0b670af3a22230b731d1354dcbc6e43f260853045baef235373))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xdb255cd2833dc2eeed5f974a2876e417725aa779c46e6963e320c250eef87f7dc6f21db905dcaf0242b9db1a5c0d2b57e419be0cf70596bfee410fd81a58edc82ee42f720879058a85c542fca09150f2f82cb4125af2a57c44833dc3b6e15b7050b85534f042c0c1660c9fc7d554b732704ca877158949f2a58b4b82aa42a9a1ddf0fef93885f94acc190ae77f29610aa09950ee285f15514a0bbd311082aac3b661f8b7c529e08581821e4f6252f829416d24592fc52c7b7c119e0ccf0ee7b1c94ce59a8a58f6f8b2dc3f521e4f0ae7b0304e64ee0a58f0e9731dfad236f30a8d8266c18761e1b04cc82cec2c320a190aae85904891a568d0b9c8220c6aedc7258bd19b8530e4b1f2d0b968a355b64badb1043fa5f25abf1ab25f16282f7c3ffeb5250bb3858dc2e1e089f054f878fc2e7e1f3f4202b70943b7208790ebbbe2255cd2082553426d4962a1e1fff549285c242bae0937065b82addb84add6956d8a77e43d6da9258fffa5094157e1ebf04df8239c17de169f0f4fb709416eec2250ecb822a556d21eb55284828942af2b5096d1287a54172a9d094b90820243fe2151b2974bc5a3b44b75053e429e9e42a3608090ff88566d16a2e1690ae485ec5dfa26d0ce112c21e54af29c250abeaada3b84b0b7167a26709756d21edf0f5aab6c42f1a355d352f829e57e619425e7e28559d704a1f9f044b821e5abf1b8258f0e8744da04a1fc304118214dbad2adb1593c820fba04bd5f90edc82ee410f2) (ReplayFast.packedGroup 2 0x150f0ab3820dc13be9064e832c5535bb499065858f858743ffe0bdf49d282a742b861dc305e185f0c183e1d1d0f5fb57e43b720bb90bdc87ee410f217150bf282854122a0c2f05a787e5d874a0aa9046f9c09c165a0be30fdf64e96f9d21d1f04b3af693874b1edf0f5aab6c57e61bda58af7bb693bb4bfe9942b48dbcbdb4b872558d287ad55b62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x957056b8275c146e1e370e9b822ddabf21db905dc85ee43f72087905ab8755c102ec3a5055482f5dbad2154d0496b4194f0420b2d3f8fb03055549986584f7aac943f9a) (ReplayFast.packedGroup 0 0x90f060487ffd30ca0881056885824124e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 8 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106)) (b1 : f 1 = true) (b3 : f 3 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 7, 65, 84, 113, 123, 131, 136, 155, 169, 193, 205, 207, 212] := by
    by_contra hno
    have : (neg 1 ||| neg 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 7 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h7 : (2 ^ 7 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h7, h65, h84, h113, h123, h131, h136, h155, h169, h193, h205, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 7/2=3 by decide, show 7%2=1 by decide] at ek; simp [b3] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b3 : CertH5.Sinz.extAssign p w 3 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (3 : Nat) = CertH5.slot 2 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (2, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 2 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b3 b32 b42 b56 b61 b65 b68 b77 b84 b96 b102 b103 b106
