import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 112710479126669)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (leaf 18143082831885)) (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782145159) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1384489)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 33538124898317) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57729259987013))) (.fork (leaf 40136939708425) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107668906183) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 112713566560397) (leaf 130305886871693))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197556239) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 122609573945487) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532684431)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418129))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 114912858284177)))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699514015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 123710025212121)) (.fork (leaf 141302345490653) (.fork (leaf 123710025179345) (leaf 141302345490649)))) (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 64328208916533)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 2039929)))) (.fork (.fork (leaf 66528440393785) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4276537) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4276585)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4505989) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 483347) (leaf 1531923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))))) (.fork (.fork (.fork (.fork (leaf 37850546188) (leaf 37984780302)) (.fork (leaf 38119047188) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 40133034092) (leaf 4964915)) (.fork (leaf 5046837) (.fork (leaf 41478251061) (leaf 5128759)))) (.fork (.fork (leaf 42149421623) (.fork (leaf 5145195) (leaf 42283655735))) (.fork (leaf 5210739) (.fork (leaf 42820592185) (leaf 5227125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42954826297) (leaf 5243511)) (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5374599) (leaf 5390985)) (.fork (leaf 5407371) (.fork (leaf 44834103871) (leaf 44968337983))))) (.fork (.fork (.fork (leaf 5489301) (leaf 45102572095)) (.fork (leaf 5554845) (.fork (leaf 5571231) (leaf 45773742657)))) (.fork (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161))) (.fork (leaf 5669547) (.fork (leaf 46981849669) (leaf 5735091)))))) (.fork (.fork (.fork (.fork (leaf 47116083781) (leaf 5751477)) (.fork (leaf 47787254343) (.fork (leaf 5833407) (leaf 47921488455)))) (.fork (.fork (leaf 5915337) (leaf 48592659017)) (.fork (leaf 5931723) (.fork (leaf 5997267) (leaf 6013653))))) (.fork (.fork (.fork (leaf 5939787) (leaf 6079197)) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513)))) (.fork (.fork (leaf 51277341265) (.fork (leaf 6259443) (leaf 6341373))) (.fork (leaf 6423303) (.fork (leaf 6431319) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe564644ad81d081d6e0776077f21e040f09518a09028fff2b1e222e8121c0e7f075b01da90ed80edea8c50fff2b142289c0ec00eef03cd03cd81e7e07a047a301e940f4c541d079d326ac0f508cee04eb8144816af3096a984d62543a0d4998200a1209ac3e840c048d83a5a77b412091ffe5614448b812301d8e0ed6476d81dc016ac54580ecd561243e2546187ff958351ebc87b203dad46287ff95334ac1086252a3107c987ff953681f1e07ca03a801e840f5c0fff0264953900f7285112a73213a80a7c0a7e0537814e813b6536743c722fdca9d08a6605338297ca9ee8c870dfe217f80a14064506bda1af91afc86c0421b01e590cf0067a067b833ec0b5206810693034dc1b4c0691034601b4019f405812ae9232dc90fc326dab2ed5af2ae2832d91cdc8e6f6aa8036b80db0551006dd81b82919c1205090486660320819459eee8c27065fa1b6816bc05b006ef8379c0910849a044b0247908d00499443d022bda528406e09028482464da1318140e1939436d0377c1bce0738065b219980ca28c27065fa2d780b600488424d022587a36091e424ca1889dd9c10050b988c9b6aa4355c5098c098e2abe0207d9f8086d6436d036b81c5c0738039f01c440e5c0cb6431b2199817ac0a9b0328a1595184e54ec197f040042080102908920c2f0311050f1a44eace046dda16e1315410050902848242e62326daaa00cb6433301945184e0cbf45af016c0aa2a848845d3812f017ac0a9b024d13ddd133e86da037ca377c1c5c0dae048f215c90dac0708022206308507c17311cdc873846d701b680e5c4f7745d386368200a326daa205536065b239b91cde8dae036c037580df207050384954dc133e8a0f44bb98c284cbb3668200a12050b9886660328a309c197e8b5e02d8012210934551545d3812f0aa3e84c6040faf46c0c4409fa6913a383d1b6e36fa0904899f67bba1be90db406d806ef81c18123c846813f5504942ac8131808e854f5141f048142412326d0dac86d946d701b680de4070506ef81ce0196c86660328a309c197e8b5e02d8012210934091e4234027e9093284b4a4650fff02d60f9682e621c251c2c86d806db81c980e5405de461d8bf685af02b790aea057619bf4f0d467352a484eb810da947c3ffc157449ab25b1a1448a9b6496803c72275aa40413aaa40551a8a8c654d647a7d46285ab82d58a9a007ba03de0275e9df526ac1f3c4c91a8a10fff030501ec00f9807c844ed14d9d16ae0b5607cda18007bb4173119368fff2a34952710bb40bb605db818281836060e032c819680ea80edb03d801f300f9088ef02560229c13b45367665f152900a2253f607bb210d89d054a4ea8c0060107bb2f2588a74cf0a5364233b999bd52690efd5186a92e877a03c2d45e8200a12091ffe548c440f0245c1d8e0ed643b8151609d1c1d9a1ffe547b03e501d440f4207ae07af027681ffe54802745a10d83dcc2ae8935605801c30a276e4c653da0a8d405cc464db51890bb806250314018a40cb00f9704ed151b1935652d99c0f07bc421b4e8d87b3d46287ff821b81cfc074103a823a980eac09daa8a109daa8bb04ec0301536783c14c1a87ff83a7c0ed20f8643e35450a4d581dc909580b5725cc21bb10db4058260410482464db50d916b40b5b074f01da01df60f5a07ad83e1c0f8a5367694b326ac1f1c8cee02890160009580b5702e4239190db4281049a5ccbd8200350c508120eee03bcd34685cbb50710ba2075503b703d380f68541d07bbb26ac0f9c8cee025602d5c144c4b5f42c00160813b6339497290abaa25f04006a062203c1d1c074a03a914d9da826512f0e9949ab05ff01d610a24332b02c0012b1bfd449f0a7f68ebf079b81e7009585403079da2d5a743526ac0f528511067702d5c0b00134c2761078aa9e0a2ae8a7c053eb29b3a4ce11af68d7e4360219e019ee0cfb034081a3019f405807011054129bf212b00c0007b64288833b816ae4b5f5e7d850aa5ccc100108100ec6254814d9d0ee2933845ff033b81af686be46bf219e00cf40cf70289035981adc0d76035d035e80d62332a02561331d96be8afb1e8a0276c1d74cabd701553be4763144bc3b2d4aa8a7008bf7295281ea89a6088ef05ab812b01ef4a9d54673017f80c02051106bda1af91afc86c0433c019e819ee0cfb0340834981a6e0da6034881a3019f4129529c7a29f8200c8e6e439c21ce51b5c06da06db81be40db20e4e13d3125ac8b804a470f19538d42c1538c89c9bdb1a8c92297c0a14064503caaf6c514de053a28cba1b684f4c47dda3435367695287aa83d534db40f6c8ce62960b4b000a140508052d81e51095848590453816008ac089db28900f16867702d5c0b0004ac051312eaa5afc100509048fff277d0229ca69c846002308245c09180ed6476d81dc0a6a8076664d5816080ee48a269eb70aba02c282d58a69e8cee9e9344270ee50fff29a223bb80ef20efb077f21e040f0849b027d70ef682e62326d1ffe533242ed02ed80cb2065a075301db00f90d3332779a3dd916740580265f4acc855d512287ff94c280f94075003b501e841ebc0f8628d434c68a64c8aba9d1d0fff03dcb2d9914bc05310533814d425f894030368233dc19ed3086167453122780b2d8d96cc8580097e2747649942ae80b580fff07cb34b050a10043604edd28f82412326da5ec8b5a05ad816b81d3c076807ad81f18a5f88b3a2779a2aea94b5350d93560f8e467701608144cf2de0902d2e5424303afc1d8c0ede297481dc519cc49ab254822d580b0b0b8e190e0cee19950160a704c17311936d2cb296894b09157449ab296934b610c500629032c0160a7b6d4b4d991a879c02c004d327654160256641ea665b43a380e9407561be4a1600998a1d32167452c743ab02d5a779d4b09157449ab2779a2d5c7cf54a96780c339a95fc285c190e516102e623ffc935652aa295ba176a8ac43ffca56607b943dc52a687ff94abc1dac0f86a54904826955a1230114f0676a52d4a921ffe0f5e43d9146447ab423be403c10da8d343ffc086c4e6268d301444a52689de04ed81e39a31aba3e46bf233dc0d1947820f8c52690f713e7908010fff293f14a3da4ee1f221ffe5269273122ce816ac05ac02d301d400ed407a003d083e590f7c8ce6026a14759a14549da19368fff065701d581dbc07a628d307ca85ab453a87ff935489dea5269273122d580f42407a65b701b681b9c0dfb07035266874f01da01e7f3ef61ffe4e62459d02d580b58075003b501e801f2c8ce6026a02698a3d08a6628fa1484117ee1bfc6924835ed0d808678067d81a0419f40fff02c0948eca4401e3a0802848242630263866c004d1437ca1be91b5c06d8036b01c1866cc92b4103f04d0437ca1be91b5c06d8036b036fc0dbc0622a463087a136d04004200b489c103e841c02ac811d008148425421f17db8200210400a9c046a0205248410892eece0b988c9b44c3814a4667cbdb359c90114409cc8cb642bc818780cc0066127b1942802ef410050b98d1a844c3814a4667c84e668fd813410df286fc46d7036e80dac0725038a0160408a2061e02bc89b282b2c181466f8872546d701be41336845166c151ee45630cdf11c9e8dba036e450b89131142d526a06d646d701be5e8bd477d17ee1bfc46bf233dc0d18129503113a3d894ad1928453946a1998286da06fd83818134c09870294d1c687ff81e590a140c5f051b146d80f1cccc1436d037ec1c0c073804d3147146622b9fc42ef0c2f09cd0c9b4dfe235ed1afc8678067b8365c0da00c8f431c81945130e0529065b8ce4865b543f137f88d7b46bf235fd0cf00cf7033e0351c1a9c0da6034601b401a8d127a1ffe518d0f1d0b5628c8946509cc48f5aa31d0622090fa18805b6c8cbf59b422d7809c405c942dc2ce0872301ce025c0487e0904891ba27d062275b70e9703b201ed67bc41f1a7dec1001a27a8a5b052f0293ca304840903c081e1093604fb61ded040045cba3ffca2c0854102a102a181d2c0ec703bd03cdc1eb407ae43d8145840f6cd16203d5250a8a2d8842602564f81855fa35690d5c8678067b8271809c209c7069f0341884042aea7814321e0b3c17311ffe4efa260d0466ca2ac85da05db03b6ca2461f221ffe514527b8b4444086c0fff27acb3ef49c6a8b3a05ab016980f7cb31146cba19e01b3cfc020b988c9b47ff81770195e07ca6897cf6f85ab4e6282e62326d1ffe08ef28972177017740cae065781e101ece07ca67b7a466c16ad3a3a0b988fff289022ed8176e0754076d81e040f6007c848cd83dd916ac04368a754fac455d13ed89ed8511a43bd4c1a87ff9444d0a820ec7079b83d689f5c1eba1ffe511043b24f7987ff810d89f7a4e35459d02d581dac07a102d6016a40b4c0f9643df23398a146056a287e01e590a2004c9a1f7050a89bf04f22851143ad087c3e8a030d01001172ecfba451d93f34174c8d7b433c034dc526d3f1a19368c2f061b81604a1823e8a284ca2ef80c5c50c2283ba14e414fc4ef5203d21b680dca07192838232dc196c866a2866a13180ab204740507b14f10e12b90966f950c7064da33580cd40afa67f088a682e6215880ab0336026a205de8284b4ef8277028f809741b9c0bfa33bd40db40dfb038001c64134e09ba5e6e2100509048c9b42c092b2c8a7e0adb0222832d9123c8b7f02be215e908a00562040fb32dc268c299a6d5c14f89aa4e78e181e04bc054d8159517bc8712436c0728820024351243e927d435f235f90d808c5a051d819e00cf40cf7067d81a141a4c0d370355035b81b2e06910346033e866d0854c0323320b1081484e202d802338213a9bca446f82c9849fc2e5d17340bbe0317030dc185e506f091f50048200232dc14765035433c019f81a6e06c106cb836980c8c8cbf431c02d780b605049420e013180ab2040a4217043990cf2cfc6444b019e810f40695069f82618203884d505e722a389ecc8dae03928cdf1980c10050904cfcc67f081b687a360ddf06f382479147e0499443d01110136c881f425a01b591b5c070503973711820021005090485cc464da33bc1a2c069006cf010290838044927e621b681bbe0de7039c01cf8196c8a562806019190d98867a06d3832fd16bc05b0084ea126811be091e5e8d824fd147e049942dc0111019be881f4320a7ec8241218e04156cfe102dc02479123e1bdd213b0400424123ffc0d0a0d6e06bb0365c0c8c8c37031c019451b3e86d04369219e819ee0cfb0348833d81a36040a420e011249f9886da06ef93f84123c891f084ea16c4119c08df049fa2c9858bc10050b98852a047313f54103e846a047d237591b5c07080392cfce82e6236bd0db886d806dd01c241c9e32f9141f043e9f870401436c83938103eb37c04bbcf7c8340834dc6b4622be152e04b80956120d8200a1b6420193dde1ffe076927488f86890fa18b809700a9725610fff04ad81d081d6e0eee03bc83bec1dfc8b0605ab4f67820033ea5081326c60800848145cba3ffc9ed84f7142a081508150c0a87076381de81e6e07ae43d5250a809584f81421302afd1ab48d5b4357219e00cf40cf7061b834581b3c0d6f06830363c0ca292950880222d92116065c032f13dc824453df423848b57051338a98643b88182e6237d81c9c4e561ebc8b5699c505cc46fb0393866f84eb10bbd049016354c1a08cdcf0187b38466c3de41449e44c10050904840c048d83a5a7534f346731430fc0e2a072c2a7904014392a393d1b5c0dba038881b7042e2159609580b5766770fff27a4239f80e820e8e03a503a780ea08ea603ab01d310eb0b7c94677016a815f72d820958ae3a1ffe4f3b445d03ad81d7e0ec603b401da90ed80ede03b2a1dc50b5533160b988c9b47ff930689e02cf2642ee018a00c520cae065781dc00f948f9e43040144819dc05aa064b339898456399a0b988c9b47ff93c65176c0659032d03b6c0f908f9b4677016a80b0531021ffe4f092789a3d791edc85aa99c54f10274801ea6786c3ffc1f0cce921f1d0fff274803e5953a332da0802848247ff8207809180ed643b9216aa74743ffc0f728f5607bb01ee00ecc07bc9dd90401424121030123607549d4d073866a80739a77583d581eec07b8077b81d3013b44ebd9a6149ab04ed016006f92119b260d13b7d0f380f5b03d913af40958dce61936ced8432c819681f368b572646cacc82412326d9d944ecc45ad02d6c0b5c0f8e4677014480b040b57796f0582275ecebf8241212380f52878a4677014489d7a04ac04ed8f4312248a0426e728a7a99910b3a275c23ce993560b570f5109d7275681d941eac07ba03a6023be758412f04cfc2d5c99668ce6919349ab093e0cca866564ea705abccb385abca278200a12091ffe081a040d824680ea28eae075793a619d32c9ab05ab875985ab0e9a84ed13a549d1c3a6a9356075942c14e2e82d54d4385ab4d43855d016b0086d398a9a86ce620f790fff03e401f281f0c4e350f730fff03d0a1e901e9f36e614fc04ee04ed9310c1e3ece7b16d22fec830a011040c384d2d26df83e6d0c104e651e2ba19e01a2c06b002b49399d7570cc9b452f8eb0c08b2932b74a533905d61a46a829804a559a5134960b988c9b47ff938d50c4a06280314818a818ac065803ab03abc1dbc077003c201e981ece0f9702ea832980f9489da265f02c1809584e4742893bbf87cf3202414363c7f6185014e87944bc38199b8f0f40db407c15905a38380e140bf704cd0f075be3c3ffc0b024e2d451383a3c0ec04e210f410512998f0fff2713a3ab81dbe0f4e271087c987ff9387d1d4e0eda07a383e3d539c3cd59b750fff26faa19c019cc0534270aa3a380e90076126dc87a1a6fc337fc9c024e1067040f0ea7021382c9c1287b642894dfa8437138143ac5381d0a252f720eb20771996d0a1e96bf0a7a266381d66661c1dc90959374e0a7c053c26ac12f700eb2cf6e1d8e4bdc0f6d0fff03a883b5a6b1536bc13ae048247ff937b1123407514288812b26ebc3ffc9b6c4ddc03b503b581dfc07a103d71377489220fff07cb314110a144d4b0f2d05089ad14dbe450d92e4d1baccbce1bb5302106fb038981c9d133a0a2405cc54dfa50d00db40e46039c0447d0b948608096fa2b39159e941007332134109a28dae02fd017b997952b6a6a2d36e499883ac4453dcca1836ccd95875f83bb81e6f350e1ffe0e7e074701d41998829ce0288cb5f8275014f814fc053c9b551b84252b0fff04ef013b813b64da026cda22e81cfe0ebf2650876a87ff821b81cfc0e8e1a2f875087ff9364d0e840eb707771328477f438981c9d34de1ffe4d8d474b03b1c1e6e345f0f5d048247ff935e1122c0917076b23aed9b082b770ee50c87217ba6ff11afc8cf7034604a54952e3d0757f621bb10db50636090485cc47ff935c912343ce40ea30fff26a1935a10f424d65586a01428090088ff6251879687ff9350c0f43143a1ffe4d6126a1912447cb4100509048fff021d021d810ee043c03a8b2f243acc12091ffe0917076b2f41d28981dca1bbe86f0436d036dc1c9c1b8859be26848241301e996dc06da06ef8e78c976d288e673d2610392d34c10f70cd310583132f10e428e4646d701b680dac072507130cdf0991e8acf429e0cfe9153c9c8a0b0b331a9a408f3b421b453986bda35f90cf00cf724db3ae4868b219e01a6ee94a935428db1b0aadd6d252b347a997c05829a29040046c721b250cf40cfb034e01a10136c845944131cfca687b33a1142e04a8220541da82560c0884e263010436d01bb01bec0e4e267426c6c190e48c9428882fdc37f8c50006bda35f91afe878c433c033dc0cf80d4706a7036980d1806d006a304a5499d24cec453f040196685291e736a1b7914cf0795828535628288ccc8830a01104958a39371e30bc6a824123ffc0f380f5b07af23d5909580436028882c186746871147132389d1b5c06da06db81bb81cdc0e46088fa3768200c05ca588ea9b382405328d19dd2f7285fd32f20b0b0bca14f4053e1a124cb8836c8393866f8cd1a19cd323613b63c6e09048c9b45ad02d6e180429fd90d440b837cc3e781edc0f9b99470f7a4256132a125f886d0467b833d81afc133802c004391afd416000b4a07c264bb04a562a5412b060453262531433c7436d038981c9c337c672d0b9754ad2178486a43de99922058009a601e490b04051192d504ea04eb4a9c8200b31d42e6419c014bc05310533814d425f8940306cf21b410da48678067b833ec0d2c0cf606bf0346c98b20f9b07cf03db898ca4c7044ad4c7286fb038981c9cce3a13bc051195653c950256131980a224ab244ed813b8984211c257f6079285fba9ff857d931790a7c321a436d016000db2d18e678e8580199b81b6860223dea0b988c9b661aa1768176c0c1b03071313d27541450984f051204539310c987c8bf7099c110a81eecac9654a1a12b0086d30da15f6058007bb2f28952f71082792a04ac22a083dd90c102c96421b0d87d75872b260b988c9b6611217700c500629025602898666c8e6646d701b5836360582777f0996661204ca82c14bdc82002f34c5cbd30810b0115060a2404ac02c112f711eac84367777040142e623ffc096204b2074301d700ef0077e077fa3c180f0c4c0c42894c068787b26ac1dee8b561a228144660242d5c0b044bf94338029f819dc10064787a39b993560dae077ba1be65f652fa81e1e8ce624d583bdd97e042ea45fb92f919e3c14f8643486da06fb10ba917ee133a190e09da25f083bdd0c103c97436d037d8086c267e0b00134c0773a276c09592cfa0802848265dca21b808740876043b810f01cfe0742074783a581d4e04ac97930dae06db81c941bee0e27899d4bc1074d2af54604086da07270cf09971e82320b00134c03a232e7d96fe8e6f436c01c099c7d2ea46ba433941bdb12ecd96e841fa28204bad436d039180e7013d4223f06ec037c03939ae7ca5de5ccc4255643486f1436d036e81c9c0734039d0424920fca18a0a2233c2436d039180e7004ac36e709db7153040142412118008c2ccf23636e0e60802848242300118447f417311936cb8225c2017790c640a9b05eb032d90ae0c1d91cdd0c9b43364b7582e62156017de2bde1936abd50db9a6fcc0e448cb6436c033180cc407160ae30cd70af907254727236b80db4072106efb56586eb237691b5c0db7036b01c941bee337c6e9d0fff03dcb14e01ffe07b964d58f968513294985cbb2ac9190e4b4c42e8817480eaa4a9a455d0160092d0281062880e2a50db4234b039c0dce517ef2b0e92604b3f42a081d240ef4079a04eb904580f54942a14bb823bc95cae28e13ae040142e632ae495dc854402a2815181776074a076301ec4965a8afb1a1121b681c4c05806a374b0a1b9cb2c990b420f5645830adb1a1152c681eaccb1d45830d0890db40e261b0fa10999d1ceeed0b0a0434592b134c02c103c5d566a32e6594e0af540e42872246d701b601bf40e6e038b12688134d2a5a17ee05821a1121b681c4c0ac707ab24ce11af68d7e4360219e019ee0cfb034081a3019f40482487204a5408b488b644478ca7057aa087a057b244d484d410050b98c9134258812c80e820eb603c10160a572426fa510cd0890db40df6256cb2b6c1deeb39145fb81685b9cc18219c8c2bfe4ea52b5d086c4c8e1dee858009a603b9d9442842619c8a2fdc95988671029ac9a59610c5338291018584dd429780a62140302208459830a01105ea846c6d0dac86dc46d7036e81ccd14f6151e061c02b48a57c90fc3bbc1e6c34c4119e8894c623ac91809014a7e654092aa50f340f3603d4326ac1e749273684b4a9b03db03c380eb0077107b703e680f9c09da14b403de90b00134c24c6079286734a9994b40f77a5469289d500c285e20541209130e0529199f2ce4808a4cfc20800840824d58765855d010050b98a96842a2015140b0a42fd5a1122fdc0db40e26158f077a0787b26adb8bd29e90ef40f0f64d5ca04a53c21de64e5d2890944e09da253481ed80eb0077107cd01f380f500f7a42c004d300f2488ef94230ce62517212a0142e4a3124d581ee80e98076507bb83ce894a4078c652c0c50517ee37e2668f0afb19e3a1b6894a68bf7668f376d6e734a36457d8cf1d4d7606da06fb0cb991c8e8db725238ddadb9cc2fdc37f884d146bda35f91afea684033c033dc0cf8079546a3835381b4c068c036803519cdacc5e95e7c2f3a180eb0ffcdfe43d982854454c0f554a2c54b687aaa4d581ee81eee48c94300c9b782a083d5993563dba1575288a5e74f4b67776eb16172eca1145cf817400f0407b107cb928501f34a8a364d582fdc93781eea190e49b224b187ba82e62326d940a85dc05dd018a00c52062a062b01d581dbc0784935d3671940734456cf1040142e63273d0a82054402a2815180e940ec603bc8205c0bac09da24ea83d599356058007b72160857aa27b71a112ded865ccab35036d01c850e4486ec037c037d81b5c06d80240237e81cdc071624cb12688134c49d62299a2fdc1934c9a609a3396e52010aba7777450549d5235ed1afcc9c20d8149b51451a2fdc938c8400420483c3993563ac51ded49c354b6926f03d54eb164dd419e019ee0cfb034081a3019f4dd26668e86da776904c924d783de919ccf6c60d184a56936605826b41495a4c370b0652930ef664d5c930a4d5c98b87b381754194cf1fe1575244a1a36b613467d81b4897e413e44bdc4bf15200abc879710c9b64cea30f8196c85b4799d0482457ba15e908a426f3048f2111856fc14d4252a8d164346219e019ee06c606bf04ce06c8418920a220fff24b401dc40eb007ce07cd1260c7cb44be8268c27680b0004ac24b49256d0b4a07c264bb04a5492c88426087224e9cf63c34590d188d1b433c033dc19f60d5a0363033d81afc06d22b0527a6668f271471d50b3a92b74963429c029d8929f14ae7948d80a92b2c95c44ed016006f928bfe1995b7fa85ab8a805c7542fde49243ffc1f1e07c903a801da813b4058024a62a6c90e7086da036c86c6dc67d24d81ffe493f1c96a2d380f7cc93445fb84ce1749a8d7b436022999d14c10989264933846bda35f90cf00cf7034081a31eabc3ffc167524c68a70972325f935fa8a7145108a1f0fff04ad81d081d6e0eee03bc83bec1dfc878103c203c3919dd245a0a520b57248e0cdc80c989b1b063d8a0393dcc39991b5c06d60d8db4318200a66053dcc12b00a240b5702c1339e820022e5d1ffe0c8706730180091c4895b02570257812be04b003a001d080eb40eb703bb03bb80ef20efb077f21e000f020f0703c202e78095808ef04ed016002fb8405742840297c0a1407746473916f50a7206742027101643636944213b60ee64dc7a30dc2fe05f1e172ec8d9431303138193e075503b7027680b0115a224f808ef24661233c91a68e9e91a10fff246481d4013b522ce1ffe0f3f246487a087ff81da00ed4c8074256012091936c8a14513828bc0a320e8e03a403afc0ec2077803ce122d5167405a5079f227680b01205e916484ea02d0400384ed01600233639a243c5214200a140c2f0793a261c09cc8702470321b600db40daf0d8d902c84eb810050904c887243e222e808c00461073f01d801db6077002c012228911a8b3f0767a160816ec0511250540db42c10142199dc2ce80b4a48171d9f086e073f83a3c0ea80eaf02c0121f5167405a5240b874e82c13cf9a4129008c90ee8ec6079b482fa42c23af81dde0f4602c0121c047f8dce6167405a503cf25c742c021608428401428185e0f26642c9218913b628250f133f99436d037ec1c0c282503c4a14a4130e454523330a7e905b04004240b20bd1176045e045f83ad80ed805801e818dce50b4a0ece4287120c4906c850a03af32110905b16b6172e89db075d253a06eb693a50363236390cf0067a035c835bc4db611dd2f41263e59948a5a566081f653e5d0a16042da8f082c001680ef14a4ddfccc2e5d18b40c27065fa19191b4c863a231d05cc464da177017740629062b01d581dbc07a602c012049167405a503e0a532c2e3a16010bc525e70312520290a2210d203c8a6c6d1b5e86d80384b2fb8288bbbc853d829f9e3fc1d940e980f7603b303bdc1eac07bc079d83a681e7404ac0453827688b9445db4537814e80a78058223f8a2ce87a04dd6a83dab73945330296c14be0a160285016a00b4a40ef49c9a1e5513b604ee1e6c11f085b84b75b421311f5d0e428e4646d701b680dac06ec8e77048263e1a39b91cde8738439d236b80db006da06dd037580de406e0038481b641c9c06f1239691cac8e9c247a186e4b9e15fc47b8421309e990db40ddf06f381bd81c8c07388c110401633521b680db206e10376037d81c1c070a0388039381cbe0732239d91db50b700b7b02e082de88f2808fa423a0207d12ee336604cfa27e96e208cb723c3239b90e748dae06dd01bc80de31cae090485cc4234023d87a36891e426301bb9141e8dae064321b880e2a0ba78ee70401447d2236808e8081f4208030dc0800865146cf21b410cf00cf70340833d80814844912cc221fe3a9c11a811ec3d1b444702a7c65fa4b2a09048c9b42e4a16d40b68474e048f237790de286d806dd039ec0e740cb6433311d480ca28d9e4368a19e00cf80d26069b8365c0d343e898d194722115f0c5a09702369d185efb620b9888e60c9ca131808a00a0f4965012910c7005de437aa2ef80db00e6f090fa316825c086464c648da7824121c850e448dae036c01bb80de80de6239591cb4123c88e6025221140c9cc10050b6b1c9a0802848245bd81704123c8468024ca1110318423ea080084014240a1209172e85cc464db1a211b3c8d9f436821b450da48678033d033dc0cf80cfb033f01a381a4c0d3706cb836980d220d7e034d0346c8c7a12e0234ea16e016f605c105bd02479196c86ee46ef236b80db00e76037204b200bbc8bdf04c702e990c24062e04db213690c8c8c37025a020980bcc09bf031c0267d085c8fa64507a17d80838083e041d823d80faa88a6040fa966113f487d1433103edd0fb087de47ff01f890ffc07e447fd83f391ff407ea47fb83f690ff40fef03fb03f9c0fe207ee03f601fa40fcc0fc7235521fc90fe88fee43fca3fd90ff80faf424881f491f7c87e007e321f700fca87da07e7a1f411fac841807eda1fc03ea410051fbe0fde07ed81f511fac041807e781f410fca07da47e303efc3ee41209193685c945af016d0196cc690048f2126811cc268d447d21188493c37790db00e7b03108fedd185e062e1f6a8cdf85cba326d8cd605c945af016d0196c86660328a309c18b412bd46d321b510daa8678067b819f01af606b8069d8435120368bbe02f3012d00c6c0b1b423109faa2f60c9b86ef8379c0dec0e46039c01cf08c1084560457119748cbc8cb721fd45fa1937048246cf2367d0da086d2433c019e819ee0cfb033f01a381a6e0d6e06bb01a440d740d7a067b0346c8c6c86d646d7037588c7a091e424d0239816f6268d447d2172508c4f312123e05b5023409a350b9288fa42dc2bd682002100509048c9b47ff91874123c891f02da811a00932844402e4a207d16f4041c065b21029196e041204130209c0b6209b64d320b1b82002100519368fff024d0239816f604a442e4a11400b68081f465b210400ccc042e42dd020f810760598431c3f98a300a36790da48678067d81a041a3717ae09048c9b62f78247916f605c942da032d90ccc0651461383168257abf9846d3a18e00cf406cc0c8d0c9b42da81725186e43d60904c5e2048f2247c0b6a0468024ca9a3510f4501a093408e605bd89a350948887f044788af8241216088b9c850802850fdb10f2a8a3e1fcca1b681bbe0de7070d4552a07822ce80a223d0251470a7b053f040190e7086da036c9170081e08b3a0d8db75d828506c6c7d621e562fb8293d4d8da21780dac86d946d701b680de40e1706ef901b9147c455042a0214a9e8dd15bc0eca0f7703d511661167445a41451a1609e8146ff11af68d7e4360219e019ee0cfb034081a3019f43db1494abc8aa2c526ff11af68d7e4360219e019ee0cfb0346033e8252a3db1450b8471d9dbd045d14cc0a171fcca1b681bbe0dfb0380038687ed884814241228f8097405404294814a8134e078c448f2137121e01195048f821e80910889608b30b974300115810ba20626062701db847fc064646cba36692ef68678067b8215dbf051571822a8b3a1e7da8a38241315357a063f99436d0377c1bce0e1a2037228f88aa0b4ee0a810482451f0d4193d75152cef142d194b5c2ce9c38d14cd17ee29f146bdae8a4360428f8397e85405a2d9b1b948024391e5c412e8088c13721c9ecd1209a092fa660305828841058588f90fff08cd816000f1c85128a4f359e08720f2f11af68d7e433c033dc0d02d1fa1bbe0e1a039c0e78d9a0d148d1674359e08723600a28e229fc53648738436d01b643636e3fa8a30853e1cf1aa5586efc276c1ffe451003df22cec2e3a16010b91abce9e89a810859d87be87ff912448a083e5a08028482445ba1171113c044e25a30aff6eb10a1b227b313fd0a7d137213b6cd0289f80aaf11e3b791855788f1c08ea379b59be0ef0036b43ffc0f7cc4c1226ea14f81ffe30d404ed81e3989ca86d6436e236b81b74071107278cdf2214c3ffc602286da06ef8a6780f2c8a3602cf3520a26caa58d0db40ddf73c730d4047fa120189888dae037c81c44899c8e4f46dd01b722644173166f80acf4567213411536cdf60802847404730832040fc1c948452b37c723b0fff05fb86ff11af68d7e46bfac3500cf00cf7033e0351c1a9c0d9706d301a300da00d46225101e59894c314f436d0377c73c608ff4240211a221c414f811fe8480423a431187ff9127513b6078e494ab9b598a7a1b681bbe39e3062f81678191e8a36063b06f4409e884620901448514d9014486f5c447e03040cbd51934a6934392a36b80e22e3fe1cdc873846d701b680e2206d9072732ef87332de7c39ad10990904848e051383d1c1e9c048a025611151190e0cee05130deb8537eb7a1036d023fd09008e4605cb216c80802c4241905a1c450e248e27438a236b80db00db706dd01c940dd20735037e0cbd51934b924420caa0283d4a339885e09bfc45fb835ed1afc8d7f42888c3500cf00cf7033e0120111fe8d4706a7036980d1806d006a3110e113b6078a494a910e50a150b2a736b0b2a080285cc5c8e908a5159e8ace46d702a68108e06f90e3fa134109a285fa66c10c47792b0acf42a72fff86734309a211a14f9896c18203d4d10845c4ec47a14fcc4b60b988c9b47ff8182818340c1b0307019640cb40ea603b601e041e8c07b003e601750175e0ca7032a81f2113ae04ac87fd05a20dfe235ed0d808678067d8343c19f411c7023d211919f4c9a0036050d000a2237dc21e430fdd19dc333787850f9b428503cbd205886da06ef81bd81c5c43d3047fa37591bae8dda46d701b601b6e06d6038401c680e3c07300383039781c4e0b0f031b10f507944bbf41c7fadc780a7209fa464301330507c29dde5141005090488e6023a024797a3605b50240215c51bac844421b7435221e103e6d875e8ce6155843748200a33b87944a11d036d01bb011fe84805859a83810db006ee438c036b861680715040fa1538105c15c208028f9b467310dd11bac8dd74376236b80db006da037701c040e100e2f038d01c780e600706038b03978161e063621bd90e38103e84015e51215640a720af7549481088190c283e0802848242a7015910ae0882e0222020bc123c849a1e5122abc0a720a77053f0cabc391089fa0a5a0f2f8200a12096168081f42a7015c108890d12080288ff42402c19c08c40f7f59578cc45370806cc433d01a901aac0d6f21b00207d61688472038c21b61859c10050a9c046a04170233c1e5e8570462f81c550e2c8dae036c01bb80e44df1a090486d646d7a1b651b5c06d8036d037580e2a071806ef823fd0900c341048f21288094015f2615e120a08028bf7218803e6d53fe8d7b46bfa19e00cf8051106a383518862c431e05672e3fd0dac8dae06eb01be40e4208ff42402c24d108e0462053f01345096809fb047306f447a3618411e5f07124713a1b601b6e0dda047fa120111ccc2ce0a140f2f481621b681bbeef3a11ccf46e19dc0a26150eaaacc86142f3258a73ca31c4d0482464db0bf516b40b5b03b481df81eb62e1605c7a29fc5c7508ac390d0bdd0a820ec703bd03cdc83bd0bc685e0895b075b83bb80ef23cd120edb11ea1752289c0e8c0760077783cda15ac10050b98c2e342a2015140ec8079c83b142ba42840142885bc043685b50401424121038122ef39e0802848242e630b2d0964096703bc01dd509583010506981b680e143508194e091e9e73a10051e4eb0d402560c4750900847402350207d0dac86dc46d7036e80e220e4f19be2fffa159a1d541dbe078507a71077179a0a60a09048c9b6113a28b8145e0518074703afc0ec2077807a3812280ca8065602560275c086c30d4188ea14440900c2382114a36b80dd00705070b81c540e42072c039710a4115341061453f37d4a14322dd8171e85ca453f0a58d0db4071905579096c2b2410051e7c859e1988b08201b2e86cc46cd24a540cf0067a067b81a841b3c06a406d381aa084a40b8f42e5229f852c686da038c9096c0ac8948b0567a156466f887264727a1b601b740709039881b70190c081f597d811a80f14b9b51e4f054e054d815b05ffe846c431b0e3480c0a336013ed423a02a021708848c854e054d8bffd08d886360302827d908e8cd8208028c3f02b222b3d0aea3710060782b7915be8c2e4417083682364276c7e021e2a0e228dae036b01c9466f8391d453f0276c537c078a5ba383cf9655efc161b5c06d652c306d60392a99484eb908850e82075c02560cb560ead07b083fc88ba076d1067512b409de181021b681c4c0e4e19be01731159e8ace454d817790bf40a1b0268237d90db40dce088fa15b822e434590d188678067b8365c1afc06494325218b8376c6fc283b88400420301d4883b6301057fb21b681c4c0e36071d838fc1c9c299d05879075c49004168822f41e9473f0f34208a507891db4419e453f8c8690db406d96e2d41df445d010d60cecf3420cf412b04e269b2279ac853e624305a281190dae0e2b04ac6c7d05cc4557b1d49b9cb0741604086da071335188200a12090b988c9b53898c0410db40e36071d838fc1cbe419f425882598102c0bae194e1068083448a9a02d90d8f9155e0588093522c7d08d208d70637224790cec0cc7033102dec65cca9af439121b601b8c0dff038b0223937ec89ba4577029be0a942c3c65e2cabe08eccabe4d90f35a5352f35a0802848242070207808c00461048b0245c1cfc0eb703b8105b9167405a20256014460c642bed810505d808fc8dd64376237691b5c06da06db81c941cdc0e4606fb8389c200c043619be105e915f66dce0b98b02302c28ed6875dc14f008fc86ec436d0276c1d76b020457db0239986904600a2204ac2087229fa094c14fa0a443ffc0a820e9603b103b1c0ef40f3707ad01eb90f600f670256105600f5485a081e30aba20a622ce882a68a7b81f11252680b048242e421c851b5c06ee037a3438a08ba29f816ac297368bf04004240b04cd101c086f021c8df250b00074c608a22d1c1d36b31146cba1b310cf0067a034e0276c1d0eb2fe255b412d206d8dce582541393461bc0ce820022e5d12b7036a16acdce6080284824230011841cfc0eb707639036c0ecc8b56023f237590dd88dae036d039b81c8d03720951022e11df043a0b0ad09609a901ba0e82074a1be4a2bec6040a7136025410644ad81d040eb8077a206d8dce516ac3bde81fa8e7e03a50df2515f6058003a622d585304c7fa81e085410763903c516ad03d24fbc9006439c2480536441444086c27de7edd142a4cd10a1b81db0b5602d28f6f8200a120981a88460023083adc81b6076645ab011f91bac86ec46d701b681cdc0e46080302c18db9c1601a9ac12b812bc095f025801de4173d015e09a8406e20450dce5815a0b560240a2e5d0b4a0f6f4dc20cc45616e8d9743662366915fc0678033d033dc0d7206bc0362036781b4e06a80328afc00184e0a3b062d032fd18749bcf02d8017c817cc04884de485988200a12090ccc0b5607ab016947ed88539053b840190b8a0e6e4737a1ce10e748dae036c01b681b7406f2038481cc40db207041fcc81bc409e212cf4ac4011d011ec091e4ce2081f99868471db8ac1001172e8fff04ad812b812bc095f025801d000eb40779077d83bf90f020b9e203c0ef6836c8a585ba6c2d5880ae8508028501dd1086c3f6e595ea14e40ce9013a08008b9747ff82ae87ffa866620232256c095c095e04af812c00e80075a03bc83bec1dfc878105cf030dc1dcc88ef202b01444db9414200a140774429490138363629394d0c9b15864da1b590db28dae036d0385c0e7010063203040045cba3ffc80568541054302a1c0ef40f5a03d721ec00b003f725334235690a10050a0667019a00cf00794435c816080b2a0f5742d28f3ed3e043ffc804e075003b54003a0029008c80448ec6800705806f9304004240a1600726e359e2000222ec08bc08bf075b01da0080809071b9ca16941d9cb0b74284014280ebcbf99436d037ec1c0c09a6147ba223c667c0c371d750ea603b601600726e359e094a843907992f2f20b98bff345db03a980ed8078103d80fe7d0b00359e7ef13ff04a150fdc1fb941001172e8fff1fda819451b3c8d9f436821b490cf0067a067b833ec0d0206c60362833d81a363fc144ad812b812bc095f025801d000eb40779077d83bf9173c0580094a818912f8e97f0061d23b99112e29555e86810980a221b154db9268640a1429390ee904815fdda12181d8c05801fbc062482c00fe7d6f9210e43b9f121f026933688613828ec7f5ebfac43b403bedfcfc3ffc0ed40efe7f3f040045cbafe99095c095f02c01b8f8240afe7d090c0ec61b9ca16947f243b3a0b0037c915e401891726e1d7268b527a67d630c9b439c01cf8196c8b7a052b1c6b82c00df247ee03f721c9b8d6787ef03d0f031221b191b1c8d8f433c019e819ee0d9e06b7836680ca2bf7d109a1774820021205117608bf062d17a08613818480ca29dcf4213081788724100138142e5e1ab492d90d5d043605ab28a382412326d0eca074c03d50f9e17e1484260d8da21780dac8daf436ca36b80db006da16de21bc80e0a0721073d8377c0e700afb057f8d089167405a5047b811f01ede8c371f96830bc7e788cb7062d04af5196c8da745bd019e80b9286cc02da81919123c86387d6b121f4328a18b81b3c86d2433c033ec1b2e0d1b1988a4a5414b60a5f02850fb503cac120509048b97460f8309c0c24065146cf21b410da48678067b833ec0d020d9706bf0346c66228ba6494a8142817be063a03caacd800c8c8c571f51a27e914ac0a3f048f24b190934088f36f928a3459d016941edebef91988a365d0cf00d9e061b81945184e0a3b195a218680b60126042ef0a66052d8297c0a1407955f4ba2bec7d6286da06ef8379c1c8c0738039f0f360185e0621061b8fb84243e90d4495ea35ed0cf0369a1936862e1f6a232dc257a8cb646d3a2de814ac067a066fa1b300c70191a09048b9747ff819451b3c86d2433c033ec1a6e0d6e06bb0365c1a360646431c0fad4123c891f02da811a02582a68d42d88172510f4089602dc026d94b3085e602ca058a864da14a816f6170b36f505cc436c81bb01bec070a072704aa57d3eb74e423a013180bea119e490788fa864da1ce0196c8520423d05cc436c837d81c9c12a95ba721779098c40b6726e359e1badabcf8274a06c646c7219e00cf4069006cf0369c7d108c270309121f96de2160821a88c37031701945197ea11145af02258514eace0421f016e07ae64952104c12e60f18be621c9b8f9bc51468b3a02d2892b17c58c2de084c1b1b436ca16080db4129519d58cde90c488b3a0613818487b6a6fc215f63e565f2da6c6d7bd4b37a45333e599451af8b0167405a50dc20f6f894a82bf87bd428a3459d016941edebe2c19868cc451b2e86cc46cd219e00cf40cf7034c01ae40d780d7b034e0369c0d5004d2020022e5d0c423e1e0df822e9937cc0a3b062d032fd17cc05f20de78cb6c0b60059842052237d346c17310a143db543caa1b68130e12a94370837d8668e899b423a017a846586f62172e85cc45cd02ef80c5c3df6436d01b641bec070a07270cd1d6edc85de42fa812d07c10850a03caa14a465f689ee66b904004200acc346622922a46cba1b31152e0678033d010290d30069c020e07019103e8a3604bb8795870d0f6d466228d9746cd219e019ee06c40354030e90cd218cb0a6d05cc464da109836368431036b236bd0db286dc59bd236b80db006da06dd02ce80b5005a5070f01c540e42070206fd81ce01c9e0f6f44d30f6d466228d974366236690cf0067a067b836781b4e0d06061781884257a06514df821998177c0cb6454f817790b6804c515e52223c65fa887a115f050a03caa14a4130ef30e17ee060002fe017f87aac8b5614e801d940e980f7703dd03ce813ae1bfc46bda1af91afc86c0433c019e819ee0cfb0340834981a6e0d4e06d301a440d6a06c5034601a640d6206d0067d018887ab008a7094a8f1bc0ad03d7003c62ebc12878ba4e02c1014280c8a079543100100166d0921f4271032fd08b2ace045af010f80b70040a42e4a10703216391a09048c9b44df0cd1d09a406da06ef838681c8c07381eae0160818748666065b216d00b928b7b048f22918c654ed4914be050a03103368821304a55bef4f54d3636b7e20db33d47457d88cf9ea4414c0252a8d16468d219e00cf80d37034d1bf794f2bd439a112dcec0db40df673a93d2b04ed0f4b037f88d7b46bf219e019ee067e034081a307a6a3d3454dc8f3a9e9304009d6281d940f1892951d6da14280b04d58a252af1be758a1eea137c3347436d0d089160cf48e080408070217110483b281d300f740f3a04eb8e4dc0b081295776504014241211a808d0481209a084d144c733609e8821b680e703ccd7a0906d97a090d7b4eba8d7e84ed118687a38a4a113b409db09a6078a8200a120908c012023636e0ba0b401d96363686d94dd881b680e7010061ae924a1874b03b1d500c100509048876043b83a3c1d4e0e9a42c00515c0e8889db199f21c050e048dae036c01c841cdec07a0958043602e62c0810db40e2607270cdf0159c8acf42ac3b598277012e8147c32d737110aff1b09bc6f9bab3739836d0c8699e3c12d8096a9a8e53528a7f14bdb21a830b0ade836b21b711b5c0dba51db0d7b4360219e019f60cfa6bd50b5e124f0c9b46fd838181c34073804d30dd642a04ceac579cabcf022d2a9ec45b41731171c87214391239191b5c06d8036d038bc0e4a0716039a041f81934864c48c00177921dc0bda15bd3ca0267106da02412377de40c35ed1afc86c0433c033dc19f606810346033e95314c869808416147bb429780a620a67097e2500c0da086d2467b833ec19ec0d1b08e3aa628241233b8192e8e66439a236b80db406ee07230c86884cc23bc09a809d71e3c03e79777e8afb777b0c8706730229c78863bbc5c9b82ae8252a058578ab061402208f18478d486016ac33c57433c035ec1b3c1bfc09948ec9d749c3a7072150a5f050b0f15d0cf0069806bd86ff04c38a46a427104d283408eb91d93cc08c0f2284c91e22a14280f30b2fb481621c210e1286da06d701b601bbe0dd606d7a99e988da2fdddd942bec0b0007bc5e1c01f057878850a78193bed1e06228d818bef0c260728aaf05bb038f941d686d8023a836bdbcdc16480b3c3c1d5988a6e100e108d974366236b80cf0067a06eb01a841b3c06a402402cb4808c41bd109e932af1988a6e101b2e86cc46cd24a540cf0067a067b81a841b3c06a406d381aa0736a32fb0f2307985e04a60706efc1209205886da037b0f00d1b5cef220dac070814cf2375d1bb486d806db81c181c4e38ff5dfa027dd09f88a6e026605058241211a008d4091e5bbf02dec0a547236187e0bf714f8a3118629e8d7b46bf235fd0db40678067b819f01bbe0dfb0703038b81c8c0e5b069b8351c1a9c0da6034601a640da00d4604d3030b8252a3bc703cc2ef251b5c06d614cf2aac1905c12091bac4bb6146c39b5029b21e4509a40a471db704da89e58ace86770ded864bc2c1871701ef2080285cc42a2015141eb607b21b1e0f5685833422843d0459826a0eced37f8b93706bda19e00d0205821dd101e311eec07b807ab03a680f783021668f040142e62ee650a880545074b83d6c0f6407b56c790482464daee45771e8b5a05ad816b81d3ee3920e88079161d905cc464daed610a7206761db10edf518340c1b060f0c53d0db40ddf0703038b81c8c3b6e0bed89cf82e6230fc758885d518a7a1b681bbe0dfb0703038b81c8c0e5b04d3030b872de84814241221e810fe0488424d024790b6a0b8f42b8a2bbc0af0273e0b98875407578c0810db40df607130393848009e7a1536177a768a875407578c0810db40df62ba904004240aed0d54b4087f021f011690910840a441f02b9d186c093e27cb048242c2b153820028b8d08b288b6451d020e858a48826135f3b0c5d9b8b6901edcbd52172e84411d93a1a050d048d06433c019e819ee0698034e0361c09a4360442f8017886034100108b288b6441d0b149104c08271d8aa19e01a6e0d661b022a58109a48ae6069b215a519f61aca0d3006b002690d8110d3c8cfb035a0a58115cc15a61936878c47bb01ee01eac0e9a03de03de9668e8cee036d0a370460c233d06fd81ce0623ab43104d3019311934baf3065b2331c140c15021936852c066bb03884df04d2c75b43adb1d65a33b875cc86781d69a1105d72434581b3cea8208008681069b8507908b2844902710b149104cd81275ac6ff216ae0b5614ec23de91af68d7e579d3abe96d201ee074fa3aa61b0283dd81d3438251ef50f7a47cd83e780eb20f6e07c702c18539ad0960800883a162921040160cafee0cf00cf706a701b4074e03a4e0a6d3aa046cf21b410cf00cf70340834dc19ec0d7e1c040ea8874fa3aa61d53a1ee11f1c85ac5b493a7f74ad0c9b465783e7974f41ef208822d7408b305cc464daea410bb806280314832b8195e0eaf07cf2325916ae37b65d4882c183de42ae9c54ce9c074c404825d27014d91a9c8d4f433c019e819de0d7b034e0e02074a43a7d1d3ca246c0eb2ba7a1d350f5b07b723d5916aeb27a09048c9b5d31a2d6816b605ae03dc23e390b58e39209028a5a05270293c09108651443f8e99c138e11660d04867a034e01385353ce985749c500e749c053646a72353d0cf0067a0677835ec0d3838081d290a7fd74a08b57164f0f7682208e49c86a4a7fd16aee096147643fa1ffe07c803e501d441ebc0f861cf022ce8747c8d7e467b81a300da01295097e3a3d951329d587ff8e8e513b639f20f1d0fff1cfa01e39668e86da06ef837ec1c0c39e31d1283e59544c85ac06bda1b010f728678067d81a0419f4e30e1ffe06000dfe217f00f728d7b435f235f90b4c0678033d033dc0f7c868106a701a000d2206ac035d01a300da015d446fba36dc1bb404d404d30e7f00a6cb9fa5cb6828ec11f48651446d018e40b72351d42cc21120112e155a148e0c2f34d70481484ea147809240651461b27b287ff826f870c207b942d603e5953b085fe179d0bcf81af68d7e433c033dc1a6e0d4e036839c18241212a412ac247a0904b9d3429f012a412ac091e43772377d1b5c06da037c81b641c9cdd3a1ffe392d07cb2339837f885fe06bda35f90cf00cf70340834dc1a9c068c036804a547358078e5cde04275149c0536451d921f843f828e808b2853642700293c4d4e1946146c05364527814900ca29bd106138316c23fe13d2137c09db1cd1812011bac8dda46d7036dc0dacd0b608c4e6860b40d4d609a83937094a83ffc72cc8bf70dfe235ed1afc8d7f4360219e019ee067c067d81a041a6e0d4706a701a640da00d46067d01348668e86da06ef837ec1c0c09a61cb6814d972ea07965cbd221fc213aa7ad02929207820021165116c89af441d259a8241211a0123c849a084ea21fc08b2888f667d048247ff828d814740796484ea11a13284100509048fff1acf0e4f872a00536451b028e80f2c909d4234011a80934091e594c21bb91bbe8dae036d037580db2412a1ffe3946487201ee56ef28dae037c8e51c66f85752478eca620902b3ab0312219a4184e2bc814d4224ec22d435390d528678033e035ec1b3c06c8579d0d1643462346d0cf00cf7067d81b181afc06d20dfe2bce87ff8289871fc07b95c8401821c8bc2e5d177e05e2136d040142e6211b1103e84f906338cd204cfc10050e28b00f46dd010640df813460b0229bf5bd701b68641687380388a389d1b5c0db7039281cd46686cbd66b5e14da0db01c9a53648e6e439c21ce91b5c06da06dd037580de2a67e0b02c82e70c2b8ce1c7c2a6c90e7086da719f0fff04ed8894c467a27cd047fa1201415e07be459d858042e3a1723097e2bce82412326d71848b5a05ad816b80802858205c7a1c850e448e4646d701b600db406d6071781c580dd808ff42402e348103e882e3851040142108211c57b4276d971c4ce11af68d7e4360219e019ee0cfb034081a3019f41295087237de9c5da2fdc13b605821b9d8c0810db4cd1a6e72b75d04eda8a3864da3ffc0c4a0caf07cb81f2971580f9e4673018006f9605a03c930cee0e3321609bdb4e28d0c4a0ede07b383e5c26981e4608008b9747ff8e1dd0a840a86054383d680f5c8f5f07b303c5971248bf7030001ed919dce09671028cee1c1708d18157c8d5a46ada1ab90cf0067a067b830dc1b3c0d6f06c781945241244020f6c85a0055f235690d5c8678067b830dc1b3c0d8f273d38615c320e1bd70d6876803b8a18000b40dce60f248f1b030009121b9cc2e5d263e060c0a1ea1f140f9cb8636fbf0cee70b9375d1c1ca3fe87ff83e3c0f92076a09a6078e8200212051ffe3839445d81178117e076803b523b5c0edc0404048383ae97096279f5c17234485fb82ff82670b80d06bda1af946880678033d035b81aec06ba06bd0e029151e0b1642c6232e890fce0b01ffe38331c1803e3c0f928abe1f0e07c508cc0f1b9b9ca8d55701aa3c720fd0fff05fb8e0981f1e07c909a5878e9c0e016086040b3940a080ded84d7606da037601be1ae7c120919368b5a05ad816b80b9085820390a39191b5c06da071781cd0541891800c99242f11e389fd140fc3ae90c38e01a21c8129554c504004240a3ffc1176045e045f8241c090a0ece51a209b7d15764ec6080084814407021bc08700439048781d481d4c075503ac24ce119dc0d7b433c01a041a6e045942980df8d13b60e875353921f940821b680b04d08a19dedd7e0c00dce6116caa5a08b505cc464da30680c1c065a0dfb21c55528e38ba086c30d4188ea120111ac300f0567a7f815feecdf26c7a10e46c75075203aaa8c884fb07988240a1209172e891e5bbf2126809440410024422e3d146e0b5e027b22c6d0ad405e60a990482439a21cd938c886da06dd039181bb670be0b9886d6436e282511b5c0dba03888393c4d320acf456722a6c0bf0177a1bac8dda46d7036dc0e4a0e2765df0401440fa15380ac887114713a36b81b6e06ee06ed246b847fade351bb48a9a6ef505cc447fa37591bb48dae06db81b580e34071e07138c7a9161e0564459ba17a4dc841005090486d6037726f091340564836b01bb80e4a337c19a0237dd1b6e0dda047fa1201415eca62233cccb215f6375d02c00cf1d0db426bb138981bb00df00df6039a014446eb435cf1ef5068c094ab47f86770dd21250c4e95412c7fb4a3fcce48c804a36c28a0d87e160c35a642888dcec539a33751ba38167995849fe0268c37d81c9c1b8859be27f88a283403853da7ed82e622dd80b9487214723236b80db4071a038f01c941c4c0b0f6a5b06d9549bb54f9b4e219c014f60a7e0803233b81cdc8e6f439c21ce91b5c06d8036d036e81bac06f9038881c600db20e4e03788dc3d15f605801b8c8ce8c2646838208028aaf1494a23b842e215926a301b1b421b0ef794b087ba82002cbb80814b3e967af063613f536ef0b990b975b7f21898189c0c9f03b701e140f6807ce43232365d0cf00d1604ed04a5468f0842641c104004240adbc51176045e045f824381d6c0ec6076b81010120e1b1b4f3f127c04ebb6ee82f4063684538db8d1dde0f3603d426c6c0900a42f14cf0d6d408c498826d5c361f1b5d2db006d9636db02c10d998d8dca1b45212b4591af404a546bd4b5d4433c01ab91af60d9e067b8363c0c48b5fb0787aa0182540db181e1e29611a0c8f7a850b8cc34676eb437033c0c108312410050b98854502a30dac80b04d462080285cc5b58a15100a8a05461b1e03d590b04d926264636a91b00b6a882130da986d4e36a84991816154ca43bdd0704d678872410050b98854402a283db96c780f564872275c93c08d80e080285cc4453823bc69ba35341b310d8ed09640966075b03bbc0f0409da1b38210986ceea921146d851400a22344502002120528360f0f46730d9e113b60ee748ca843c00c280441094a8d830312471a5a114d9c81deeb45216d20c08d8724466c0b04c3926c3e0582159a8d999233635fa1484a3b9d111e0c2f57950ef756d20c08c086cc392080285cc42a2015140a8c0ec6079b01ec413b4058215ea89edc6020b2e6436d01c850e448e2606d701b601cdc07161b228d9246c7c3d5a6bf429094447830bc57bc109867469d72460f830bc15bca6f30af504366c793444172f05855fb705826be735f11a2101001172eb3a6022d21128112e2a311b12219e00d8c1c7b430c8367d0da48ba6433d033ec51ca0680068db6208200233bc19fe0d1619f7840a946d8d8550a6a12fc46cf21b490cf00cfb03408346d4a1cd145252a8d16468da9fa80cf00cfb036301b48e21c11651b1c883a044b019e858a4b5a209112c9e5ea9061409b31e1a3c8b35fa1a2c8a1b45212b5e8094a8c0a845b4d7b05cbc14d425f88d9e4368219e019ee0cf66bd509da138a35d18340a1a110cf00cfb0364b0368eec874045d341a041ab4d75208008b97468b2345d0d188d1b433c019e819ee0cfb06ad01b180d580d7e03690158168b8139c05f301080557415856904158267286c6e0a22354f6b9d3581090135a9475f01e880ad426bb180821b680dd806f806fb038980e680480447fa11886b7835bb467335b69adab5b69adb83ce950ba31e60f5135b31ac087a88285040b0793485312c1004681326879e86a721aa50cf0067c06bd81b21412cd57c6b4a87ba42b531d09abd815a9aca4138826d42098147487ea4cfc8a6e37450cef467b233e93aee8678067b833ec0d8c06d003602bcb935d8c0410db406ec037c037d80e68048058cc0d6046b108ce61ef531981ac08a28d1ef489db03c6253a189fc41f81934864c5a76aa83118ced5b20b98b56a535d8c04120fc06da0a080a8310dd806f8039a02e9c0900864c5a76a18f04fcca67a68040f7a428501e5567e240b2223e85ca59e20482999e87959a28aa36ca28410010902927c1aa4ad5186a8428a348cd8c0ac0dd8048044ed81e49391c850a02350788824121b5928fc924546d701289215c10010902b543445d81178117ed17a6a70a6bb180821b680dd806f806fb01cd00900b4ed53dba99e9451ad4d413b646a619cc72ea15f633c7436d01b640dd80e260727352a981cac7a90bea806e0b0034661a9323ad9a8d4d4896a348ec61364076599d18d19da8d4995542ee8a4e2969052802dc893f95b50f5682888d4591eac8436674704825a7121e081deeb29c1a84aa9141e1e843602850120111fe92eb0eeb2a456a0b08e602950504822334e18787a3398086c04824240223fd08c409fb047304a00123ca0d303baad37918be0d974366219e00cf406a10352013c0bcbc6e11965411a0818c10050b98a7c34277041f85418864c45d3817e4133e841912f71b1b69bf05b50290849993dba99f932ab2b285cba1898189c0c4f064f81db80f0a07b402e70327813b434c342840299814ce34c9457d816001eeea9735e9b34c21a3c019180f9cb4c159b91b1b9a5e210984f6e0582180821b680dd8a67e0a22346a1a3ead2c5252a8d164346219e019ee0d5a067b348c82002d23d19de8679433c019e80d020d5a06cb81ab00d740d7a045b211690ac28560432401058084007ce5a4da225ca11412051ffe0aae42c10c041672826bb036d06c6c20fc281a424f05ba9a3fa33dc0d5c056142b0210010a94040a42aa01f010b0433370d8d9fed8200222d9680c116a1a0c068c54c50f77421b0d1d068ea864846cba36690cf0ceee4f381f3a0a6a052e029804a5542ee0d164324019e00f9ca96e593d0afb02c00d0147bbca6503b2c3bbc1e6c29941e750f6e078783de952c2c4b60b0ac47a080809074f3f3335172f102e1c2f1de024430cef467d219e019f60d5a036301b010c2c161477bca36c688e8678034081b1852868624468da9fa8184c47be1a2c0d9e67730b061def0cfa5472b339894aa34590d188d1b433c033dc19f606c606bf01b48e3dc129048f4363d0d928cf7067d81a200d08d0ae1ccc873546d7036dc0e4a0df766810479423d21001116c845a420a12619a1121b680db2d01e1c340e46088fa172909048c9b54a52453119bc6a7e0800848142c00a4252336286d138684df1116c890608448124066661f86441f810291134a3490cf3296152c70416522f26bb19be2a0d894aa94399e3a1b681c4c0e4e19fd29c8966f80a9e159f0401436c837d81c4c0e4e144d0207d66f832f3133f06da678f2807123d04814244221ec211288af457f089a8200235ed1afc86c05976219e019ee0cfb03408343c0d180cfa023cacf682054a6296e34120511b633c009110b9759e921a2937880cfb65f9048145cba11e908f288c7046d812211a2c867806cb84830df3c12091bbe0e465047295245bda7a3872701cd08464100109028490046304984457c33dc1a0ca8865286a870265304004240a1a041a1e08b6422d211e908f28490020a020fc0938439a0d8c86c9433c033ec0d08a88615fc044c08ca845a8200a17310a88054502b20f56980821b681c9c0734083f019311934a96f65cd0acf59c28ace836e250649e9c30f82734504026744654a0f4276d99f42b3d159cb389441b017b94c5c10056706099e4212081f8200acdec2e64173166f80acf456722679153c05fa0bbd21350b9905584d4d06d9436d0a5292298852c355326e9436d01b653d2c1b590db286dc46d701b681b740e66039c0393c20fccd1209b0b2db0973040142630207d08d404fa428088fa8200a1731097809775ff105cc461f815011c2e8e1a470da36b80db40db7036b01c200e4a0e57080ca4aa54d0884bc1344811d022fa1826131e177a0db20df607273340832629a4c64d436dc39cca6c82a041341525a13460a524be6605640b2144c11fa08fcb0210dd90cfb030c93a8961904828e330f9e82b02a381464c1001172e857e14710cbe051cc28ca0ac11bd809a30b570eb10b570ee304004240a2e5d1176045e045f812140ee285a507672cb6066228d974366219e00cf406b9035e035ec1ade26db136fa2e990abc49ee0c948649534c23169328c33bd19f48678067d8365c0d800649432526ed88fbc2e5d17341215237305cc439281ca597b428ed353c47a42e4c1b388d84261c0a521416131c177a0afc28e265bb0bf60bbd06080289064c82120ace839285de85bb02abc2cd49a654c8c11902438c4fe1af68d7e433c033dc1a1e068c242d048245cb26de561641b641bec0e4e0e21241f8525a13420afc0aa60ac10400426d2105426c4cb5989fca48826e415f8e4ac10050b9884b225130481451b085dd0a4a05260244219450b604bca09028c760a66a14901b2e945f50bba19e0098204c0051d028ec27be8cda0a20285c4803239b90e748dae06dd037580de2a67a18b40a3b24bf0efa03d60c4790a343ffc4942859e077d01eb01d9e074e03df23dfc1ef607c1079f012b0654026c8623d06d9436d01ce0200ca62a0de29b7946dd01ce880343ffc519032835948a92850b3c0b060f7d0fff189fa365d1b368678033e033bc1abc328742c1076a82c103ffc0b0226570f730fff19400c2dc3df4100109028b9759202109864ca845e045f8101048f2263e47672365d1b369c95131b880900cf0067c06ab81ae41af60d9e06af02cbd27380be60aad3263421b24a18240ac4fd627c297906cba1b311b348d9b4e4a853a063fa1295033c019e819ee067c0677833fc1aac0d6f06bb834180d500d8f06af01169116c8624532b8c269120c093b0a21214d9197c4e4a647a323c585b8ecf985b874e9915a53a06288313f531f092850b3c05a0077d01eb01efe0f7b03e083cf80958302344ef31fe9914ac2dc3d64c89d616e3bea6436b22342cf0276c78d4c4fd1b2e8d9a433c033dc1af60d9e06c7abce8256321382412326d1bbe0e46084aa2d6816b62e3a64188ebf079f2167852f21608186e0f3b985c32078200a2b3d159c854e402331ff43b403ded0b3c29694b040a4ac63a01ee263e2c7ea0a22c0de172e8d9754690d9a980821b680dd831f50288a8a3853d840190e748dba41c3076c07bfa167852d2960807bb2a4ad8e8410050b988acf53660ace98eb0c78d144ec74263bc302318e821e2913b6c77263a089de02412326d145c0a2f0288844fd4b14c741144ec51e0ac88a9b02ef217d581cc275c6380853e053f014f013b609de17138bd351e3e8ea603b601e041e8c07b003e6318b82e62326d625a8c1b060f019641d4c076c03c083d180f6007cc18cc214200958048258ab2321c142e050a0797a40b10db40dce06ef8381863443023078fa14a4d35c10050904a4e6445ba221c110c091e44730226c206023fe6308853e053f014f013b609de17138bd351e3e8ea603b601e040f6010f208ca843c0252a141e48e38b691811c326d625a860a032c83a980ed8078103d8012b01436c5de21e411950878314598b1a19c019cc0535097e23e6d62b48d9e4368218200cf00cf718a7a343c19ec06da14e183dfd238e0b3e4d49315818ad2321c114e3023161003c7d252a30fc62310f9b4e13ada482412c50c1f368cee03040c53d0db40ddf072310998200a1b641bec0e26026822b39159e842442e305a214bcb14288e3b01d82d1313f96100476c0b44313c0325231680c5c6fc21b2e8d9a5898a19e019ee04640463833bc1a0c144208e3845a86cba48710cf00cef238f0482464dac48516b40b5b18920b89d171e8a7b602b0a7f053d0c0545c74c47914f42fce212b30cb0b9904ac028888ff98838c43061d885cc464dac0d113b60511060d0306c0c1c0c1e032c823fd205ec1f60b988c9b4314818a80a22c2f20b988c9b587ea18a40c540c56065781e450a2230a4617330ec42e62326d606889db02888306c183c06591875a1b591b5e8dae036c01c840e04304c61270f1f606905cc464dac0d118340c1b03070307983ec1de00efc0f0603c303b9d6020851104ed9c699866a1e901e9e0511186a023fd08ec30b71e7d0dd646ed236b81b6e06d603928389d4ca4c3190f8cc2426020aff6436d01814181e49ca0b988c9b5848218a40c540c5603c8a1444614830b9047fac2dc61581f06615a07c1531b81678608c18924f9c100609048dde038b024790b6a04940ae330a946eb236b80e3cc0e60900a0af46ef21b601c7cc0e60dac8daf46d701b601bac07210384823fd61268539373b048145cba12214f64887b0eb222f1c2a6412090b9484a228fd05cc464da4a5460688c1a060d81838183c0659078fa144413b6307d46d7a1b600e041a6b429c8295ca3f4c1750d928cfb03420c1950a7230624200a37591bae8dae036c01c040e2c09cf42732223c08440459440fa21e80a9c15c211feb0400901305f436d01bb011fe84805820305e94e1898dc7bfc12090c48b04b46eb21bb11b5c06da037701c041c8c304c05cb217290b6a091e44a3825184e7c14e4d35c23fd0900b04007bfa16784048064946cba19e01af60d9e57970401423a882bd103e86ee42a7020b9423c2dd923643818d35ca73542e435ec1b3c71ee09048c9b42888bd3516b40b5b078da2e3d13b6c0560db4c0425442aa7b152d0a9090cf01d7743632bcb84df2fed82c2b014836d039180e70100636e70481422d2422c0892048855188422437f8495252c8391a4e263010436d038995cd41ce17eac10050b9887114713a1c511b5c0db706dd01b580e4a0dda037e0207d11fe8846109a84d08200a1731159c8acf42ac81560153627ec103f12d20db929b95389840191cdc873846d701b680e220e4e532304d40200a17315b84842616e98bd305fa8854402a283a5c0ec8079c07ad81ec80f6a05850256015910e228e2646d701b681cdc10064df12f5446730bce85e7c129502562fcc83772a7246efc10010802848142412bd945e92881a021d021d80878091a048d81d501d5e058517cb04e94504a86c646c7219e00cf4069c17d601165087c087f092a21221083c12ad465baf21820021205172e85cc444b0112408a804885629228e8104c041204db299bd183e061205af02e99535e911f45ef82a6d354c1001090285fe0dfe235ed0d7c86c0433c019e819f60d3706a7036980d220d3f06bd033e80c382f7c444b011240910ac52451d0209809c4817e08008481422cab381087c087f02dc010290910841e052701391186e04d604d7030bc243e9bcf42be2191457aa8cbf45af10fa8200a120908c00461048b812301db60770047da16140a2206ec4843a51d10db405b402e1295287c701d640ee40f0f07cd81ea41f3cb72e4e26b71e28a08cfa4a2690f286730ba3d14f60a7e033b019d05e742f3e179c21804217051420d029195433c035ecdfe41a315b6e43c2160c04004240abb785e4c2f315d3f0559159d04004240a21e808a8043e043f8b1490910841c020f029397914326d0ef0077e03c320d59781830fc274a10b80bf82a09509ac09ae026a81b191b1c8678033d01a40255a86c206d38b3810b7010d445df018b0197e8bce45af02a38171e8722436c01c581cb454f208028bf702ff06ff124fa86be46bf21b010cf0067a067b833ec1a9c0da60348834fc0da00cfa1670230dc09c885b80328a188009ac05364322832fd16bc0b8f4390a39191b5c06da036b01bb01c4cb8aa0800848142e62326d176e0c1a03070ba8510f40454021f021fc58a48488420f029385d7285fe0dfe249f50d7c8d7e433c019e819ee0d4e06d3034fc0da00c370272219450c4004d6029b214280c8aba9e274a17f05412a1358135c06c646c721b210cf0067a033e04ab51b4e06a9029b243510a14062c0797a32fd20588b5e036d038b82b8c100109028459444b011240910ac52451d020985d2a13a516ea282582ff06ff11af68678069b8406c90fc17311936ae2545fb8180437f88d7b435f235f90d808678033d033dc19f606810347035380d220d3f0346033e85c4e0b0617360b981176e0c1b0307019685c860511022ca112457f6841058a505cc45dd0b90c0a22045942248b2e958a48b5e020802e593078391a080285cc572b212c409640778137c214440db40df6133f04004240ab90c08b2889602248122158a48a3a02090249d16bc0b964390a39191b5c06da036b01c954da41001080284815521010f810fe2ce04205212210b70041c020f029380b9484e44390a391909ac0dae036d014d90dac06ec071301420103e8480420d0acf82412b87464dc4e94217010f008ca85140504a86c6433c2e1085ad02d6c0efc07c403e3017210b0a07214723236b80db406d60392adc38200212050b988c9b461f81a401b3c10eb46c7219e80d840da716eea21e85484043e043f8b3810814848842dc01070083c049a0956a5fc1160c0cb70613828ec09aa0c2f086a21729177c062c0390a1c89197e8bce46d701b6016bc0a8e06e3838bc1cb408a602be21838185ca6ae08008481422ca2258089204885629228e8104c04e22f77060a075383b680f040f4703d883e1c1f2e04ac02c289c4c0a2229cd137c29aec0db40e265329127c16de03db80eb2077202562db396db2253c252a934543462473cdfe45079266a1bfc232b2dad0a0f24cd4232a9bfc05fbada584a784a55268a868c45fb833dc1afc1bfc07c729f182412326d190e0cee15d50b279144e0a2e051783a380e90076103bc03cdc0f380f4703d203d381e9e058502560289859640436151d0a6fd0f1486da072302e590b948b5e02dc0b5105ac6889602248b5c1129e1295422a84d151a2c868c433c033dc1a6e0d7e05cba435109c405e2377f04814a0f2ad61544e14224340a1a0914be0678033d034581a3c2cb309110b9756ab011610d02868248caa19e00cf40d1606bd81a70252a2d2f54a9043e043f84d155a5604004240a507956b08681452d819e016ec0cef068b01a401e7c840a4dee84888200212055a5a86814341246550cf0067a068b01a401af60d1e034e04a5459742d31421f021fc5978b14a172e92ad480da178886a4b3695a4e9295468b219e01b4cb41e080084815679219e00d1c0d3706d30b3ec08b2843e043f8b1491076041e168381221149c093f4348a1a490cf4067c035f0367c0d4012fc061b840710ca284d604d70a4e886a42e5d0d188d1b467b833ec1afc06d2061b84bf00ca28c27051dab3b82002115008922cba56292346d104c0cfb080d982482002120519de0d1603480b38108a8089602248b2e90910ac52468fa28e8104c067c069d813884d7c100109028459421f021fc5978102a0800848149d2843c0252a2cca433c01a401b3c10eb46c72363d0cf40cf7068f033f9660c10010902867e034701b1821d68d9f433d01a4459740459421f021fc085c8488441da6948240a1150112c044902442b14914740465124f2c4315e2a299814ce2ca64340a1a110cf00cfb06bd81b242754af3e116c845a5510aa96854f6067809d501b195e741731592c85dc05dd03abc0ee0058502562b638583010010b988c9b55f122ed8176e060a060d0306c0c1c0ea603aa03b6c1e8c07b003e601750194e04ac05130b0d9084c2c6a4340a1a090cf0067a0677834580d38145003040a6f85438aab31629ab13c08382ad2078fab149104c101b255b0400562181820537c2a1c55598b13c1e3eabfb1629a107058a4843e0413011650a601295468b21a310cf00cf7069b835f8805caa04200c1001081493e4085d040144ed8b03c103e84c4026821be51bee8dae06db81bb81bb4a67a28a08cef467b233e90cf00cf7067d81b180da006c0097e04ea8579675de0904abf81615a9b210dac86d946d701b680e420ddf213310970b952c2903042a1d960b8b088116c845a443d0a9fc0c10afee0a6a1295468b21a311a368678067b833ec0d8c0d7e03692bce85fb8a6f855662a96494aa1a3119ee0cf6580f06d64a3f236b838b2149e437c8326909f213460800840155fd81161087c040a420e0207d0dac947e46d702399215c1005111e211d55130681468321a110cf00cf7067d834581af60d9e035301b24252a12fc15ac2af3d17ee13aa021b0a6f8543884f204fd850c8200a1731579a854402a283a5c0ec804ac137c21b681c4c04360ac908da127f0e2f438c236b80db0072107379b73955b2bc895e5862482560a9155bccaad88fd4273914de13a60d029329433c126385cbaae6d0a6a1295468b2345d0d188d1b4a14a19e00cf40cf7067d81a580d8c06c5067b035f80da413aa09df081ad0c4885e40e3d82f9c4f6c30ea09048c9b45ad02d6c1d3e076903bf03d6c0f8807c602c282898171c8721551f0e4682562b998727299495c70ae0910dc0741074701d281d4c075614642a5cc17eea6e60802848242070207808c00461048b83b6c0ee0058505130513023f410050904ab76440d0206c12340754075781614144c0436140ea9bf8200a173156d2854402a281e700f6407b502c289be10db40e2603040ac782e62326d56b08bba032c01614144c1c66473321cd11b5c06da036b039184d900b9642da9c64824122e5d1936ab0d465b819c856728a2e051781de00f48058505130309c14760436151d0a6fd0f1486da0a0f24cd41c8c06824994a2e590cf40b5e06d3832fd0bc04352144c0b06159723c19522c1c050e048dae036c01c841bbc0e6f509105cc464daa5211836060e02ea010d8564886081559aa1d958f822d908b4888f03042a8d85cba1a050d048678033d033bc1a2c069806bd81a70184e0a3b1569026d9265284da42f104350269417311936aa5445db830681836060e060f019680ba80ca702c2828981f5c87f81536810d80c100f9f54df01f6554ea2a964340a1a110cf00cfb0677834580d2806980358035ec1b3c06c902b404bf00ca287d643fa83f980fe207ee150e2aacc556caab815538ab480fa08fb649568134855908fa743f0a3f5c1f8e87e80fcd04004200a120510fe043e0244210290934041c0a3f081f8200a12091f748fbb07dfa1f451f8c87e5554ea1070103e86d64a3f236b8128c07210b952a4215502aaf85cba18910c304eae0a9c13c04567a89a06ed4aa0c553a07e507e303efc1f740fb603e8270b8111c86e246e3236b80db00dd74c530481444b0482d51c43c7d09a4140507d3a3f5c1f9e09871f4d08b6422d221e8111e2a8d42a70a9fc159e92ef5437040155418a89d0934147e040fa1564159c8af7494b87118200a1070103ea11d28fd13c042a70375d225c15c20da086d2467b833ec19ec0d1b548504ee0e1b871901934a924150da31bd0db4397e54c092fc46cf21b410da48678067b833ec0d020cf6068d822d95484116a50b608b6422d2a96827542827508b0d7e4360233dc19f6068c067d2a4282412326d54928a2e051781de0144c2a3a03c525079255c1a06548a0b06135d89a65506c1614144c0436283704004240a21fc087c50fa1b5c06da036b09b214dfc10d813b68c1e283c86814683a19e00cf80d9e0354918c8200212051afc86c0467b833ec0d180cfa024424224205410f8a1143ffc1dfc07ae099c016b03dcc22d908b4887f021f144294df0a71809048ddf072302e590b9485b5048f2719009440c9a447fa31bd1bae86d81cbd29a9537305cc4376037d81c9c07341010a23fd0bbc8c9a45ed8281c4cfc6c6d0b049c4e1ffe29f144ad83bb81dfc878103c203c390c000ef642c282d58086c051153b30fff14ec0a79437f81338078783e6c0f520f9647cf03de90a22a76e1ffe077a079b81eb90f600f6703db218000a2207aa42c2810d8539aa6e61ffe29d554e807ae87ff86ff026700f9645ab0f7a83db218014aec29ec14fc1006473721ce11b5c06da0388a962836d0397c0e68a6ce09048ddf072309b1c5cb43899360c16c815340b964567a4bbc723416144d7626f8538981b681c4ca64618de326a1936867506738cb682b92a6ad0e2a9264200d0b96487e85729389a9618240a19451b3c86d2433c033ec0d020d1b09e408b6828720e0828827df82e6216c8153405644a4582abc0bbc858802f40b1f82e62a584426a040142e622b3d159c8a9b02a709bb82ef412090db29245436d02dec1bbe29525065891e824129b210db29245436d02de816f6a53e0db406d952c30d164d9f1baa8d8da1b650db405824df126c842c281b650db49be221ee9a4e0d8c4a5a0f6c860051470a17030026688bcb062485830a53852c22951436d0389851346e2252b810060c289d42184c0b5f15ad0b560f5504300433081f830a01104116c923915af06da50210897022d24c44c5ec4c1064dc391824caa52a1bbea0820db29245436d02de84fea4532095813ec4dc10dae036d01bb80dd8a4aa08008481422d222d910fc0440287d1b72450b887acdafc18c065fca28d2058930a200d0826136d0401424121171116e889b021082479092823ea0802a7f70b9906114c9d05a850bd0b760b350482464da28b8145e150209740a3e41d906da0e01040044ed0a36c21c82916146a8a4250ac2856042a401080205414d425f88d9e4369219e019f6068106ad0346c116c85604220021f88854a39d252a8d164346219e019ee0d5a0363035f90c2c14d425f88d9e4368219e019ee0681067b0439022d4299814ce28eb1473a1dc5084c1f0e40bd0ce6142a8a12cf97439981c9ea2d214cc28e7421302d5d3cfca1b422d4a38d45ba86103aef11d651c10d5a4e4986ae8200215850ac08a9625ed0b5744a71d774613033d9469e8cf7030c1df585cba35690d5c8678067b835ec1b3c0d8f031221844184c73060aa4416a0aa42e9a0800848147ff81018101c080f0437021bc087004390487839f80e820e8e03a503a780ea08ea603ab0275d459c41f940fc12b0512c28ae429a8966497e4a288514a8b3a145482d583a64144416ae7b1e0d9297332f2d051110748986d327c276c1d0ea8610956a19e0243e86c60309062482e629c89181e05ee159f042614330a248086c1d3250dca87403ac233b80a2411044340a1a110cf00cfb06bd836780d9210eb0743a276c3636a810436b21b710db40dae06dd01ce01ccc0e4f083f032690c98a81446a10b3f074da6c6d0b046ec6184c27c10ca311044340a341926528678067b835ec0d5c731e16740b5602d284e303a649a4c326428ec4d4e8c2734c527c609010a264db3261b4c7706814683219e019ee0d7b0697143b85cbaa13c0c48922146c7a179893cc2e5d178e05e40a4c856185cba2f9817ce44f24de82e5a1b5c07150ae10b9745d32a0c40c488c270240a2e5d174c861805f3813290d2c8d2e433c033dc1b3c06a80328a14500a2a14da080086c646c7a19e019ee0cef069701329132c897f273b0612025b115283122184886a4172916f40b7b13fa891e83262a05064d41b681c8c073836e706ec039a023fd0c9888da031c0b2e82e62326d18f4063e4d1f06d90d8da313864da8c180a808a46065b239b94f961ce25002054042412326d148c049824d30c9b470ba1c391b5c0dba073701c90196c85b6172d268909a104c40262a6858d6a0c9b873321cd91b5c0dba036b01bb81bb682f2485e401a0db892d20bbd0d1653db219e00c226bfe19368ddf4378a1b681b74111c439d255b93e384808677040190f6c8e6e439c21ce9485e0dae036d036e81bac06d90378812014f8e04624c51042138cf06ee46efa36b80db406f9073327c2906f048282412718408d2247a1bec0e4e4495061827e30c9b481624a4908d006da0a3a21ce095ac894c4f4423fe0b046de6172e868c467b835f8e4041001116c8459441d089a881885408200212050a5c05280244221bc087011660db26c6e0dd80e264ddb05b6123d04824473045f0fda4275d3cdc177915362b3e160c9b66172e85cc53bda19c014fc0cee0803281790ee28e6e439c290bc17340bbe06d701b681d9c8dd6037c81b641c9c20280240217793bf8a024090a841580c9284d04f84018143b2c9d544ef027610ee3275753ba09d8025f8817a151e048253b2081794c362253033904bf111fe8d9e433c035b81aec1f83462b84248958c276c1d7493a521a90ce640bd0b9746cf21b410cf00cf706ad035f8157c9f9e174d0765458326f185cba2e68177c270402c1274f82208ad782e629c504df086da072701cd04e4405de43b2a9d1119cc9c9a4e6685491392235b91ade8678033d0355c0d720d7b06cf0356c1b1c0abe4832871ec3dfe419e0c24062446c72363d0cf40cf706b7836683cf00771488e2315c0a9216320ee2907e3f5b2028135687718200a17310db20df60713039380bbc948b430282b39156e05fa040fa20d84cfc6c6d0db29245436d0377c0e7026f3223f0d0f434421a250cf00cf7033e035ec1b1e0d5e430b0afb02c001d95086c26f103b8a33984df086da0713080a04d7e9b0e1bbe0e46039c0447d0b94848253580c9b821b26d9848f211c840fc2adc40fc9b20090088ff4234a63682412326d1bbe0e46039c0447d0b948b6605b3a6ae936426d987ff82cbd0b2c8ccf0b75063a05538b2f824125130286826c14240223fd0db40ddf07230447d0b9484960251091e82ad02ad80bbc8a9e103f26c5080305ca42da9266842f810c840fc18b84d50192a1c9c07344d4305cc45470522c0bbc8482464da1c951c9c8dae036d01c841bbe0738088fa17290b6a05b40890091e858b2163116bc0c57226f13100bbd118324f70c2709b505de454f201188eb93ae8205225fc5d3417314d32208c464d22b39159e85f805ed05de89e105cc85cba19250c94863a23bb0a4e127f05cc464da31f818f605de43190cb68240a3ce80eca074c0911040142e622638098c20c90bbd05cc44bb812f04656177a19f60cfa238f04824e32045310db406d903760120138ec26715339a5f38e2841209427e247a0a8094c3375704814363236390cf0067a068b0347896d41001172e8542054301e681ebe07aa455f235690d5c8d5e433c033dc0cf80d9e06c78366cd44427683a945dee0c9486494e00a316c0c7248760934247a0b0498ea184c6fc2080284824473811d4123c86ee46efa36b80db40dd6036c81201103e84620235214c8767291e440481926160c114c436d01bb1315c1678bcb41005090488d60e308207d123c88470377215911b5c058e37e91b7941c10dae376921060905040045cba1508150e0f5743ca2317c0b3c853e0f50879e4673016790a6411050f7412090912091f12a3219c40ce40ce602988299c0a68256112c3a966c0ee207a803e703e681e1c075803db019451b3c86d0433c033dc1a8e06a206bf097901ef4a5f6437621b681c340b061092084cc2a041005090485cc4240223fd119e0496058304f78223e881f436d0211c1c4c0e4e0567215911536499e15741d995250a8f1c485e247112e6015014ba807994234012010dd886da07230967864dc2e5d0b98a5a7462b818c4174c8bdf12e405de8241212540930092e4b210c9b42a0296e91bae8dda436c036dc1cee0df712dd86fc4196c852c238525a90b990401424121731090088ff44678125808ea2409040fa1b590db28dae036d01be441849bf145e7817b0268c969508c4967619368480437621b681c8c1a6002a028cdc961413d113f613c20b04962212de102a2624367a0902865146cfa1b490cf40cfb03488346ce64412011bae86ec436c01b681bcc0e460d3004999092231b87ff83e3c0f92075003b503bf80f4007ae07cb24bf144a888cf12b501ee54aec22e8423a234e8200a1c951c9e8dae06dd037580df206dc047fa207d108c060809a10fff11a729599478e958e45d08fff023a81ef916765c8e1ffe0afb12a383e590b00255a0f730c66196d22544200a1209119e0496024a88c180a80a2aa4392a393d1b5c0dba06eb01c440db808ff440fa211d01148491245412091936a4a645370125409300a3f029082918125c048046eb2375d0dd88dda46eda36b80db006da06db836e80dac071a038f01c941cdc0e7a036f037bc0e2c0e5e0723037dc1c4e0736065b2199849c889d702e62946515f623ff42a702a6ce41494544a248fff128887a087ff81f250b0a84924a1e8b06424924b51e1d040142e623ffc1f1e0efe03d701e5949fca0a6431e017790c0c0c9a45ed02f6c0acc883740230b9747ff83e590a1424f210bd277f11b348b9a067b86fc11b1e4b5249ca8b7e055789100080285cc42cca16690c80047502ef290d840fc161822e43ffd23ac3ffc49989a6007c781f241dfc07a003d701e590f7289d702c00934449780f96463d01931416c8b7e22df0fff1267016807cb431e80b12929e1ffe24b607c781f241dfc07a003d701ef90f2c87b944eb8160016760fff125e089287cb42e5d0a141dfc45cd07021184e6fc216f4172208008b9742570257812be04b003ad01e00173c61ea0ef80f6f43cf01f001d9c830e388c17324684a3f6123a091dd4936249e03e1216807b7c927016763dea167e51fe0904a491424b012011bac86ec46d701b681cdc0e1a49090b06109582e590a80872146d7039b9241c100515f6212b09ef01501426666e60a80a47a02402233d23f41d610b3c3a6e19369040452b01b690a042c19099c1dc50b3c3b3a1ffe0f9642cf07be91e3890bc08ec919e1c34a3fa436d0233c0dd81202155e1666415e12020c28044109948459864da23fd1bac8dd74376237691b5c06d8036d036dc0e34071e036f039dc1c340e4606fb8389c0a80a44652258912519368652066f08309166c8b67161f0c9b466d08cdc65b41e310b401e4a1ffe0f9651fba90fc155e0b3742c48b0f864da3368196ca42a4467890c8155e05cc520921731153c083742f505668200a20bc0a04266e1cdca08946d7011d41bac23fe080285cc423b023fd1bac8dd746ed236b80db00db7036b036fc0e34071e071d0389c103e8ab6120881669161e846905b7090080c84177a0b988642028101779084a857402b2217a4567410051cec8e7746d701b600dac0dd7209511c9031a05918262904f8a51057283e7216807bbc1ea10b403cea08028e1748270e1a82d007b98200a17311936a33f11a008d5c477ca3c711e888f610ca40c7a03262325d0bd005de5081017d80a808cde11ef8207d08ea7e621b5e8db6503501b601b6e0e3e071b930f82e628aad4794064c464ba17a04174177a08028e66439b236b81b7406d606ed904a82e6218f8472c177a0e4a8e4e4727a36b80db40dba06eb0377c0db882f208028fff03df28e544556a39a51d4239990e6a873646d7036dc1b7406d607138376c103e88ff442382cec0f728c0745bd05cc47ff82cec0f728c070326217e00bf2239b112521bf11b74071445bd12fb0e4b040142e628e5845ea177a0c648c9a080285cc464da3ffc0ca42376473321cd10e6a873646d701b681b6e0dba036b01c941c340df706ed8207d0a8088ff44230211c19b4066e059d81ee5456c05de430304d091ae03ffc46c204804234011a4167607b951b5a181818f619320b988c9b42ef21c951b5c0e1703970150118de0cda192f0c9b4376282d90db40cda227d0fff031e01931180e0b3b0f730482424b225491a588d20468e235008cda34a859d8e9b89fd8b978200a207d40f28c0616761f0216763c6a0cf41a0216761e7a16763dfa0f548b3b1eaf0765459d8ece912028cfd188c233d12a4160918dc2c187bbc1b590db88dae06dd01be41ccc8bf20b6c4c3a09028d1606ab81ae41b3c04884328a16e40b308c360aad055c3285040146db037dc103e898f09a122d30877019951cec8e77439e236b80db006da03770375d0704120942560540509981201092c111f436d037d81c9c8b7e1ffe0f8f03e481d400ed40efe03d001eb813ae22fb02a02385d1c348dae036d01c9517041b590db88dae06dd01be41c9e892a08028482512a2233c092c22ef4392a393d1b5c0dba06eb01b7081ec8aa84598a2da463f041f80802a2d20c9908ff46ed2376d1b6e0dba44990481468301a31090c37d80e68892a0b022b3a19ec8cf7061b1df582e6217790c6422d308770199530781cf208028e66439b236b81b7406d606ed903d8200a173119368fff1155a19b819b422ae1158823fd0f72a094040fa2118108e22b602ef218180c98873546db837dc2684301c0c988bf64733236b8394c3ffc0a5811980f1d0ddb5121236e839b48a5864dc3ffc15f6228a1152816003dcc17311936a29c460388a5119b405f8065b24c3456741731193685de430308a5119b40cb64c1e07388200a82980c98a094047fa1cd5103e884706db8389c567410050b988c9b47ff819480b0007b9513ca39d91cee8dae036c01b581cce081f51220899c2ef410050b98a26d02ef2301c44ce081f436b282511b5c05f803888ace830308911239207354567a36dc713c10050b988ab7060382b390e228e2746d7036dc1c5e072006ed01cd411fe864c423a8108417de05c015f5048046eb237691bb68dae06db836e80e4a0df7039b0173120fc1f8a0326213410bf2177a0c64060619350c9b466d10e2820021005172e85cc464da3ffc42e0048046eb2375d0dd88dda46d701b600db40db7036b038bc0e34071e039001c941cdc0de60383039dc1c340df707138150143be8532052f887bd0a14218607c781f240ea0076a077f01e800f5c07964294829580f1c8cb650fb84e9443f284b4025e025dc0bbc881f45ef8263808380ba64268249510c240605031221ee51b1c9e27433d010440d3826da1336850009f505cc47ff816000f72a1ab024ca4b2024ce6f721e1c86120c280624493104da820022e5d095c095e04af812c00e80075a03bb01e00173c19d230f5040045cba3ffc439e84ae04af0257c0960074003ad01dd81dfc8780078382e7836e43c3a080285cc464da3ffc4308a18607c781f240ea0076a03d001eb813ae21a9457d816000f72a1ab024ca1110103e855905672159115340ada054d82c3c0bbc85f402fa815e915ee8cde02e02108459bc326d16de4b0a09028b97464da2958196c8cb70df826ea8173404884efe22dbc08008401424ca6eb510f40678067781a600888081f494a81848083806244994810291b1c8459425c019e8112c069c026904d982c121338e63862487ff81dc40f5007ce07cb21ed842668afb04eb82c19066419290c928c5e42070d9746cd219e019ee0d160354215082a7081f8240a3ffc08c408cf0234085340f92075003b503bf80f400f9643cb2142818be064a46cba1b311b348678033d033dc1a2c06a1035201aa0091089d7051b013d109e08525094a853683252460c2c6416090a3c12050a28051607932317cdf0c8514200c16007b7c84ac28fc0540440fa84cc81e4832c65b4326d0ddc86f146d7036e80e42073a02e522e5916f44502181e499e252a82de19368dd643762421d1b5c06da066f039b8d69c12091c34870e436d036e80dd80724385f0482424a81260a3a41221252a089708b3073c2415048245bd82c180b9487214723236b80db40e2f0376015f1094023fe09028c27031221b191b1c8678033d034581b4e048842d80cbf836b01bb82f9c247a4130836208028482470ba1c311c348dae036c01b680dac06ee072f01bb00e680480447fa325d4172081f42390247908d0046918df1c41137508ff4fcb0b368803239b90e70873a46d701b681b740dd603788120141b823fe2f9c0468123d048250561040825d028f84fb42e5d0be420d2172f0cb64dfc8e6e851f930885d3235ed0cf006c60312233388fd4830c7bd416d8160c447e12f4207e08028482420c8233c22f86e2215747bda19368e1a072301ce00a80912d0b910480505788ff8302064c846b011a8637c4390e63417311bac8ddb46d7036e80e4a0736403d04014241211d503e4233c958c326d185e0cce066f843cc328c376d41428dba060381cd8326417311bac8ddb46d7036e80e4a073602ef2181832642e5d0da08cf706bf178382e621b590db88dae06dd039981c9e13c20c9907341010a301c3264100509048e6e439c21ce91b5c06da06dd037580db206f10240223fd103e88e70467891e8200a39990e6a873646d7036dc1b7406d60392837dc1bb6081f4e212106424045140265412090dac86d946d701b681bac0ddf0240223fd08d208e7123d043e135f04004240a3ffc1176045e045f022fc1d6c076803b521db01dbc04850fe881d9516ac2044428402e5d409085f20f9720479023014483b8c7cbc242219261ffe20104677040190ee28e6e439c21ce91b5c06da06dd037580de208ff501407cb937e0a026032706cf50c9286780e4a81ae40d7805ba058302cb8ff0c142820581d7a0c7404761d9d063a031c9dfc83040ace82e6239380e6805de4326217a064bc1731155e0b7602b222b390b9485e90390a17791b5c1c960ab2207e172ea006031221b190cf006b906bd82e9917cc05f23ff50b974fed87fdc3ff08d9f4368219e819ee06ba06bf02e9917cc0b2f05831fee8ff6065185cba18600cd00ba6435f22c180cf406ba059703b3916ec7e520b0a1f5d45cba35b90cf006b906bd82e9917cc0b2f0dbc87e4076741005153408d602b22211c40fc2e5d0be40cce05d3235ed1afc8678067b835b80da07d7a172e9f5b03b8a33b83f560ba646bda1af91afc8678033d033dc1adc06c6035d01b400c4885120fdd07eb03ebc866805971f9382d203b393eba06514667019a0597417311bec0e4e039a07e2820fc05de463f064c86671f5e85ef81448172e9f84031221b190cf006b905f3017c8165e0ece42d21f9282a802a9c1d9c8b76063f811d80b3888ff438f236b86eb46ee0fc843b390b041b79024122dd824fc84750473865c448f417313884907e05ed8c9a842d012a023c4309cfc143ffcddcc2e5d0b988c2f030d0186017cc05f2075d219451b3e867a035d02cbc1d9c8b7602d2014a418fe0476047fa37591bb68dae06dd01c943768873602ef218c864bc365d0d988678033d036781ade06180328a19780cb82c5e3e489f2f0fa327d583df86fc23ea48d97433c03678eee47d210cb806440e6022e5d1b3e867a035d02f98165e7c3e172e85f20c8d0b9745d3235ed0d7c8d7e433c019e819ee0d6e06cb81ae80da01e464f9a01919199c0651432f0b17832e019100ca2866805971f0f82841f2c8efe21938df846fc13748065c032521b310cf406a4027a1bba85cba18910d8c8d8e46c7a19e00cf40cf706bd836781ade0d9a05d327c490a10064a4df82316cddf47c4118b473022f401daa1d9d06120312236390cf40d6f02a4927b86cba366d392a0678033e0355c0d720d5e055f219a0199c0b2e155d065c032f019290d98867a06b78b17824122e5d19369ec74517028bc0a30077803ce03d1c0f480f4f03d4a150119cc0e17470d236b80db407080392837d83db21edd45cd1ed18efe2193837e0861224ef05cc428507b281e4e85de4954a263808e814120b988bdf02ef27b2837e0864e06139c08828503c9d24d84aa60800848145cba778910de0438021c81d481d4c075602010201c09080758467307a3d17341eab0312236391b1e867a067b81a701b341eac452f84da88c41bf08f548773ceecc216c10b41ea145330297c0a1404594f4906828df8219380cb81b3d4325219e01b348d7b06cf033dc1b1e0582086c85da425023a6e0cf40d27034e1e8385cba7a003d040ba646bda19e01a4c0d370f232297c142c050a025c89af8e8081524910c79dc2652062446c7a33dc1b341e78453304598dd61dfc85cba216c10b41e6d05d3235ed0cf00681022ca2998f2342e5d178e061005e3079383cae04594533077f10c948c3706cba36691b368678067b819f01aae0d8f06af02af92ed22aba0d028d06433c033dc1aae0d9e035703668399e2afa392a18c1032521424186c73723c421e284f1c1e118d9e9bf0820022e5d19de8679467b233e92e2c8678033d033dc19f6083e06cb9e2c85cba439108500857033ca33d919f497164bbd819e819ee0cfb035601b400d801ccf174d1ddb05cba1891244286c6433c035ec8c3c2e5d17341e1c0eed075dce82c784521c88b974677a33d90cf00cf702f9018601b2e06d039a11d77031221b191b1c8d8f433c019e819ee0d7b06cf01b080d5c0d9a3b531c95030c877d13bfe171621c90551061b077ec872473c4e7d433bd19ec9d77433c033dc3b5e06d00ca30c360ef7a15443bd69de53aef0b974938a15813a0273a208008aa602a8810293bca054a24431ce64ee781424e7d42e5d0c187666080092950bba2105845b418608fd474043b9e7726172e8be602f9018600ac0865146af219700cf80d9b0c8d0d9e4368219e019ee0d5a06bf1cc785cba77000ac08d5a46af219e00cf80d7b06cd9da585cba2f9808008b9745d3235ed0d808678067d81a041ab40d97067d015850a94040a42101dac832706cf50a12739a2f048a6608b5058225030b974ed002af90a920ba6430c017c80ca28c5a0c8d040045cba1578107c040a4413048349ac41001172e9d6145cd015243ad80561455f220f80c241d77020521044104c1d8446cf219e01a6e06c60312214c44db44bf00c4886c646c7219e00cf40698034e01b08179c86300ddfa4ab4269433bd19ec8678067b81b18eb6c439110ae0cf64bba033dc283818921ab486ae433c033dc1b3c0d8f097e073ec31241205124c049016370b974e8d27530174c8d7b46bf21b010cf00cf7067d81a041ab4068c067d07439080090e402b0a1528081484202e2f0b9745f31d4882a5043902b0c1001172e9d2202b0235691ab686ae433c019e819ee061802f90186419de0d16035b01ae40d780d9e06b7834180ca2865c032f04a5408b488b64e95a1528de2c100109028fff0a2121029120c0490041f816e8de3c439119ec8cf7030c01b408fd41b4119ee0cf621c90b974e86a4bf11b3c86d0433c033dc1ab40cf606bf02e9917cc10e40ac10b97431221b190cf00cef06bd82e9921c804004938a48850aaa483a172e861005e382f1839b015861074102a27f82e5e172e86514d9ea19e01af61bbd05d32192923144196172e8d9e4368219e019ee06c606cb835f823d61892174c918d1ab50b974e6e02e990d7c8d7e433d033dc1b2c06d0063b9cd085cba1840178c123d0c8d0d5a46af219e00cf80d9e06cd81945199c191a23b0191a172e8b9a030802f18155c8651431c8646849f848889ad8b97820021585397a8416098a0d7b85d321860328c28f809746e36172e8560482f93588e4e2215c39688678068b04a54e58c3568367a105f37e10b9746bd872980ac28d5e433e0366c0c92864a4667017c8ddec1001172e9215020b02e99116c8d06467b81ab817cc1582172e977b0bba019290c48865c05e31bf086cba36690cf00cf706bd836781b1e71ee1dce4102080288ff42522375908a0436e0b988c9b460d830781e3e8452139f05de44bd919e830c0ba68200a1ba00df2105108d90b97461b018640ca29065174d04824e30824790ddc86f146d7036e80e42073a05cb271a82e5430bc66fc704464dc1b681bec4c8e108e2bde0b989c5b193704824733271648a7410050db206ec047fa120108e4418a0c500629192f0482439a21cd90db40dba07230376c0b9484a211ff040148a621b680dd406ec06fb039380900846c420c9c42864ba19310bd031be3816194620fc134609048dfe46ffa36b80db006ee06eb81c30123c94b511ff04824290870b813768dff436c0375c0e44105009010482424a024bc09008b96489186ec820d0adf824121731176c0bb707cda33b816ae103b436d01b640dd808ff42402618d381a06e646e7a36b81b6e06ee07238526848f42d98163c0cb643360c97824121250defc309831241508150c2afa19cc17310c4904004240a26d909b0886f09a50b974dfe019290c928c5e23130b9742ff017f05d3436b80df24c8e09a4136a153405b215bd0721172d0b7a061f057c85231bae85cba6f980ca28d9e4368219e019ee0d9706bf05e0c324c2e5d0c300cce05d326f48324c1929312e13d2092c17f208b908df127f04014268a1341105e40320b988c3f02ef218250e4a8dae1cad11821af70481428b04f08240a3ffc0b748937049f0536862d058c8240a24d88fcc1660161c2c5e08282c6e172e868a467d817c80d9c19260c24136614341d7a172e8d7b06cf1baf850f875e82d88b1782e5243d837742e5d0c585e0e19368e6e073d1b7a8a34a16f0922c47405d3416d8332c365c199c1926229c385e1a2c8d1b433c033ec1b2e06d223e30cbe065d92128241245b0123c8a5708b014bc84c3850583772377d0de08dae036d036dc0df20dfe072701bf8134e1b850b9905f50bbd0624493104d882a0238690db40df604c3899b82e6237d81c9c49c2097452e21a2c8d1b433c033ec1b2e06d20325247a0324c122110fe22be19be32da0ddc86f146d7036e80e42073a09740c9b847786ca036aa193104eb86d8d15f60482464da16001dec8b560c232239816f649fa36be89db0dae25fc0773461e932749a1934b7048144ed83b9936800488451d05eecbe4c120913b41b380d8da1b650db40ddf039c02479200c049a047306ce50b4a077c4bcb01891368417c81dcd0a57022912c6868b260990cf006c606cb818910cb8192a0b0445de08028482457d86a783554081f436b21b651b5c06da03908377c0e70091e4803060dc945412090912091f0d8a229f8200c8e6e439c236b80db40dd6036c86c6108028431042f081f8cdd2171813ae19bf30f504814d7f213a836141b02457d860dc193693de0a3919ba8200a6c0d15f61a9e0d550207d306e515a090289db077325fc0d5f41b183124100509049abd07732275830f484260d702169416ac077c477b25e580b001251431222a38183e0431042f016080b6a081f436b236b81c2e071502b9224b83582150208028c9b4d6922bec353c1aaa040fa1b6535529245436d033780e7012b5223f040142412326d0862085e040fa1b590db28dae036d0385c0e4207380d608150109300a46262d0481452385fbc2fce122235501ab502948670c11f486ec436d03868d56c14a408028431042f0207d0dac8dae070b863440a808a3f0ee9085f306d1aa5090504740d42223dcd4ec1b590db28dae036d0385c223e84980a810432306d040142188207d0dac8daf436ca36b80db006da070b81c840e040dfb039c014a409048c9b42a021260148c052134df0624432521925199c4762350289d70d0c99bf8d35012091936852902a02125409300a460290812011bac86ec46d701b681bf40701073703918134c0cb642e42336c130e139a1c2e8e1a46d701b680dac06ec33750c1f062b8665834e241703124120919368498052304bb82e44120934541a4a03ba2694011fe8dd646d701bb8123c849a2a0904824473024790ddc8dae06eb18d38200a1209347a84740473024790ddc8ddf46d701b681bac06d90813048082412326d11fe8dd64376236b80db406ee073703868123c849a052b815010a400cb6433305f282f8e18920904850a03ba2261c208c8529081281b681bbe0dfb070303868123c85404473046b5113e4a22090485a505ab01718170c05c40cee868110a14077444c3814a4341017a646d701bb82f64247a090484740473045f0954c30bc0a521a000cb2077482412326d33bc091e4377237791bbe86f04378a36b80db006da06db836e81c2e0702073d81bf80e7405404cf2028f80a40193944d3032d909cc8a0719bf040142a0228f8134c09cf421104e6852b97b28ce18674833a608fa437621b681c3418d103ba228fcc65411d0ce7c14280ee88a3f328304014cb201dd1147e052902a02385d21b6870c436c037980888126608c4046803ba21428c4d46689335818370c20064c4cdc41005330423fe0802914c436d01b640dd808ff4240211d0103e846a03ba21428c9a42ce83352193131ef0482424484f78332486ec436d016d488fc12091936993a424486635167413de0cc9237590dd88dae036d039b81c34111f480319738200a23fd090088cf0c6c881f8200a65d9200c8e6e439c236b80db40dd6036c865f533000480446798c282d282d580b5065e211f488ff42348169416ac077c4c5d8ef68caf81dd10a146592093005b6227b0401464da169428d2081f44678120128e88dd64843a16d81b5c0b7726130c5f032521b310cf406a4247f0468051f865040a520540470ba1c311c348dae036c01b680dac0dfa0380837981bfe0e1f038b01bb0090085a505ab016a00ef897960312230bc183e05b5312b0451084b052902a0238690db406ec081622d58c3fc64c4c92c10050db206ec040fa11a847d445310db406ec31a704824803239b90e748dae06dd037580de2091e424d05f6916745f7e31ce18f70c8825411323a114c436d01bb081e4169416ac190a436d01bb01bec070a0262014a408e8050444cda27bc47d463fd0b4a0b560a82264290db44aa609048c9b46ef838680e70091e452b85ec90b7c054042900cb68200a45310db406d903760207d0900846a2a09040142e622ce8229886da036c81bb01c4c0e4e047fa120131b2081f420d0168028d83bda0904849a048f21bb91bbe8dae036d037580df20e17036c86359167418d811ff04752fbb059e023b077c8c6401dd10a1463460900846231350c5f032521b310cf406a404f3a14680a5215020cf41b320802898704cda14a412ee17a6423a081f82a882af91ab4867806cf030d8328c12090a720a770803217141cdc8e6f439c21ce50e748dae036c01b681b6e0dba06eb01bc81bfc0e1e038a81c080db206fe037881600313e091e424d17d18c3f85e580c488c2f060f9895862f8192909ea86cc433d06a48200a622c093288fa422201118103e89a6042301084272c1005090485cc424a0233c0ae4881f454fa17b808a204de04d309cf828501dd108d012a9423a08fa87732600915f6184c4803239b90e748dae06dd037580de21837047fa120108c4185e468b2609930a0867802340351c30761dd2080288b7422e21084105c207e09029850448f811a0091087744527022580a140c5f0272213d51a7c86781a8f0482448f212682fbc5f6a09048c9b4c1c21268306e1840048f21bb90de28dae06dd12ea862f84f582da851d1223e88cf036d104082850316c0a38279e306a8b5602c00ef68240a608c304c0488448f845310db406ec02402118821fc8d9e433c0351c20585fde1a368cfb036910fe83270606c0ee8981d4234016d4a3a445310db440b20902850a062d8147013ce8d474352219e00cf40d16035281b280d980488432523239123e114c436d01bb011fe88da0c01a149027f4167863bc12052fe017c94363219e01a2c0d9e0244230dc0ca2851e2f7707744285028dc4f3428f8097440661b9e926d172d0a4e044b013911a7c8d3f433c019e80d8c0d9f2fc30d16468da19e019f606c6036901891186e47ea11fe88e702cf077c82d00ef6844784598803239b90e708dae036d037580db217d10be7150482d282d580b8c5c1a080288ff4240211c881341468bddc1891186e04814613819451b3c86d2433c033ec1a6e0d1b0244221fc147426be090286c646c7219e00cf40d16034e0122110fe401e0b988c9b4bcc2261c11cc17a646d701c200e600a0f466b82fbc643437580df20e17047d2266d09f01502172e858c4323215248c4c2e5d0c72061808f5064684c39792851b04f486c7a5cc519ee063925a7172a0954a1b681bf60e06070d013992e561502172e96010b918194518b410650323217c85d342e5d0c92864a4667017c818b40bc62e6b040046cba36691b368678067b819f0abb410010d8c8d8f4364a19e019ee0cfb0677834580d5c06842ae50b9747ff818912e7c864e030c019a4199c064946cba1b311b348d9b433c019e819ee067c034a01a840d4a0d7b034301a901ade0d7706830357809840ba6422ca1524178c05e40308814c0157c85b1058da1629119c8b2704f3a27fc27842e5d24c6867806cb819250c94863a062d018b80ca290fc174d0cfb053316f583632363d0cf00cf706cf0366892ac28f84d3411c80988089f0252213a11bdc8db71c0f0d9e4368219e019ee0d5a067b15fb83632363d0cf00cf7067781ab8afdc4a5422d42e5d19de8cfa433c033ec1ab406c6036002af90c488bc7174d0c9b470d039180a8086640b930401464da19c00cec0539053d829f80ce805c505c3857e813b416f407bb03d580f780ef72ccd068408b304004200a2e5d193685800b6da15040a840a86054381d880ef407b007b3810140f6c8f57465b218001cde87384a4c01b600db4160d1e2d040145cba326d2d688bf7030002fe817fc0f6e03ac01f381e1c0f0f03b881ea01f340f9b07cf02e99196c8d7b46bf21b011cdc8738433c033dc19f60dae036d01a040d180cfa037c81b64218204d0440fa13103c941005193696a907b703c3c1f360f9e08d4a32d91cde960f0e710401464da5a8912b6077903c081e10b33410011936968342010201810ae16330b4ba1e140f6807cc2ca7168d4737a1b600dea169043c101ec4b12c5a25111e08e609490c9b465b218282c92595a2c3696084533011691a0c915627050401464da16002cf6874103a503a980eac599a0800840145cba326d2cd81665431281898189c078503da01f300c8c8cb64b320d978200a326d1d6c0ec603b603b782c4832da24f859760e708678036d033bc0db2040a420e081f8b19859402ca416560b2a23bbc28ae3b9e1e8c14571e3f0c9b4b128cb6879b0515c78bc326d2c920cb64737236b80df213232c7f05cc464da30fc18360c1e02ea02ebc130e04e64b13070182e62326d187e0cb64737258951b5c05d602ec81be41cac098725e705cc464da30fc0c520c5602ea8176021a408e603c8a1419130e070846d712f58200a39bd0e7086d8036d01bd40db2081f42390114025241005193687c107bf81eb00f3c0efa065b2515c1cde8738478d21b600db406f5036c8207d08e4089f09490b974a65819250c94863a031702e991af686c0433c033ec1ab40cfa087213828200a2058102e04100aefa18281d4c076c03c083d180f6007cc07cda3dd90c00058004ed0515c1e3e88e60ac183cbd08d408fa46eb236b80de856261936955a4ae322fdc2ba6860003de032d91cdc8dae037c8261c2684173119368f9e065b239b90e708dae036d01be41c9c04d048d0013142ef4326d2b8215c207cf15968ada15ac820022e5d19368542054303d9c0f548cb642c0039b929100dae0ad68794864da1d000f081504465b239b91b5c0dd629c5040045cba56610c4c0c4e03aa81db81eee87c04323216001b2e8d9b433c019f019de0d5e0205243900aa815821936956d065b239b91cde873846d701b600db40dd6038481cc40e0814e202789588822904a482e6223980a0c850442fc8c86828515818872139c82002317c0c948d9746cd2366d29960678067b819f00f3c0cef068b034181abc040a487204a540ac0842008b505cc464da18a418ac0756076f03e5c0f8287bc42c00532c11cc05064384236b81bac08fa42350533c3cc427682a9c862503ab03b780f0807a607b383e5c1f3c87bc48d507918200a326d187e0cb64737236b81bac06f9038a81cb029c4153b45fb81345105e083604bb025e8185c15ca08008b9748e1254c90a840a8603d521e510b00522209029520448781d151d0e874c42850317c0b00064a46cba36690cf00cf706bd836781b1e0c3721c315040a8da3b5c0edc14f11d7515160a82a19401e5c94e31e3d0b974313031381736079047bba19190b000d9746cd219e019ee0cef068b035ec1a0c0d8f20f714e629b304004240a2e5d095c04b003ad01dd80ee8850a062f819291b2e86cc433c019e81a2c06a402442119827ac120529cc890e03af21d950a140c5f02c0019291b2e91ce1b3514e0079d01e550a1452d208d408e611f5119b479321e790a140c5f02c00532c32543b981d74078c478d21600299608e6047d211a80f10850a062f864a8284831d8324c365d1b368678033e033bc1af60d5e0872133d8241245310db406ec047fa1288094205ca42a021c911b741c3a233c04d14a4f89ba825085408240a317c0c948d974366236690cf0067a067b834580d4206a4035401221252a0a370233047b429b41731159e948b05e785de8241237580e4208fb425105ca889d099687ff82af91ab48678068701ae40d78061c061b816e80b2c8595463b047182e6215910bec2b3e16740b57055f21ed91abc850a062f819f01b36192a0b3c3dbe090486d6436ca36b80db40dd603908377c090093d5172d048048bc111f86eb21bb1210e8dae036d039b89f042b3d0ac885f624dd0482464da1b65248a86da05bb8377c0e70111f495a891e8673031d80c928d97433c01a840d4a09df13fd060023310482436ca1b681bbe073809f1091e82002213c10ac102a274c4eaa1bac86ec46eda36b80db40dba0392839b81c8c0736278f04004240a33bc1a2c132a081513382331132e08010b9749d502659265284ca42f202f9c5d341c451c4c8e2746d701b681b6e07250737039180e6a4f1e0b001eaa1a2c868c433c033dc0d2c0d7e09d5099682002102921cc93ca19df08b6443f934a836812fc877ba1820a0bc36e81c9e41fa080285cc4258812c81dee899f42d501be51bec8df746d701b681b6e0e6e07230447d0e6a4f52112c22be172e85f1098506814683a19e00cf80d9e035484bf029b418488cd433bd19ec8cfa433c033dc19f606c6036801b0025f84552172e86814994a19e00c22466a0b9886dc49e9a36e80c0c0c07072785de890006518677a19e033f4326d248a92fd223f047009110482436b21b651b5c06da06eb0377c223e8480424b091e896f85ca836b21b65248a8dae036d039980e7012df223f0dae0e230678043f9313843f848882e6216a8172c85ca496fa301c0c0c177a16ae046a09010d164346219e019ee0696067b0132908008b9744bf04378174c927a08150b1642c6232e82d8c11e508f4846e25f10612174d0b9745fd930c83600ba6882c1338867d86c086bda35f90cf00cf7036301b40186e11fa220104b508150b97499c04bf00ac28560431222f1c99cc1779131c267e13b61e3208008fff043f01058082805b116370752074da44110d028d06433c033dc1af606ae099c133d8200215850ac0933d42a50155082cc1001172e84a809b3219e00d020d5a08c3222d90ac28560421001058081490e6467d2225c19f606c0099e8152417cc43aa09028b974677834581af6048849aba341926528cf70357015850ac08bc705f30ba6820021205230c88b642240127008148416020a01585238811e22330931f2671045a445b2422c0892043e21cd0481487801221211686814994a19e0184e4ab6172e856142b021524154e2e9a172e8bfe05fd0ba68200235ed0d808678067d81a0419f4045a445b211248d0c4c543414112024441a050d088678067d836780d924c2e080285cc4258812c84cdc35ed1afc86c0433c033dc19f606810346033e8860c45342e4419e834e419e00d0222da08b286780d0306da1c9d0b0f0b330b760b9112640e230bff174d12fc0c4906da0e710e6e196d0468024024c0521b8375e0e700cb6472312658200a17310962096709f505b6229b067121ab04d046d706f984c384e5846f0119087342a9820541be41cac060909a1065146138316892fc1b6871342ddc65b4120111fe846825630721039d045e82e541b191b1c8678033d036781b4e0651461392bd864da32690c988cc603360cb684938488833c033dc1b3c0d8f0328a309c31243668324c36e8727c207d0884247a0e120731028221419131c321a0990055c084b0635030a866582412377c0dec1155123d0a56196d0c9b424ca1725148c453619368cb7062d028ec196c8cbf45bd02d782e4c16d865b411a8147e08fa4473091e85e721b050cf00d9e21fd0d8644db233dc69d410050b988c3f036c81bb01bec0e0e072b8207d12ee046a0268a4678133688fa4304a14040bd013f21b5c38be0c2818920902894f025304888241240b10db40ddf072301ce0123c900605bd85ca828891168200a409411fe899b46eb225dc86dc421c23f4169416ec0476084388ff86bd90d483060b978317058c84b7099684cb233dc697418911b1e8cf706cd11af85830f3a872705de88ac06248268a4678181e177a1b6e391e098c04bc133705b224af0b96487b8cb6830285de82de091e85bd05ca86d70e6e86cf11fa882e069c841f840a8527122383252365d0d988678033d036781b4e0cbf0ca30b4f054d123788ee064a8200243c820542c183d542e5d0ac2922146ad23579182e0678033e036781b360c3708ec064a836b21b651b5c06da039081ce0840c28d84f3c47e0328c194518ee8d9f433d0d9686b3a19e8341448c4212a111f436d038d81c7648ae0ddc8ddf46d701b680e380e3602c40590832522f390d98867a0d850fff02c202c1c3dcc120523ce12220ac291570c490c37086a243f0328c365d0d9c8678067d834580d1411db08f50b9742f282f1c0c94918a0c490977106f09ef141d054a0815062e179d0d97235f0a3a091105b40ccb065c032f058a82780194518b613d2123c881f46efa1b6836cc28ec29b41205149c0a5a02442124465fc309c328c24e829b419e06cf433bd19ec8678067b8365c0da00649466706518328a33ec3694149009e013d20c948bc6174d057815bf063923b90b97468b21a311a368678067b833ec1b2e0d7e036911d383170ba6862d06518240a2538094a12220cb81946118e11ea080084290216040a832522e990c5843fa0c58194619ee35fa0cf00cf706bd836781b1e43ae0b988bd7235d04004427010a820541a250cf8357a0f6c075803e703c380f500f9a03b883de923361e4a172e85a002b0a35691abc8678033e035ec1b360ba64317064a85ed066584cda1395136e269a0c00466e0f6c075803e703c380f500f9a03b8846603c9410f820542fdc12f413460b9884d145f7099b82c0119886bd8ba684d304e68855042e0218286814342219e019f60d7b06cf01b24875c2e990cf035ee0a6c8a4f0ca3114f1b35063a174d0c5a0c950549174d04a8042d0160022d44604366419e06cbc19e86b7c17310bf00bef0af505f5141f06da06ef891e85cb216d08a6c1b683764326d0dac86d946d701b680e4207380891111f82e6217d40be8337e193686ee4378a36b81b740e17039081ce80a808b9642e5216d0896c1209128e112c42a0216d00e1c8b9646dd072482b02363d19ee1aba16f61292174c86110c4909964312234b919ee363e20b6247a16f432da09048c9b46ef838681c8c0738088fa24790b94894702df015010cc832da0db40e1a0a8111380a81056042652357d19f634be0a5832da223886da223f040142e6215100a8c05b505cb243f456fc1b6038b4337865b41209193685be04a3832d90a808e6e46d70e17836d0e1a836d0e4682e5216d00b7c32da1c8c073808030b9682e6239380e6805de464ba17d464d410050b9884b1074301d700ef0077e04ef0219c2090899b436d0df68200212050814848842100129822d410010902886f021c0458861b84354312430dc328c437438b435f919ee1b4214fe100645c7a39b91b5c1c860ca28b7a065b8cb685cba183085c42e5d0c1842aa0b988bcf05eb0c9a861b90d985cba2e99155c90630d7d0400480284818200210a082ec41f832641001101c075521b304be099506d80e4506d80e0d0dae036b081f85cba183021a890650ca306720ca30b974306106885cba18940eac0ede03c201e981f2e10aa085c043050d028684433c033ec1af60d9e036490a0820021205215c040a4224810a008b4908b04a7848885cba33bd19ec8cfa433c033dc19f606c6036801b008504120510ae10890845848885cba34590d188d1b433c033dc19f606c606bf01b48186e0651483290688240a3ffc0f40122216f6247a0b948b9645bd816d448f4120909540957123d06ee46efa36b80db40e660727041f864d41298112c116a129e087b116d0dd64376236b80db40e6e0723040182e5411690a5c40720b988c0e030205de820021205172e906b0205211240850045a42530253c0a6a0624460b01868174c8c9f09110b9743a901d540c342e9a0902890e0ca3067203080624833d06ac846b081f82d9016085cb4215c152c158610ae102a0cf4363a1b5c1bba174c840a4360233ec67d410050b98898f05f70207d08321346092c2e5a0c0a13421b5c06da036b01bb0103e847511ff07380803103b8200a1bb01bec10404240210644cdc10050db206ec040fa11d047fc37381bbe0e46022e222dd090485ca45cb22518125e247a0a54247a103e8dd646d706d682f5099b8200a1b640dd808ff4240211d008d4207e090486f946fba36b81b6e06ee06ed0247911cc23fe13ac1392184e0a3b136d040142e621b641bec0e0e07270266d09a28bee02ef217a013f4846a0263081f85cba1868174c8612136d09d7135f10041937100208150674033b0cb6867b233dc0d181222

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18000 22095 == neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18000 22095 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.scInitC)⟩, ⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scIncC 2 2 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scIncC 3 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 3 2 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 6 3 (by decide))⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩, ⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 9 3 (by decide))⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩, ⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scCapC 12 (by decide)), (sz.scPropC 13 3 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 111, 113, 123, 153, 169, 183, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b55 b56 b61 b76 b84 b91 b96 b102 b103
