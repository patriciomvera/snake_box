import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 21442020302851) (leaf 39034206347267)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 22541666164741))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 87420906365063) (leaf 96217938927759)) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846101)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 105014032031887)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 29140078338053) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127550160255335989672951942) (leaf 1384489))) (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 130304812884133))) (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))) (.fork (.fork (leaf 64324987412517) (leaf 64325524299813)) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 65424767508519) (leaf 34638307680279))) (.fork (.fork (leaf 65424633258023) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (leaf 93696104703966975552176150)))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 35737953558569) (leaf 35737953558553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 192)) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575585) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 17248559281))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 124807791796355) (leaf 124808194449539)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 100344827939109294114947084))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 61029271330831))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 1712209)) (.fork (leaf 53331750412365) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 65426915254295)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 122609976631447) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026649) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 68725987057741))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (.fork (leaf 6913040483) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 16309313699))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 64328208785445)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66527500754985)) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136905372803241) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775))) (.fork (.fork (leaf 69826438094895) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107217) (leaf 141303419363561))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 69826975162423))) (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775308983))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 66528440393817) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (.fork (leaf 8523849851) (leaf 8255332443)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846119099))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4292893))) (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4227365))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (.fork (leaf 4260143) (leaf 4309295)) (.fork (leaf 4210995) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4227385) (leaf 4211007))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227417) (leaf 4260185)))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4342113) (leaf 4211043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4260201) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))) (.fork (.fork (leaf 4358525) (leaf 4211071)) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4473223) (leaf 4440461))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4489629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (leaf 4440491))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4407743)) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517))) (.fork (.fork (leaf 4407755) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4440549))) (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4555249) (leaf 4473333)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4555261) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (.fork (leaf 11677319179) (leaf 12080734260)) (.fork (leaf 1138755) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 1925259))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (leaf 876563))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990803))) (.fork (.fork (leaf 16643981331) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 10201030680) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (.fork (leaf 112160387203096) (leaf 10201292824)) (.fork (leaf 10201423896) (leaf 131951596797976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11275624488))) (.fork (.fork (leaf 1532067) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967321215016))) (.fork (.fork (leaf 12550733864) (leaf 109962437656616)) (.fork (leaf 131952670539816) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 109962706092076) (.fork (leaf 16308863020) (leaf 109962840309806))) (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 14698315828) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 16308944950) (leaf 1597627)) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (.fork (leaf 13691740236) (leaf 1925307)) (.fork (leaf 16107659376) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 1794243))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 136353133035596))) (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 16643981403) (leaf 16107044971)))) (.fork (.fork (.fork (leaf 16108052592) (leaf 16107069552)) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (leaf 96)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d48d6ac3acc1f6604c30d724535616ba0fff0caa842141cba0efb0765825ec1ff614548caac2d74128e0d4706e583f2c1af60a070a2ac70941399185586da83acc1ffe0b9d07d983b541b3a0d0d04d6823c413691e9586e58251a2d2b14c9053146a56222a0d28894ac3fcc12e51c9586b3852561c4e0be68c4ac2804091e0d8f02138129c1f8e0ce70473876242449111587f58286c1b960a2b05cd8336c282b0bb90582460561c1e0d0f02138349c37cb0b8f074786f223bcb0ce704f38109c094e048f0727853a235cb04a305d144b9615da0e5c8e72c339c2b7218e58213825c427111f658236827ba2ecb0b2704c746d961a060cdc89b2c2a2415660e5504aa84ce222cb0d7106e983c2417160967021383d3a28cb049305f946196086a0a350c5c47e961caa09f48bd2c33a419b91ba58b9883f1a274b0d8f0994869a22b4b0a8907ff85094394a16a5854e82622354b0a1d05f944a961f96046a8e52c3d8416ba0ab307ff8395413da09f50764828d416a20bb307a1823cc15f20d3d02094489621b217488e12c388c19b9142585ae82acc1ffe0e5d077682ecc12460a350542870441a160cfd06a945b1624f217d90962c551414011cc5855983acc1ffe091d024e82ecc1ae609730ea2c134c171515458b1c85d22328b0f3b04fa445163b121e45886c875222c8b0e2704ab469162a32140506dc471161a860ee304794611613a60d2305c547e16131208eb024e824ac168e0bb28ac2c26c412011985873184cc414c51e85871382f9c17911a8586da829a413c20d908a42c27741a320f008842c2acc1ffe044b052582eca260b0e89054b8365c084e0b27067383d9c3b120949053883c22280b0a0107ae82864083217f984ee83f641e0113f986cf82e0c1f7d15f987f8838241fca0bb08f7cc357421f2095c8d7cc2a241c120a0907a4838a4131110f9854482acc1ffe0a9d024e875e613120ded05d9465e613060a8304ee479e6093a18b88b3cc3c9c3b42127987e38249c084e0d2702478113c379117b9847b84d641a4e0ee70ec4456e614020ce707738109c1a4e0967049385d2239730a310780452e6084e0ce68c5cc2a2415660fff04f683bb42673098905d9823ac12560b46889cc352412911e39877682eca2c7317d90784843641f620ce70e788109c091e1bc88becc259c11ce0427025382e3c1b1e1bc888ecc36c411c91ed986da83d741d8a151906dc8298c1a321098886cc3a241e12048907d884dc226b30a01074482ddc11ee0af702138349c094e0967077383c9c1e12048907e8828c412920fb107804766614020b77057b8109c094e0967054b83c9c09120db905a083c022133040304ee47c6614020967054b83c241642151986da83b141371111987078343c084e0d2705bb82e3c1d1e16888c0cc26241d3a0bb28ff4c2a241ffe0ea904d4826223bd3049d05d9457a614e209488cf4c3b2c1c8d11e986e582cea3dd309c506da45ba614020e89021882f44249114e987ae870a41d6510e9850083a24171e044f07278109c1a4e04a704b38249c13ce18a88d34c28041d12048f06c78109c094e0fc706738239c315113a9850083a2416ee08f7057b8109c1a4e04a704b383b9c1e4e18a98784812241e020a710f4446ca6084e0b8e8994c129c12e212108a94c36d41d6a099d0254478a61eba04b3079982c4c35e11c29825983ccc09a60ad304b98384c13b91bc987ae83acc09660f33048982c4c356209728b64c3acc12260ef306964732635120eb28a64c3d7409660f33058986ec22e931d51078046d2613ea1349821a826223a930a01074483c2409120a7107e8828c424930949078083b9c1a4e09268824c2e3c39e20427053884e2612ce0f088ec4c3a241b6a0ba90234825223d130dd104a445a2624e20eb28d44c383c1a1e0427069382e3c1d1e1f09825983ccc12261ef08984c3acc16ee08f702138349c1c1e048f022782e8c09660f330489851c22013048f025947fc61d660e0f06878109c1a4e0b7705c783a3c27611ef18269825ca2de30ad3070146bc615a609dc8978c2b0c13b91cf1874482e3c1c9e042702538259c13ce12b089b8c3f4412911d7187448383c1a1e042706938339c16ce12b08938c3ccc30e214718245825ca30e30f5d025983ccc1c261bb187fe82772276304b30cd8856c619e609728cd8c3d7409660f3306de86ac61ea609dc8958c25241fa204888a58c3b2c1df518b185c7855442262173182138259a36630e1104c444cc61eba0eb305618270c2ac11131850083a24171e0e4f02138129c174e09e704c8836441c421e908de8c2804161e12910253838841cce09908f68c28041d120e0f068782c3c084e0d27025383f1c19ce0b67073385e423aa30a3102444554614020e8905c78113c1c9e042706938129c174e096704938279c2f23099106c883c041c8208e1048482ca412911e91848882424139209488948c3a241c1e0d0f05878109c1a4e04a7067382d9c1cce090904c883644139216118488825223423047104a44484611ce0f088e08c375417320a848c08c3d741d660b23079182774098609728ef0c3e541ed20af88cf0c33841e0111e18591827723dc30e89023383b9c13220d91068883b84129110e187ae83acc1cc60a6307618370c2ac309dd0691825ca22c30e8906da8119c1dce04b70687826441b220e630770827e412920f29068647686094e0af68ad0c28041eba0dd905ec864841b720d8304ee82ddc11ee0af702138349c094e0e57022b83c9c30411921850082a5c1d2e0427071383f1c172e09570c10c3c0414f20ce106fc45f061d120db5075982a5c1d2e099702138389c1a4e0ce7026b82e3c12ae0467025b8410424820d0d025a82ad41292097307708370c092209850202449061b6a0eb306a583d2c12e510418744836d41d6604d5056a837d412920973068883c8c1c891681850083d741db209d907808277419c204190761812441d0a0ff88e80c28041eba0db904dc8106414320ed904ec8277428030f01057b8129c1e4d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2704b383b9c22891bdb86da82a5c1b2e1305021382c9c08d20fc7067383d9c38351cdb84eb838dc1f8a0ae4886dc389c126d1f5b85ff826fa2eb717b904ee46d6e084e0a9689adc100413020e8105524656e3bd6125a88adc12841c8a0aa7069383b5a24b70b03066e4716e1ffe049f0236835ba20b70fff05bf811b41bdd1b9b87ff834fc08da0cee8acdc28041e8204c1023247a6e1d6604b307998344c3de11c9b821282e922937096b07b583b2c14560a5b022d857aa26371d890e0d4746e1f8e092702138349c12ce0ee70ec483c2224370f2304b94706e14020e8907848122414e2097104a4837441e011deb8cf582d722bd70fb906bc467ae15720f7d069c47bae1a8e10848b75c36e42d1212eb8bb28365a39d70dd304b9453ae084e0b768c75c2edc1c4e090e8fb5c6ca4091d176b871a82eca36d70f5d075982c4c122615608cb5c3acc09660f330a648244c091608f704b98349c089d106b850083d743856132b02478263c084e0b27073b8103c1b2e1519020183b6416420f21025183acc1d16048b04d644cae096614c9078982c4c16ee0427068b82a5c13320db88e15c4f2c2857048f04c78109c164e0fc705bb8412a27970f5d075983ccc2992048b07fe82ddc1eee0427071382a5c141e1d01025147d2e12d609888ba5c2a2415660bcb07e582dac1a8e098905d9811541faa118a8925c3a241d660f6d0476838b220970d970d2247e2e11b60a848bc5c2a2412d60beb0dda826222b170fc307de836e223170acb05e583b2c1f960d3b06a3876ca29170fbd04cc4622e17ee0e0f024782e8c09660b1307e14742e09360a9b07658372c15b60bdb0d05c2f140949120b8765834ea381704270247878a230170f230691828e23fe70f5d025983ccc37920b1305c782774084e0a03054b8546235e70bb30979c67a41df51cf387528376c17b60ecb06e58391c16761db289b9c3f0c1a460ba28ab9c2e641baa127288b9c3d741bf2040507de83a6224e70f9507b4834e430e7049b074d83b2c1f960e47079d876ce210a09f48ad9c28041b6a0eb305ff870cc15fe092f05ef823fc1cd21b1304a582d2c12e60b8f02278393c084e0d2702538259c124e09e70912470ce14020e8906da8132c31a618530230829841c5e0f2f07348271409220ba702338109c1a4e0b770df24634e1d120db5075982a541d2a0ddf07ef839a4138a0d0d079b812dc34a70427069382ddc28a70e8f0f144614e1b6a10230734836d41eba0eb30d898110c148609c505d18383c1a1e042706938339c16ce1e448849c2ddc3b3204270f8c46c4e26b216c48989c367c17fe0b8304df4644e1d120f090244839c408e20fd10adc8252228270a0107ae8259c1ece0427059383f1c1b2e151906dc8478e1bb20bd90a4245b8e08020b5d07ff839741a3a0a9d024e84d943cc60f43047982be4129a093d0220812323cc70401054482d7415660bb304a38351c168e0dcb07e5824ac165608db05e583b6c140e08eb04c483b2421860b43066e8388c3c4609f50542837c416b2045906ac8240409a204948f11c3ed41baa0bc50e114488e1a4e08f68e11c3f8c2b860d5105364408e1eba0eb305b18287c312a04b28ee1c3c4c096515c38200824041b1a0b590242825e4094a0ed10578827c4144110c3820082d7415f2094d022082cf409191543820082a2416ba0ab307ff82b2c1a5609ab04b582fac16360f5b04bd83fec120e0e8707238371c367a09fb05fd8372c12560aeb072d83eec090e04c7025d86ef431fa0989072a83b2423fa0bb3024e828d412460d0b04fa82734150a08fd02108299419ba0f59048082d0c3e3911fd85ae83d0c15f2094d047982c94167a04128c7ec100416ba0ab307ff82a74086a1bb5083e82ecc12aa0f43057c8253408820b3d048083f043ba9107d85ae8248c217a0d0a8ddec2a2416ba0ab307ff83bb413da1865087c82ecc13120923068586ed4217b09cd0542812b43ae91b3d854482acc1ffe17350bee834741cba0eed04f6861941766098904918342c1e5a1bb48beec100415120ab307ff84874284a0a9d024e843e413120bb309b283d0c3e3a090107cc84d722ebb0be50daec375413e9135d88a6866d4273a0fbb023d829ec1cf60dcb07e5828ac12560b3b0543827ac1d8e0b5b0b3a44e7616ba094d072687ab4099a08f30510824f415e2048d0764826ec1f960eea8f8ec100411d20af906ad82d6c1456092b04f5839ec1d920f8104a64487608020a89055983ffc259a043505da83ed41baa0a350c328262412a60bb3072e83d0c345a094d072681334159a114d0d36838041aa20d8105d883b2417e20aeb06e583eaa34db040105ae82ffc1202172d0f56823cc127a0cdd024683bf41d76048306e582c1a3d5b0b5d056383b1c1f960a2b04dd8356c091a0b3d057c45cb616ba090505ac823e419ba0d5b049e828ac1d8e08f28d16c100416ba047b053d839ec1f960a2b04958346c13d60ec705ad83b2411e60af9069e82c94349912cd854482acc1ffe1ef504c4827b41caa0e5d024e82ecc1e86198d08a6c49341b960f7b05364693617020de88926c3aac15d60e5b07dd8131c1d920af904a6823cc14820b25076846636241a0ec9057583bac13d60deb06e583f2c1456092b059d82a1c1ab60a7b04e3827d415f2094d0479838541e7a04128906c2d741be20d5105a8827d416760dcb048d8396c098e0af90479834f41bd11ef585ae82acc1ffe0a9d0dda839741dda0bb304918342c150a09cd0ebac359415fa0d528cbac3ffc153a04350d4a459d61ffe09ed0e52839541be20ec88c3ac2a24086a0fb50e5282622376b0fff054e834a23b6b0d9b07ad85052336b0401055083a84120116b586da82434209212408e5ac42d41b6914b585cc8375416c910b586e182b540809173587ff82574153a17d48e9ac3acc16ee08f709848109c1a4e048f022783ccc096604d30ad8440d616061b648feac389c1acd17d587ff835743cf2095c8eeac2acc3daa0ffe8ceac3d7415ba1ad48f6ac65543c72) (ReplayFast.packedGroup 6 0x25218b4b8297272430acb0a588397262430a8904b584d245c430ab307238371c1a160bb29510c28d41765322185ff8549a44430f3504b94f08612a20e089610c2eac14d60ecb051583fec13361e869010c12641e013fc18226835325f830a010744836d4688229c11660811841cc20a2f06e782f0c1aaa3ac094e0c3a241d660a9506ca8277c17860de11d60c3f34080a10ef073148b061ff617af05034b3064a82378106d782cfc1d120eb306f083f341cc60e0f04878109c1c4e0ce705db86abc1eda0ced05a649506167e0bc306f083f341cc63e4185878129c1cce0d909320c2cd412913a4185878129c1ccd324188b08615c1a4e08f708704d1061b6a0ff50506824341e960d4b0f6f89e046f030bc3059f49e061d120eb317008c2041c92099506ca8247c19be095f04ef8980417f20e5706ab83d5c084e0d270253826dc146e0fb704d283694145a042d06f084bea61030b3f050083d741d660fcd06f08e40412d22601071f824fc520209730d94836da720320010ed74a40614020f5d058683c341a992e018744811243abd260187448f00417120f89073784ffa78030e89075987ffc1b2a0fcd06f081014400319df04ab47ffe177e1b7f05af84ffe24821f2f05c78293c084e0b27072b8383c14ae0fcd06f083a441f46040505c2829e236ff0a0107ae82c641e321c3f02138379c1cae0db70c9f849041f1e044f05278393c1c4e0d2705938129c15ae0927047b8295c13ce0f0104ee837841d120405053c82c8c08720e4505888252412621bba8c9fc3a241d660f6d0676868fe1f9a0de105a6470fe1d120eb305c7849041eda0ced07e683784169a0bb70cefc389c1f4e0d908f6fc3d741d66044305218390c14fe0fcd07d18243c1c4e095706f0810123abf0a010744811841cc20a4907978101424821b29072b4517e283e0b8e8c2fc11c413c9105f880f8507c2f3f0e8906da83acc19ce09d705c786abc12e60db904cb8349c096e0d0d079a83ad4084a0949049882692263f0fed0a324747e37b60db88a8fc2a5c1d2e0427071382e5c12ae0a7905fc4707e16ee141f821382a5c1b71101f821b8389c1d2e0db88df7c2a241ffe0d1d054e842bc2bf111ef869982df41c6516ef8736874d235df0a890704828241aa2042904c4443be2c8a090e8fb7c2d741566096306b1838ca3adf0b77047b8109c1a4e0e0f02278490408c5126f886d83e3a38df0e3706f2451be084e0fd70232441be15960bcb0bd7c3b2c1f960b6b0cd7476be1bc20bc30502466be1ffe0bab077d85abe22ae0d5c8d57c3a241b6a0fa9053482522315f0a790202442be1aa209888f97c36d4174e0a67021382c9c171e0ab70827444be1a8a0b4507cf458be1eba0f8304ee853ac1bed142f86a8860be1d6209008817c2d141ed21dea8be7c3a241b6a0eb305bb83ddc11ee042707138349c1e6e0ad7022b83434208204790222829141a220f2304a483b5412e5194f87ff8115413da0d6107644693e129209730269826741715184f8b3b81002209f1241068647e3e1c4e0497049b8563a271f0f17071b8563e14720de48cc7c36d41e7204b905b482d1408be0bc306aa83784140a1f0f82328355c1a4e0a368987c109c174d1d0f85e283c922a1f0d87052383b2c12560acb04b5839ac381f0e090dc382822301f0d930807c278c17651ff7820082d741ffe0eef06cf836a41e2a0d5d0499827ec1bf60cfd06e583f2c1236046b074d879da2eef0db505aa824c408c91d77820082eac1c36049b0f3bc38242cef04b9079c82e04316d1c7782008391c1a8e0b47076583f2c12560bab070d8126c179608eb07048282409720f3905c086e1c316f0b4505f4442de16ba0ab307ff83bb42bae045d07778367c1e2a09330699833f41b260bb3072383b2c1756049b0783838241e720b2505094575e1f9e1ed7078a83bba3daf0ab307ff824cc1b260bb3072382d1c1d96092b05d583bec11d609af077787fa422af1af904ae4795e1ffe0d870dcb83e1a24af0a2306854715e212614130c894615e37a21ed0882bc25b437b609b88bcbc3bb43bd11b97876583f2c1bf60d5d04ae827b41dda1697854482acc1ffe096b072386062312f0db505bb823dc084e0d27079b83b9c3b120d0c8c8bc2e3c1c9e042702538259c13ce1d8906844505e15120ab307ff83fec140e0ecb07e583bec16d60d4708f3c357412ba09ed07768606225cf0a5304994739e1ffe0fbf023683bba21cf19670e9a878a41f8a048f02138275a2acf0bcd07ff4659e1dca1d350f1485c9c1c6d1a6785ff8126c1a0e0d39025c83ba41e051fa7854483a241ffe0aed04f682f2413120fc904a447a9e16ee08f702138349c091e044f0f4d4629e1512096b08c385e2a2e4f0427024746c9e08220f310bc54749e14b209008a93c126c1a0e1deb078182ae22c4f099d079187512244f0cdd078183fec1d960d068813c115416a209f505f884f1e1e4a0e6505e24571e1f2a0b788ce3c38d413e911c786da83ffc173a0f13025982a3c1c4e0437023b825dc08ca16c909a3c34b416aa0e1c8aa3c267412911947877685dac13111e47854482d741ffe09d104f682d24129a048d049e810f41a651b87820082a241ea20b5104808461e1e6209888f43c2d7432b60ab88d43c3ffc3eca0e7e8e43c3ffc1d9e046d02574421e15120ab307ff843e413da0eed04c482ecc1c6a0f3106944581e1a6a04b50903c2524084a093105d24601e13c60a55047947fee17f6092b025d46fee1d120db50718834341a120b550af447bee12e609dd0d7dc488c089d12fb822683d3239f70e8906da83acc1daa0af304a4834b414e204770fea8342232f70db507598339c171e1d8908a2825cc16ce0ab50693812dc1a1917bb87c686aea3777041d05e444eee08f20a448eddc389c1a9d15bb85d982fcc093a12e48f5dc393c094e09e68d5dc10e41646115a8e5dc3b7c1eba042f06d7828fc163e0ebf05df8367c1d060d830bad444ee17461e3b86e1825ca2c770489078483f442bd11c3b87e38249c084e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfc707938109c094e0e0f024782bdc2d2932d985d38694c08cd3cd9960c882647b320db504e28eb446362239107318298c1286196b024783a3c084e0d27067382e3c08ce181108978b2644b621aaf06df83bbc1ffe0da9021f82cfc08be0e5f068f82b7c135e0f3f055f83f3c179a0d9104c8825841fc21de11dccc296c1d960e4708428550a7b330db504e28eb4447220e630531865ac151e098f071382c9c162e0d9706cf8ca661eba0db90f6c8522a59330a0107448118414c20a90944cc3bec52d20dfa904cc28041d120451148c4dc661cea0b7508428462c1c8e0b470765824ac175608eb0e074e4661ea20900948cc28041d120db5072883624138a3550930cc3a241d660f6d047682d7c1e262d70960cc36d4098a2a30920cc10041c12142f05044c066140e0f871bf44ffa63cae14171bf4ca2c41a6527e98500849241d112be984aa83d0c11e523e985ae82acc1ff60e471054497a615660fff056582f2c1d960fcb069d823ec1df60d8706a3834cc12660ee305d98e82414160a5c9c74c281c516227e09874c28041dca09e50590828e26ed335d116b48109c174e0e0f13e887aec33092d69867382e3c4fa23a410cc24a5a61d960fcb04b5811ac381d2e6984a28baa26cd30db505c78393c084e04a7079b8279c58d31aaf06864d1a61ffe0955072a82fb44a41306985ae823741b26261097d4c2d741566096b05b5823ac1d960fcb04958361c140e0b470499834cc635309e31854486a61b6a09c310a44baa61baa31289b54c36d41eaa0d1305d24aaa615660955072a82ecc17da31889a54c291c5152092b07354a2a660a233109854c378c41530bb306c9833725e530fff07c38cca41f9609a90ca24cca615120d8707c383b2c1f96096b079d87fa43691312984fa8462c1e7612a517a84d8a61eba0e8306c18277254530b77047b82bdc084e0d27025382e9c1dce0f2713e84c0a61b6a3bc9023183fd4141a090d18304ef261c1e0b0f02138129c1f8e0ce7073389f424b930ab3024d8266c1d960a2b07238111c1a66093307c98294c17660ee31bd04f32616ba0ab30699824cc1bc609e307c98294c51c13f49867e833725e930e0904a8811924e930e8906da8383c121e042707138339c172e095704a4829e409aa040490a4c3d54263d3e49878b828e448c1364987ca827d24c930bab024d812e44de20ab89124c36d41a1a0ba506728109248930db506f0835546f113049855982ecc1fc60fd50e854de261e320a0493c4cd02456213b8987ae83acc158609c30f7d4f6261d120ce704eb838dc12920fc50c2f4c62615120fff07fd8281c1d960fcb077d82dac50e20a5c9144c3fec140e0e07076583f2c12560bab05b5838ac381d3f09854482acc4fc22c9107e582ecc16d60f3b051a8ed825a130f5d07e383c9c084e04a7070782bdc13ba098305618398a4c13042710304e82615120ab305d982fb41c160ac904fa4d02615120ab307ff8126c15360e9b04cd83b2c1b960fcb05158391c19f60f3b06fd8111c1a660933077182ecc14160e0b052e827d415920bec9378cb2c408013af185b683c4c1c6204b302478363c084e04a706738239c3b120d7106844fdc61c8e0dfb06ae8257415120ab307ff82c741e3a1d7896b8c12cc125a0a8f0713811da52e30bc30731863ac347d3e7185448132415920af89338c3da42b8d3a7186b6853a254e30dd519c84c9c615120ab307ff8421423cd347185038505c1f961eea9438c3a741311307187ff842143df13fb1854483ffc15960bcb076583f2c1df60b6b06ae8257413da16a492d8c33c4616139b187e6839b4636323911d688298c586219849b58c3ffc1c9628b104fa8482c1ff522b18793876846ba12cb185048382417820b8104804a2c6206a0b5c9858c2db42b6520b187ff827d43ff60d5c9b98c3a241b6a0ed306b8835b41e66048f07478363c084e0d2702538339c096e08e70ec4834241a1a0bd113204a8c675a2239105318438458631f6b0cb54d0c64fa20ba707338109c094e0b7705c782c3c330937d187cc824024fa30a01074486abc350a0d9104c88f184129135d187e38249c084e0d2707078113c33093ed18a8c8be441b7136d185008478c1eb93ad1875982ddc11ee042706938383c091e044f05318398c09660f330679851c25ea304010704828241ea2182e95a8c100409720ab9052c82ba412013551875983ffc173a239105318398c32d6048f05478109c1c4e0b7705c7811dc12ee19850db5824b41de60e1c9428c3ef41531305185588282240a30e0f0d298343a5f230a0107ae83864123217f895c8c3f841321339185cc83c1247231ff10c0a844643add359185be833724b230917024b824dc2a520de50488828e25d230f5d05c78113c084e0d270707823dc25e20e629648c2d741c8e0d47076583f2c09360a0713f0812e4157209cf022c85e9256230ce9055c4cc4608020a8906c38291c1d96092b0565825ac1cd609890704828246c230d510ac24984615660bb3072383b2c1e0e0d870509834ca68230ab906748100416ba0ab9025c823a408b20f991e7049f8617960e9b050382ae419d234e09ef0c100414020b69047483e9412020d3110f0c2b041e013ee1820082d74157204b90474833a41cb20a591e70c8a8419b92ce187918291269c30b5d1ad08337271c3049d06854a38619ba0bb3050383f2c1a8d2f6185ae83bec61420dfa9db0c7e9413112b61854482acc1ffe0929071a86bcc14b92561855982ecc126a095504fa485861566049b04cd83b2c14560e47022382ecc1b2609329e30c2b8412220f009a30c393c3309246187448339c34221c6e9830c7cbc1b21206185cb8135c27752fa1868e829726f430b5d024d8266c1d960a2b07fd8111c3ede0cdc9ad0cd284080125a1820082d741756049b0ebb8ac8414120e09055c8337417820b811150c381c1202092b07154d286157204b9047482564120130a1876583f2c1ff60e9b07c3833747a4204b89590c2d741b0e1d771e90c33f412652d2185ae82ffc244d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb3059f8aeb415ba0b2305d1827cc1f852bad87ae827746b9a0ddd19108b4841d961deb06cd8391c15360fb906e58396c090e267107a18c122655b0a8907448397c629a0dd5021a825f415a60f5f0873827941b320f710d33825241d960d490fa548cb612060b83098982a0c431a0d1505bb83ddc11ee0cf702138389c1a4e0b27079b8123c092e0937026783b9c089e0bd713868357c6b9a3bcd17e6c3514168a318d072f4ef36621a1873072f82ae459ea0f69022f4d73608ea0e75054482acc1abe0fc518a68381459ea045f07b489f8415720fcb024d82a6c13360b6b07cd8256c1e760d4707658372c14560fb9056d82f6c14d6267108138262417aa0e350e8582dcc1765314d872f8dc345c993e4d86788f2325c9b0dd507af4d93612ce08e702138129c16ee0b8f06c7853a2589b13a50784825c4275210e90a744c1361cae095702138389c171e0a8f0a744ee36431a2b8d85bb823dc15ee042706938129c12ce0ee7079384c6a631b2cf5022f4863632f20f5c9f46c3acc091e0a8f02138389c171e09570e5a825ca791b0f5d18588260c1506175a9c46c36d41d660f350769825cc12260b329b86c3b4c61d1270d86da83acc1e260b330269825cc1eaa2c689a86c38ac1cb2092b070383372621b040108c5861cc157204b905748df42741b224905994a83659c209729906c3e5430e63ee09e06c3a241b6a0eb5079a8481a701b0a010744836d41d660df516fa825cc1d6a09490770845cc1a020f1102484b7d61b8619d50e5a8e7d617f20ce1074c4c7d61d120db507598b3d41bea0ab5025a825cc1292091306e186a9259eb0e8906da83acc1a1a04d5056a825242c4e097297bac36d41d660f131eba8343452ea0f55090d4f5d61d120db506fa8581a4aeb159b0698834b252eb0e8906da83acc1a1a0b5507aa8693a4ceb0a0107b8826b4271e0d210a944f1d61b6a0f130dfd838c475e20df50e4d4c1d6170620758b3c8ced27f6b0a0107ae826e41b7209d9076c85212676b2ab511dac3f345452376896dac38941b8935b587e689f424b6b0ab307ff835742f2e095c90dac3f3c7d6b0fcd076f859e44c4a3735155ac9e94140213090c0a87fcc1746048f11128109c171e16eb068c841ac1e013735856f8ae5408460aa30cb584c24091e0a8f07478109c1c4e0d27067383c5c13ae0e3705c78353c096e1aaf0db5836fc1b3e043f068f82cfc7faa0eee941ac36d41566325507ff4ff5615660eb3068a866d4157e0f3f05658272c17960ecb06e583f2c19d60a5b069d83bec1e0e0f47046d82dac1f360d4708428c55408be0b451baa825cc1fe60f2305d98397c12aa187504fa4dd5615120ab307ff835cc1766049d072e82bb413da0bf304c482e54338d315586da82acc1d660fff073c82ee478aa0973192ac35cc15aa15ba9e2ac36d41d6604d306918262c1e460d0d072f835541a8a2a7107e28c3a41ebd2b958777836fc15120e8906da82acc1d660fff06cf810fc1a3e0b3f0cda82afc1e7e0acb05e583b2c1f960efb05b58351c210a20510e9a878a43bca0ba302478109c7c2a0b8f07a78370c12e60ff305d983bb41cba0a9d0e62826241d6a11389f0ace854084e0b770bec8c852742b048f17128622a642b0ce705c783d3c355e1bc9096282a3c1d1e0e27069382f9c162e0437023b812dc15be0dbf055f8367c087e0d1f059f83cfc1dde0ab3075983ffc1a2a19b5022f82b2c17960b45076583f2c1df60b6b06a38421466ca097307f982ecc1dda0955072e8462c13aa1cc499b2c280415120e8906da82acc1d660fff06b98244c13e60ef3026182ecc1a1a049d04ea83974231609ed07ca826241abe0fc904a4824c42eee0bc9069683504153127a5850083d741d6638a510928109c16ee1ff305478263c1c4e0b27058b811dc1fee0d9706dc8fb441f7a0fc304cc8244c1de60b410260834b2714b0db50759850ac1b860f330ff982ddc11ee0427069382a5c1e6e0ee70227836e412e60ef905458b1a2624b1e95021d48496091e3a251712c244c0965362590ec8c0924c4b0cf10ad94e8961eba0a9705fb8562a444b0f5d0a6482774131e040305938365c137130259de28bf141dbe2c1897e2c3acc1ce63a39185c4ef16770a04bf07ae83acc7e8a0a7304cf89314144a323905bb83ddc6fb20427071382a5c1c1e0a0f04dc8298c080604a29662c3b6c1fb61a0a9262c921412be0f131f6884bac09653f459d1c8eb446362239107318298c32d6048f054783a3c131e042707138349c164e0ce705c783a9c162e043702338365c355e1b6b06c8891147da232989222c28041d3e2f8506a0825041a6211c697c2c3d7417c228510bbb4ee16097e0dbf07e78b614168a045e96c2c2b7c157e0d1f04d78fa14144a0edf1e6c4fa16490a0fff1ddc8398c14c609430211810fc4b623f0506d483bba490b0b771d688109c12be048f0ee14fc161ffe14c9024783a3c084e0d2704d38339c1a6e0e7706bb8103c171e0467025b83b7c1e7e045f12d88c6c4355e1811077782cfc1b220991072f83454179a096107f08d5e4336a3b990744836d41d6637790aa183b2c15560ceb06ed828ec1a760abb05dd82dec1df60f0707a385cd42dc6186504fa82e541a1a098b0794826d412e604a304a483c441da60f8d0c2a4dde61cea0b75084282be4128e2c9106e5824e43f15357985658272c17960ecb06e583f2c15560ceb052d8376c14760d3b055d82eec16f60efb078383d1c1fd608db06bd8261c178e0b6b06a38421457713bb9876f88e4257730fff07318298c2992048f07478109c1a4e0ce705c78119c1dbe045f18d886abc30220b3f06c8826441cbe0bcd1938825841fc21bbd0b714c2e61d120f5d07598a8c41eda0ced05af8986452e20f130698812cc151e0e8f07138349c1d6e047706878492c1cc60bbd04c64e8e6144a04bf1e6c4c8e628a60d2706878398c14c614c905478263c1c4e0b27058b8365c653137d9850082ddc383e042705d382a5c1c1e048f04dc8298c26560f8504a082a4243b3) (ReplayFast.packedGroup 6 0x2f0b86da839a415660fff0e72841243c8a09670a098109c1ebe0fc7020a8fed463e60e5f06ea827d41a7604bb0765824ac1c8e0bfb05d98d02e093a0e5c9205c98941f7d380b99f98117c1f2a0d5f0bdc86f6c38763ed093f9c5ee437b61c3b0d224cfce1b6a0e69082b8424c39ca1d1f08a286e94280931f3875983ffc1ae60a4b04b9880cc1dda28f305ca8295412aa0d5f022f83fa420bd38f3877082f2251e73fb317b98db4c12da2ab297b9c3bbc16ba0ab307ff886cc3cae141706ae8fec41df609fb06fd83b2c1b960fcb04b583aac1d760fbb0263811ac1c121c0f06a8881cc1f7e1e470e2282dcc23de0cdc9039c39b440e93fb3854483ffc5d660eef10d98357441620efb06fd83b2c1f96096b02358262414520a0890d9c36b440ea1ce69759c94cc1b5a3fd307df8aace1b6a0e69084986f6c39ca114504b38504c084e0f5f07e38fb44348a3fb506af8117c1cbe09e306ea8afa413ea11e90263494ce15120db507ff8357441620efb04ea83b2c12d60989021a82f541cbe0f5f079182b641cd209b9054b85f044c11203391da82cfa7fa70dad1f264bf4e77920e629be9c34344fa70f37025b8109c1a4e0fc706738b74e16ce1c1a9ae9c2d7451621e87180c824cc09723ed3869e8fd225da72fc1022f4db4e4b620fbe9369c3efc75a70b6d1e464ab4e080228b112e482ae409720b810e934934e08020a8918288d844131120d387ff82eac08d60ecb07e5825ac7ee12b5385ae82ae409722b5107748d4326aa70db507598814c1eea0d15050a82f94437a0eef06af83d7c1bea0d6d076983cd46e62097310c68344c16ee172705994814e1b6a2cfd10de827541bea0bf5156188634757a2ec312c989b0c096d259387ae8b04c15ba2513072f839b465b20b1318268605429d2048f05478109c1c4e09a705cb8275c081e0b17021b829e41b6a0eb30d6a825cc781a0f3506af8e0341ebe1573022f4944e1d120db50759812d4156a094904b98130c1c260e6d050e853a417e61dbb05474b04e1eba09dd04be8fb0c57c60eef06b68e9c46c9a048f021383f1c43b92be3854482d741cda1679196c8c134302a14e9024782a3c084e0e2704d382e5c13ae0d3704fb8103c1e9e0b17021b8353c1f9a0b3f18518b4841fba0a3d17518397c14f22863069c8126c15360e9b0c3983b2c1b960fcb05ba825ac1eb60e8707238371c15d60e5b02438131c1e760dfb10118117c1caa1b310ad24a18e14020e8906da83acc1b320b9907af83cd4166a097304a48244c143a0bf3055185bc41f1a0f0107888238409212ea38200836d41a6a31f517ba83d7c08be0d5f07ca849cc23161cf3052c8e46261470db51d91834d463ea0f5f13218117a76470e5f053c8af0c09360a9b074d861cc1d960dcb07e582dd412d60f5b07438391c1b8e0aeb072d8121c098e0f3b06fd8808c08be09551f84838442b49202387598e0341e263c0d04b98370c50692bc386da83acc157204b91a0882da41732045f07af82fe41e6a1e3a9f61c39b46c492ec3955e8343c4d870d2707478b1f255870b7707bb823dc19ee042707138349c164e0ba7068b8395c1fae0f3707078123c129e0b37026783b9c08ae0bd71ac1837345f06090307368e2341ebe264318818117a4c870a8913f08fb84641a0fcb0c398357c16d60e5507898bdd4781a098907e4826d25f070eb307ff8398c14c6098b04b98270c6db93d8386d2834c4153135838b7782a241d120ab3075983ffc120609831c818117c4fc20fcb05b583cec1bf60d470842827d41f2a0955072a8357c1766098907f983f241d3a097304a4825741a260dad0599824c444913903873c8f00c62070e6d18fa8e2341cbe0f5f05cc812e409360ecb15c8876d278070e8906da83acc1f9a09a3059f839b463ea388d072f829e41ebe0b99020282fe409720ee106708126c1d36187304a483a641d960fcb05ba83ad41e26096b072383cec1bf6375504b94b3f61d120db50759825d41a8a0b45072f8117c7d7a1aaf1a3e812d4156a094904b983b841b86367d05bb83ddc084e0e27079b8253c099e31f49b3ec863458fa0e8f1f468349c1b0a0d0f05d14b1f61cda14e89a3ecb6f41d6633bd0777835b4771a14e90799812cc312e04d30579825ca677b0e6d1196874d43c512dbd824783a3c084e0d2707a7812dc5f9921bd995e8faf61dce0d27047b88634757b0e6d0ef24aaf61b9a3edc995eceb7412060a8310c682ddc1eee0cf7057b8109c1c4e0b2702538259c1e6e048f024b824dc099e0bd707938977477ba1aaf10ee8f8f41a2a0eee9f1ec36d41a1a0b950736879144e1a0eef06af83f14336a0acb08c583b2c629a049b167a85f3c08be0d9907b482ce277bb0e6d11ee85ee41ddd23dd86da86abc1a1a0b951196497761ffe0aa906d483bbc43bb0d6d0e0d4fb761ffe19851b6ec2f34167d26dd91588d0c275bb0db50736859e439921d350f148d8946c9a304d024782a3c1d1e0dcd02138389c1a4e0e17078b82e5c09ae09d7071b839dc1e9e0437077b83fdc096e2a1d06af83f14142a2c5d1634836d4172a040d1c2e4b1761ffe0da91e4683bba70bb0401050083a241b6a0f5d07598fad4413a2cf5026a82b541cbe0a7919568252412e6310d0c398462c133a04d30c2282e2c13ba0aa30db5837745a421deb05b482ba41cfa0ff904808350443c1209d822f811e4623a2b1d1536845141ddd2b1d87ae861cc24e63bcd0817836645a420a4506ee84782623b0e5f1956855cc24e60f5f06cc83b4c21cd2a1d87898a074683a0eef0ec48f1d2683b0fff06d48fad45fd9281d868a82f941dde3af107af4bfb61b6a2ded05da8f7b4081a2b6d0dfd83bba7bdb2c6906da4b7b6355e0e8906da83d741d660d0d17ba8a5d4172a0b5506aa83d541cbe187308c58252408be09731a088267409a60d2304ee899d41bba042516908f7843bd52b6d8744836d41d662a6d17ba82d541eaa2975072f8252412e60dd504ce8134c1a46267507af4a9b61abe0fc519568381459ea045f07b483f341eba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2757126bc29ac1cd62c210515824ac13360a4714a3812e24eaf0a010544836d416ba0f5d05598382414121c0f156982cc41abe0f5f1c4b8117c71d2278907e58337469c22f61079d82bec12fa099b10b08d1a42c5e0a2b04d9827d4137a0abd022382754145209350699824cc13120bb1070283dcc16e6099305a482b04271e042705d383f5c640e040d06c882b841e021f8f05134e25e1eba0bc306f08dc5c2c5e09fd18144dc5e1eba09bd055e8e79a562f0b5d07ae83514168a0e5f022f82f0c1bc23029079182c8c2c5e0ddd04de82af419ba34171cf3825ac5f520ecb15904d05e1b6a0eb305d5839ac1d96092b0523834cc12663b9b18348294c1abe0d7307af8355412e60d351b344e79e1b6a0e090e07825441abe244906aa87c3a4dcf0b5d05598d2a41a660933022982e4c19ba0ee305d98391c1a8e0b47076583f2c12560bab05e58e72a56cf0db507df8132c40ce0acb05e5841bc1d960fcb05d583bec16d60e091933886342ace39b1059f4c99e15120fff047b8349c089e20531828826241e922fa09033c969c167e39b110c682a0c16ee08f716848109c1a4e0ba707738d6d24b4f3ec310c6823dc1a4e044f10298ba9e1ffe156710698347461f629ca9953c3734518e2cc71e958795c5b7627269c53c2a5c1b2e042705938339c1ece1d89024449c9e1b6a0a3f068f82c7c698e0cf104e285cd41df60dfb144c83b2c1f960d5f04b5811ac53960e0904a88d71c1f7e04cb1a3d839b41e2631bb06aa8d4ec40a60b8f02278d9a4084e0d2705fa83f5c1e6e048f06eb8e8326b8f0db507e98a7ec67b60d9f07f483554458e09031b14834cc16ee0ae30a3748b1e4df6145f09204b31e1f9a0b3e9a63c3bbc1f9a1ee910634a31e1ff636cb05034831e1a3e0b1f059f8ba1c68e21e5716dd8f91c1206354704b6872ea6a8f0ab9025c89b4c528f0b5d06998fb4c12653e478b9a83bec1bf60bfb076583f2c12560e47025d8db4c53f60d9f1bc38c11a508f0de3066e4c11e12da1bdb0bdc870ec6b0d378782278488c171e044f02138349c152e092718434d61e7da23fb50d228357c1cbe045f07ca88b2a5d0f0db507068132c24820da305c78113c084e0d27054b8249c11ee0fbf1843c2cfc68e21e5716dd85cd41bf60bfb07e5824ac09760d1f14fd8367c28be1a450a8c8fb447f6a045f1b688357c1cbe0f950dae83d7a640f240702328372c12a20fab07044901e15d60e5b076482be412a20b6902324bfee1fea0a0d0486849043e5e044f07278349c094e092704f38d6d273f70ae704a44a7ee162a35d298fdc972456a521fb94588bea27df70eb3073687c226df70bc317e949bee1b6a0d5507f48407c08ca0493082f4b3ee1f9a2a291b14493ee17b209dc9c7dc3b84396928fb859a8367261f70fff04b5823ac1d96092b077d82d1c210a095c99bdc34441291237b86aa83fa45e912d7b87c6826b26af70e6d0b77877943c521aaf024782a3c1d1e042707138349c171e0f4f06a7812dc63e92c7b9b6e83ffa68f70adf1edd83bbc1dbe043f07ff8347c1b5e0b1f051f810bc179a3d2b0cda8d4ea7b770d1f12dd4b6ee093626db074d496ee1dde043f10dd8117a63770b831039486ee1ffe0bcd083785cd41df60dfb144c83b2c1f96096b02358a72c1b5e0b1f051f810bc1dbe0d5f07368d4ec1c720b4513f08814c12060b8f0f538702a6a77131310398367a72770d27047b8863262770b5d055c834cc1a7a0b2512d0498ee15660fff19ed836cc1a5e09ff020f8392c1e2a1f6f06c383e1c148e0ecb07e5824ac12d60dfb073585aba67b70fff068f810fc1f7e0eef07e782afc1e7e045f072583c5420de1e571e6d49b6e1d960fcb04b58391c1bf632709e6dc100415660fff0b9a83bec13f60dfb07658372c1f9609ab04b5836ec12f60e47075583aec1f76048702358703c1c1229cb15558791c1c020b6107c086bbc37de094d077682ecc70560d93020582e341399285b855983ffc1766049d17104be6e15be0fcf19cd83bba77370de304f188fa267370401054483ffc1e7e349b05c883e441f5e0a6f04b782ebc1c960f15020482eac08d6329b876583f2c1c8e0dfb12da4d26e087e289a924dc3ffc1dda3e6a944dc3ffc1a3e0fbf06df82afc08be0b3f072583c5468e21e57128d8367c7a5619b4928dc100416ba0ab307ff838e479561735077d827ec1bf60bfb07658372c1f96092b04b582fac16360d9b07ad82b6c1c8e0dc707558396c17b60ebb07dd8121c098e046b025d8ddac08ea097504a283ee469d60a8104c0833e416860f43066e88fa417660a231c704d3ae08020901076082704314e040905a88aaac5d55376b820082a2464d60f9504fa8d9ac12020ec104e08421c08120b5104c48ad847cd70f4304f1823ca6cd704010740827a4278e04089935c100415120ab307ff8aaac5d560e01074082a041b0209810204825341ef20af91f3883bb41f720bb504c48e0ac17660e11049182a1409620d9307ac4baae080209010f238270408112aab85a183d0c47d2382a9e55c3ffc15960bcb076583f2c1df60d8705b58351c1aba095d1195843e413fe0f150fb748cae7f62047e9e95c2b2c17960ecb07e583bec16d60d471938484ae1d660b77047b833dc084e0d27059383f5c1dce044f05eb825cc09263d749c15c2d7412660e330fb783f7414252fcb873a82dd419ea0ef508428462c1c8e0b470765824ac175639cb84758a72e141224d307044872e1f2a2e689f65c2b2c179636cb876583f2c1df60b6b06a38c1c245970ab304fa8c7cc544134cb850083a241a02092102488372417c13f4b850083a241e020941024883ca41e21334b868f810fc2d6a240b0bdc870ec3a3e1bdb13f9826e47f6a2f911b688117c1cbe0d5f07af82514122a0f9506ea827d41a760ecb0723880cc15660fff1ec583bb41f3a0bb307c98248c5c413d8b9c0581004312a17b90ff983efc3a3e1bdb04dc8bc2c38763fb517c88db441cbe0d5f07af824541baa09f5079d83f2c0956208b87d0838041741) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x131306cf810bc1b5e2072bf20c2afc15be04bf068f931041dbe0daf021f82efc085e0f3f07e7826bc1b7e6841242083bbc7d9619b4b620c3b843f4d4c4186e683b7c085e0daf05df87ba4a0827040b420daa0490830cf11d695c10680822c7aa820c3b9c72766580a020c9b741506218d168482ddc261e35b4abc0c28546c9167818e8082a5c1d2e09970be08109c1c4e0d2707e382ddc12ae04670b405b606174e0490a6c0c29e4129238fb04b959606493e2c7aa2c0c87fc1d5d798186da82ffc138a0ac505cf5c6061b7209b9048c893ea83030f130599836d41d660ed302698109412e60f551ec18daa2b5030b1f29405aa06a5020eeea540c23a416c20d78a940c36d4147e09c51d0f5f2061c620e8906da83acc7ffe27d306b88645c1a12096702138339c1c2e5701068682cd41e6a790104a4825cc143a4200ab80c3a241b6a0eb306fa83d5416aa097304a48267422ca048b0a948348c12220f231f245d4061b6a0bff078f8132c153d7901874483d741d660fc704d38339c13ae0d37073b835dc16ee0b8f1aff825246abe097304de8124c13ba3d751124837f430aa3f4aa100c3acc1f8e0ce704eb8103c171e1c1b1aaf825cc3ae20d6702498389c7aea0b17023b867547cbd3fff87eb810dc084e0e2707e38339c1ace1c1a91ffc36d4350a0b550f974d7fe174e046702138349c1f8e2dd290ffc28041d120db50228829441cde0e6912cf8342245ff045504c44f3fe31623240967fc3acc1f8e092702138349c1c1e044f089d4fdfe09a2194e97bfcf5fc1ffd377f86da83ffc173a0d7104f28a3ec1d593d7f85e68ad4c63f6049b054d83a6c13360ecb06e583f2c14560ffb07238371c098e0dfb02238b1fe16ba0ab307ff89efc19ba0de3145f828cc1cba0f930f1c49efe15660fff155f8294c093a100f05194b6fe3c521afb1f7d496fe1d6604d705c78a832637f0b990708865d27d7f0a010744833841dc2161107804aafe15660fff072e83bb417660a23072983f541a1528bf855983ffc1f3a049d05d98295417c63b3f86a1823ca567f0de302524ccfe1c660fdd04994f4fe15120ab307ff82a743f09393f85ae82acc1ffe235f069982df419ba0bdd111f82ecc1dda1806911fc2acc1c160f930d9382f1426b60da0941fc2d7415660fff07768af7c16e60d431ac8834ca57bf29df02004cf7e08020ab307ff838cc70560b7307768a77e5d560a8106c0825327dbf040105a881024329e09c106d04ab7e16ba0ab305c98114c59bf0bb307718337249bf26e707fd8281c1c0e0ecb07e5824ac17560b6b07158ac7a56bf0bab136d811aa46bf0b5d18d482aca5abf2289118f4d57e1b6a0eb30232826940926222102124f97e4aea0a98972fc4904171e044f02138349c152e08f71f684f17e17fe0fff07f7811b41dfd385f87ff825bc08da0aae902fc3acc1e160b0b04d64de7e1d660d8b0545826b2573f0a01058b8255c080a0bf904a083a624b3f09671b268109c16ee218c90cfc3acc171e1ceb1ec44da7e1d120db507e882524166a0d0d025b8349c16ce1144924fc339c1dce09e702138349c094e0e0f047b8d1824e3f169711f48c482563f0fff07d68a72a463f28b105ae82acc2a1e22890499834cc1bc609e3066e833f41b261c7705d94e87e1b6a3a6f071c8907c1f7e13f90265881ca483f0db507ff83f4c1c960f151bb78490465de09031b148b3ec16ee0b3f02138559c1fae3d2b0b9a8795c1bf62899069983f2c1abe263b0571811ac46f532ef91da82cfc2ace3d2b0b9a837ec51320fcb06af898ec08d63c21137d4ddbe171e044f02138349c152e0927047b8d8a41b7209b90d228fb447f6a36d1022f8357c1cbe21cb07af4e9be1b6a0d9f068a8fd3c549e0ffb02038281c1c0e2289116083b2c1b960fcb04958357c1b9a0bab024d823ec1df60d8706d583c6c16d60d47071583824141229cb04a882cc4599e372f07fa82834121a12410f978113c1c9e0d2702538249c13ce15671f874dcbe15120f5d055983ffc2ace0b3f18e78240c636e2ed315548dac413aa0a2904c483d2448320a5d07af82ec412160ac105d9835cc77920a63073182b0c479e09dd1dc483ddc1ba60e27024b824dc30160de491e7c3d741d660bd302018348c1bca126f04b94c73e08020b5d1324834cc12660d4505718663c19fa0d6505e081362599f0db507df8132c6aa60e6d1b128e4ec089d3f4f87ff83e2c1c960e7505ba83bd4210a2fcb1b8c83efc23160e4706af8d54c1cda0f13076582e3c4c920427048184022549f0db518c783734654e3ecb07e683514168a0b3f072f8117c5d4e1735144c8357c1aaa298f07df8132c6aa6357b1b3488634156a212a94c7ca2c47d6d318f86da8ad9c1fa628b113738ec3c1fea0a0d0486849043e5e044f07278349c094e092704f38bc3c7e1f35b5059f4bc3e7d6e1567083749c3e1bc230289d87c2d74156627f7056582f2c20de0ecb07e582eac09360d8706a3838241a660933189d83514168a0e5f022f8559c167e0bc306f08c6dc60520b230b178377419ba180f159049fde4a6e3eb7059f88ac4636e26490765826ac12d60e3b126b8280415120db505ae82acc1d660e0905048703c55a60b3106af8bb4c1ebe38e913c483f2c19ba34e117b08256c1e760afb04be8266c42c234691748828ac13660d7304fa8111c12e609d50514824d41a660dd304c482ec41c0a0ae307b982dcc16920ac1057c84e3c1e020b69021382b84174e0fd707078c81c330a040d07bb83a441c4e0da712c883c42636f0b451b7d8117a7d6f0b5d0ab38795c5b7617351ff4824cc1df609fb06fd8a2641d960dcb07e582c6c1c8e0eab048d83aec1f76046b14fd838241a8a23d7066e833f4309d253785ae89b5c167e15670f2b8b6ec2e6a3fe9049983bec13f60dfb144c83b2c1b960fcb058d8391c1d560ebb07dd811ac53f60e0906a288f5c19ba10b70ffb48f5e08020b5d0559823741dc60e3d069e82ecc3c8e0f3907c98380409b126d785268ac5c4c920ecb04d5825ac1c76) (ReplayFast.packedGroup 6 0xb5729e898dc2a9e30ab3077d827ec1bf60ecb06e583f2c1ff60e47026382eccf1c209e320085bdc613461ee1069382d9ce6c16771b99882e541f2a0a55022a8117c7a7e75d13f3858dc61eba0eb307e883b8416120bc906f383f9c084e0d2705bb82e3c14ee0f0f04ee825cc1d264dd10c225f9c61cbe5bb106e1959c415463cfeab38d11c48fa24671874482acc1d660fff057382f9c1f1e094904b983f441dc20bc907f982bb4176612f3072e511c615120db5055983f2413120b6b047583f2c12560a0705a38a2c41766525107f983d7c59fe0b35338856ec615120eb33f9895ac41746735133988383c1c4e0fc905388109c1f2e095707c78353c13120e17053c825ac11d615293f9083b2c12560973077d82d1c506956b1874483acc1ffe042339a88389c15ce0b1707cb8255c1f1e0d4f053c81014aa827f210770837741292271f07e483b2c1df60e5d0576862e417e61294bf98d1f44be630a27057383e5c12ae3ebf0c5759cc61d120ba339a889d241c4e0ee11cfd5ccc608024a31022f82d141ed261912bc08462c6d620b39055c834ec16760f3b025d837041d960dcb07e5824ac12020adb07fd8391c1b8e0bdb026383e1c17f60e81163f8743a946375d1072f835145e5209f51b58834ec167604bb07658372c12560ffb07238371c098e0bfb163f83d7c387610490e729cd84ce220d670a4a94a42afa30949057391f461c4e7350bde8c280414e20d11058485eec397153d1850083f441dc20b090502825c440414dd18556824b2eba30e8906da870ec9d4210490e729cd846bfe096706b382d9c084e0e2706938385c12ae0d0f25508343432f604b506e18252417460d851c7d54b461b6a0d350e1d99c42f9a30ab307ff826a414ea1fe904b5835ac16d608eb07658372c1f96092b024d83d1c178e0a0705a38926c51620bb31e9f82ce45f520923068582e6408662cc4b9a8c359ce6c153518744836d409aa7650bea8cfdfc12015d5182008280480220a3307e58361c08360ecb0dda82b2c1fc204110480812041e0227e907e383b84084e6d80bb28c7394129156518744836d412920fd107708135416121c950fd35494612d60d6b05b5823ac1d960dcb07e5824ac1df60d8707a382f1c140e0b47163f5214616ba0ab33c4892e441d960ffb072382ecc1faa09f5142d83cec14460fcb066e8378c80214b918559834ec1b0e09f5051983f541bc67d1105d953646156628b11b5883fec140e0fd5076583f2c1e8e0d47124d82ecac3230a9b3c488372c098e249ab748c2acc08660f93052993844ec220fcb05d982b1c49354a919bcf8817cee2152918744836d41d660df507fa83cd4166a369f04b982524143a38f2bc48c2acc1ffe049b074d861cc1d960fcb04b58391c1bf60bb32b908d02aee230db507348df4ace230db5073489f4cd8420d0d04b382b5409aa042710cf50c46f1420dfebe88c2d741c8e0d47076583f2c1a760bcb05039bf82f2230db50759825cc156a2ce112df82b5c084e0e2704b382b9ce1414e11bc0882d72ec230b5d07238351c1d960fcb07958126c1bb60bcb05039b0441d360a0714588ad42d8230cdd077482ce414b2096509ad82682f0230e9b07ed8281c19ba0ee9159f8259416714011850383e1c51620a32b7f0d228408020ab3059c82604124a0d250480827d413820fd507b28c494176543e185ae82acc1ffe0acb04e582f2c1c560ecb06e583f2c12560d8705e38351c1c0e28b105198278c1bc6174b05d983374153a0bd5092b51b86153e750139d056b861ff60e070765824ac1c5619b5132450b86140e7ba0be70c3ffcc9c20e4b058f82ffcfcc209beb270c3ffc179a7760bc70c2d7415660fff11af8294c1f260cdd05d983bb414aa3b3eb7b0c2d74d0c20ab2bbb0c3b7caec30bff04df82efc097e0ebf0217836bcc6c1736184b687394e141636186da82c7c1f9e09af051f8505c3cae3d2b33d09f984162a09c506da85cd41df60ecb0723839a4bcc17e61bc5083efabcc30b5d05598ffa4516209331dcd82b8c12da0d5f1fff89f4c2d6a10490e728451412ce0d6702138389c172e09d704ab9c184f9020f5f3430c294c1f262cdeb830c3a241b6a0eb306aa988841a1a0425079a8f5d4166a4d80b3d0c3bbc336a5a80bdd0c3e1c51620932b5d0c3cac653604aab9d0c3f4cbb4153a18cda8ac7ac743259f16269928443195da1850083ffc1cda0b1f3c50836a4b3420b0122c056686085e7ea0b4d0c967cd8420f270b3c8129c15ee218cbf50dba8415de2c5cb750c28fc90814ea1879b812dc084e0d27067382d9ce1415aa186da83d147f694aa1850083a241b6a0eb3026a82b5412920973068881244f4421528b250c2ddc31ca13a8bc50c36d409960a3f2050522861cb20cdcb850c58ec1d1150a186d5810ec23b140a1875f9a482fe430f5d15cf811f417f14f21904581002ee430a81048055c8615120ab307ff827b4328d5b2186cd83d6c3b6a0bb907668a9c2c6430a89077d82fec1d96092b04d5825ac3b6a04bb2d10810a414220db0b490d15041b5a1ee904d7836bce44141219c7083ffafc430e8904a782d3c084e04a706738285cd8820948bd10c2dc433c15a21854485d74637e22feb910c3b7c177e4220b110df0841b694221825f96082f8430d55071882e92d8430db507348280409120f090518825c41e015821b810810bc60ea0d9eb810c38e4085e0fff2420836fc087e0d1f055f82b7c1e7e0fcf077783eb41a2a73c126e08814ae7830b8f02278109c1a4e048f047b886345b7d4dc18778866d4159609cb05e5810ac1d960dcb07e5828ac09360d3b021d8351c13b610852c608260c431a48c105bb823dc19ee045f02138349c164e0b45068b83f5c091e0ee7022782f5c657a09d52bc0906041abd58c19b1283734ca8148c184818863416ee0f77047b8109c1c4e0d27079b8123c129e04cf07738113c355e31f5072f83514657a09d51c468462c1ebe0b990a5a8b6d4167155419cfa81012ca8321b51b1251506fc821ee905df83b7c097e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4258b09cc10fc1e7e0fcf056f82afc1a3e4c39059f558e61b6a2cfb231ccbfec47697a3985e1837847f816a39882d8716c390e385f04778107c98717c3984d783f3ca8716c39a72c8367a98730fff0725950e61fa67659021787d6c1b6a09c5075f9c0e6147e5bd8a81ccb57c336a0acb05e5838ac1d960fcb04958361c1a8e0e07145890d62b7b30b1f05df812fc1ffe73590678836a41e2a4e5906d783b7c1b3e156715af8505c7a561e570b9a9ae841df609fb07658372c12d60adb07238371c1d560aeb05ed83aec1f76048702638e87cc9b20d5f05598946c67be283f022f82ecceeb20f9307af5936615120b5d05598fb7c1312393f0499838ccb0b209e3066e82ecc1afa0e3520905dd661b6a5d5907f4835546c52715905bb86d6c1d717359876f83bbc1b5e4258a1acc24cc46be0d32aeacdf164152e0e9702138389c1f8e0ce7021b8b97c355e515917cd5c56615b215a0a8acc36d41fd20d5533c08547c1b86179ea72cc38e4f9c1765987ff811b4163e5a58a32cce29c1fa21304ad2cc28fc1dde04bf06d7810bc1dbe425986789be62f8b30a0104dc836e4c8b20dd9070c85002c8b3718107ae5116612662adf069956166667e0b5cb42cc2dac11d60fcb04958281c603242e105a38ab7adf330b2d21cc53e661b6a0bff04e2826facf33096d23ccc6f6c571a0db5073489f4c7ffe4da92ad497a628733096d0ded836d41cd227d31fff936a4c94255a905df83afcbd316999850083a2438de0921078084e3c11c2337aaf4cc2b7c1b7e0f3f055f836d41ffe1f5b04e284904c7426fa9072583f3c135e4ea939b0870ec39ca096706b382d9c084e0e2706938269c172e09d7073b83d3c17ce0957023b825dc1fee0d0f020083ffc087e0d1f059f8559c96d243e90754826a414ea0d75047a82bd43fd2096b06b582dac11d60ecb06e583f2c12560aab024d8376c1b0e0f4705e382f2c140e0b47360c8367cd0d26f290e5d836e4137277a93c7082da41b320ea528508380415a16c19871c8a2c4a0320d5f3bd49cea41466045f3c7083d7ca5226cc8a80cc36d41eba0eb3071895ba41aaa70613b8882b8c1526049330348d57c146609dd04b98fd2c13264ee8a1f4c36d41eba0eb32b94838e4162a4a29071895ba41aaa70613b8882a4c092660691aaf8277412e63f4b04e993ba61b16097116bd55ba61eba0eb33e40811e4084a676904b99c3a413ba776905fe837f4f22244e93b8892a44134a09711fa5513a61d120db506fa82d542a8e1844b874c36d41eba0fff05ce82a4c1f4a0ba5053e84d1aeed30f5d2db482772ced30db507aa8124c17495b69875984dcc12e54b69bab490da4d0d209153eb450da61c726360beb4c367cd0d21cbb13f9986a2ead30ab3053a835d411ea1fe904b5835ac16d608eb07658372c1f96092b07a382f1c140e0b472e348367cd0d26f290e5d89fccb54278e1022f8397c49364fa905d9571a61c7230192170887ec15c66f6106af83d7ce0c27c80b434c367c1abe362922d48fb42c0d30db506fa8f5d40926197ab7d4da6841f7d4fa9849190482ef530b5d0559810cc1bc609e3066e82ecc14464120b9d4c100471d20f69059c9f3441b8277210a4d536a6174e14b91aff556a6171e18e50874516a61f8e1d1b0213825c414e209670b7481222c3530bff051299aa4137e6ea9859f93aa638761ce51aff8d6d2cd530fff052682f348e520bbf0fad85ad408be0d9f0e5d95ca41f2a17b935d085cd437b61c3b082493c841df60bfb1fda83b2c12560e5f0723812ec128a22cab794c367c39761c5707af55ca61b3e1cbb19a551ca61eba0eb3071c924a41ec608e30671811cc14be0b4507ca83da4c25208df0c898259c084e0e37073b835dc6efd492985ff826fc2d6a4a28b094d3644d4526e91055983ffc5efe7ac9242882a7413660eed2a7883972d4531e571e64528a615120e8907ff8357c1f7e57612ea482754176a0475366483d7c1baa0bd507ea8397ca9e218b9072e82474ed924bc9145883fec140e0ecb07e5833ac16d6098906a497724afa14bc9854494944ca12098906a49c724bb930a710688812a41c2e091702138389c174e0967051394724092171c9abe883a22a3930a0104b0833841d920f0104a8825c4161176c9822f83da49b226e913d64c10041512619121f094944ca122f7f059c826241b827d50b664c28041eba0eb306b885ee4387610490e729cd846bfe771133888259c1ace042707138275c1c6e1cdb075383f1413ca34cb05018374c1e0209dd04b9828c41d1a0df30e7d5752608020d5f07df95d84cee2090326248117c168a0f9507b495e0430e6118b055c834ec16760b3907658372c1b820d9b05758396c098e090125408926c1d023f7f07dc834144e3e0de30e79531261b6a0e7933c4837d4a6a21c3b082487394e6c235ff07e499c4412ce0f5f02138385c95420e5f06a29a622cf135689072f83514ab120e890e729cd846bfe094906b383b841c4e049106c88268cbe61558986da83f24ee220b3507af9a62617320a8907ff94944c642098904f6811541cba175d090596c82ad1352d107af836d4dee26e0907e4829c4096a0d112e448258419c27f08ae44c3d7409220ba707d38119c084e0e27069383f1c16ee095705b39ef44140a09bd04ee5fc2608020a01054483ffca4a2098904f681154ca120ec91fbf8254416120967021383f1c1c2e0f01025482b04123a392104805942619d60aeb06f583b2c1b96092b07fd8391c1b8e09fb05c38271c58fd6e098e7283a241b6a0eb304a4835241fa20ee12e0482ad42092736104b98359c143a1e84ae04c2a2416ba0ab307ff9494413120a9d2f7899fc41cba0efb06fd953c41d960fcb04d983e4c1ff62e2120088288c508d67f1855983acc1ffe0aed0776959443f4e7e210598825c41bce0be702138389c171e0fa704b98124417e60fe1057186ed4baa20feb07c98372c128e0bb2af78c3acc1ffe0ff307d9953c41cba0aed077687e9c8ce20de7020b8389c084e0b2706b38133c1f8e) (ReplayFast.packedGroup 4 0x47f986da83d7415660eb307ff942e4149a0bbf329c8240c1b3e0b1533bc8243417ea040d073486abc6cd26a8107778339c336a0aa1205c940e4084e0acb04e582f2c1c560d5f07eb8253c1d960dcb07e5824ac43520bab077d8361c1b56098706a38381c12e60933069983fcc15c66f6105a982ecc12fa0f730b1782974137a0a9d023282ec412a20408b3bcd8de408be4b7907779dae4dd514b798678940e4baf20d5eb1bcc2f0cad720ea31387575e616ba0b452d70952e414020b5d07ae82acc1ffe0f5f1d37866d4159609cb05e5897a41d960dcb07e5833741a760efb07838361c12760d4704be824cc1a66162f04c98364c14260ebd025e835cc12aa0f7308c58297413aa0a9d11ff895841c0a6db906c88264415c273b9057383b9c1c4e0d27049b8249c1e020921071083792e7730e891ada82524144e0f71048887e3adb730e89075982e9c1f4e0427071383f1c19ce0e1704db82e3c176e09490226825cc1ee20d4d34cc854a2ed73096d077755ae61bc23e4107ae82f0ca57204630546827f42c5d52b986f083644174e0fa702138389c136e0bb73d1c552e64b923ee10cda82b2c4bd20ecb066e8361c25cd50b9b61c82cfac1730fcd2a9c502e6d0b27b39145883fec1c0e0ecb049582eac1c5653a0bd9cdace4336a24deb59cc2b2c17960e2b076583f2c12560d8706a38381c88b14d3984b6919641d715539be1c82cfaca73463906da514e61ffe046d0dcd86a1c17de6a38b89cc2ffc1afe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdbf079f83b7ca5096a85a84291212950b0fff06d497212a50b5c850217826bc1f9e5084ae42c26bc1ffe6a05072583b7c9f324c04a242c36d41ffe6a0507259d964138a6404a842c3ffc15520da9047a87fa41b5e0ebf07ae96c141dba0a1f051f9be62b60b4505077782c7cd40a4f993682836b4c2720a3f27545b4161ffe6a050725828fcd0b26798a282c3ffcd40a0fd30725828fcf3024e0507b782dbcac7209ef229c9c0e29c0b0a0107ae9681412d20d69269c8387ab40b0a3f212c5a81617fe09bf025f83efc1b6a04cb075f83b7c177e73a0a602c10fc097e042f3202c3afc1b5e0fcf0fad90014c00a0f5d076e90c42c00b46e13f30500161fa60d1f305c82c7c147e47f92a9c82efcac71) (ReplayFast.packedGroup 2 0x56f82ffcd40a0fd332c28347cb70a0aff0497811bc1e3e0bdf047f8f17c1ffe6a05051f996141b5a046d05d6812fc8f315b85855f98e14159e0bcf059797612c70b09af06df810fcdb095d8582179b6161dbe0fcf025f83cfcd5096585868f810fc15be0bff2b42833fc125e046f078f82f7c12fe0f7f254283fbc147e7138ab42c12fc157e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 100 ||| pos 103 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 100 ||| pos 103 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 100 ||| pos 103 ||| neg 106 ||| neg 107)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b100 : f 100 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 72, 79, 84, 136, 145, 184, 200, 206, 213, 215] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 100 ||| pos 103 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 200 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h72, h79, h84, h136, h145, h184, h200, h206, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b39 b42 b68 b72 b92 b100 b103 b106 b107
