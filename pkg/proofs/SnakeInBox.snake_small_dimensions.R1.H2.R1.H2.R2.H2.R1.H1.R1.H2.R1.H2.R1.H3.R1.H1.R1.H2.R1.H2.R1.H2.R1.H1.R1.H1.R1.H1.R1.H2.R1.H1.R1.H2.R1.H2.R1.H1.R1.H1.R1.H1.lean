import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 4496351235)))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 110512261111943) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 113810124955783) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))))) (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 88859811120682653817520134) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 101716168319113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 1400875)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 25841409253391)))))) (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987297813)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680279) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 8657575993) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56630687948871)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852101)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 119310502125765) (.fork (leaf 128107668906181) (leaf 119310502109321)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130306960629957)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 61028331806791)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 132505178595533) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 64327403610181)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 65426781003799)) (.fork (leaf 65427317907479) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 136904298930377) (leaf 142661511833270045606740120))))) (.fork (.fork (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 108807751488355205487591464) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630434348)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 140203907735759) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151125025727869210456654004) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554777) (leaf 136905775554745)) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 136905641107641)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4309255)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4243829) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292993) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424121))))) (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 98967589650476) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 13690953804) (leaf 14698512460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32b09138c300478e334711638c32a41281347186b1891c63bd6387198808a1c67f62307185f5881c63f262bc09fd8c7cb45f630d631bd8c77ac4f63081b1dd8c586c5763310119d8c2fac47630c1b1ed8c786c5b63161d1ad8c211c4b6315c71cd8c221c53630aed18d8c780c436315fd0b894fac618022eb18be28dac63e5a26b18f648eac61a6e2ab184ec8206265631f6904a048ac62e860a529e58c5f1459630d371a58c2764558124b18be28e2c61ac628b18bcd8c2c610b620b185f58fcc63c362f3186038dcc6178e273184968ecc6106617129598c21c4666339911198c29c45a613d3186598572a5a6308011a98cff444a631f011c98c2454526308b11898c324442630b211f18c36cc5c630bb31b18c5ecc4c631fb31d18c24cc54630b331918c7ccc44630cb31e18c29cc586316cb1a18c2aac486323d11c18c5cac506309511818c7e5440630acd1e404ff4612c62fd18f198df462e6627d191c88ef4612662bd18f998cf463d863d5091e8c21c47ba3096316e8c7ffc6ba30c7312e8c79cc73a31f4b14e8c23ac63a3095110e8c29447da309e31768c34446da315d31368c360c75a30c451568c7a8c65a317251168c79ac79a30b6b1668c212469a309331268c32cc71a3092b1468c32ac61a315cb1068cf2043f293f5186388bd4619b637518b6d89d4617d63b51860d8ad462f3633518b0388e8246a31fc905f44f5463cd62d5184758d54613c625518ae98c14272a30a7914a8c31e462a30a2510a8c57647ca3084306514b94613a625c09b28c5bb415d9265185da8e9462d2209509528c2eac3d3932518400889462e5a3c518b998b1461a1634518b55891463e02385185f48a14614521fac9828c360c3d45205185a985c4a7f230d3b0fbc4be463fd637918f2d825224f231fad1dc8c7ccc2d552b918b7287eb2672317830fd648e463c663d919c308b6461266359184e9896463cd616a29cc8c2ed453230c1518c8cca44432316911f48c25445d2308551b48c79cc4d231f3304e54ea463c461f789548c9b043c153291840088a4610e23c9185da8b246182a3491842a892462d96389184e58a246126630918f99882463c663f1186798bc463ce637118f8089c4611e23b118b088354256230d0b1988c7ccc3ce5231184288f44612462d118f3c8d4462f2209489288c33743bd139118be28a4461ac6311184e2884463b8a3e118f748b8462e2636118fad898463fd609c69d08c358c54231ec71908c209c51c1221185f58301a782316b90ba24b046100234118f80890463c66381184998a0461ae632e09808c34b4402323e10b314ff861ae62fe194f08df86126627e18f858ef863d162be1848c8796267c31731059048f862c0e3de1860d82b1a5bc308711af0c79cc4bc316f31d704e786122208f094f0c21c463c30d7310f0c5dcc7dc309331770c7ccc6dc30cf31370c79cc75c308f11570c244414a132e1840088b8610e23ce18fd88b3862f6234e185e8893863fa238e18b988ea0251c316d30b894c386510220e186838fd8617d62f618efd832326ec30a4b13b0c2ccc76c30b7315b0c7cc41b6133618f0188d8610323d6185238b586183616da9ab0c7d0c574125619c9082dca72c30a1914b0c2704103131618ff5827ea42c30c711f30c77ac5cc32a61040d4d98618e2266186838e9862e0e2a6185f58c9861836226186038f1863f3623a09630c30743cc5346186b987ec248c30d6104ef4e18612c628618f198c1862e66206184998fe863e662fa18f358de8611d627a185518ee861b0609e295d0c28c4157133a18f9885ec24743352104844f68618022da18b908d686194209b492d0c300473431f611f604a6862f3631a18fcd8868617d63ea1860d8ba8619b636a1840d8e7024d431f43055c4ea861ac20cde9550c300465431f2d1150c211c79430c471650c2fac69431feb1250c77ac71430d071450c27ec614309411050c2bb47e43167d1790c5f942ba93721860389c863c0e3b2185f58ac8614363321868388c862c8e3c209e90c23cc5a4316b30bb54d486478217c49290c59f415d9392185998292a524315c50b324c4863e5a21218f5a8f886156a2e2185c88d88610ba0c949310c7cb47443167d1510c2b5464430aed1110c217415693c2194408780a58430c711a10c5f144843179b1c10c341c504309091810ca20440430b491fe0c79345f831e031be0c24b44f8316471de0c286c3c0d2bc18603824b267831ecd0b8948f0616923dc18f26824b25b830db11ae0c24cc1ae525c18ae98278a73830c0114e0c206463830a1910e0c27047d83176104a04bb0613460c8c9b60c29e44d8309330f254eb0612860c8c9560c300465831f2d1160c2144798316c91660c7b24698316811260c2e0471830ce1060c4a306180230c18638883063fc23f41860887ad25e830c711ba0c7ffc4e830b671da0c2d5c12112b4196a08cd061a1e2341869b8f5064c820b0e96a0c7cb46a83173d12a0c28f47283087714a0c5c7c15d93141867e88506176a1e349f20c82045c833f811b20ca204120526418f968e906187a2a418eee82bb2648317c51120c2ffc78831fff1620c7b64688309d91220c213c7083160f1420c2a6460831f191020c7f2410f93f8186838be062e0e378185f589e0618363b8186038ae063f3633818ae38cc02470308011ec0c21c45b0317ff1ac0c2ddc4b031eef1cc0c267c53030b3f1d404c6061002218184388fa063ffe2e81863b8da0611de26818f8f8ea0611e22a818f808ca062de622818f9985cca7903172d1640c7a54690316e51240c77d471030dc30fd64a2063e5a308185ee8f002410308471f80c591c5e030beb1b80c286c4e03179b1d80c7b1c56031e071980c31c446030d631e80c34b45a030b2d1a80c59344a031e4d1c80c5c4c520315cd04844c4063e5a21018ef58f8062c362e0185f58d8063c36260184238e806110e2a0184818c8062c06220184ce8f006147a0aec9600c2004680308711200c78cc70030cf31400c7c0460031e6f1000c327c11e1) (ReplayFast.packedGroup 6 0xac7139ccc7643cc53b3984008ace62e5a333985ae88ce611ba3d3985b08b4e63f5a35398655894e61356393984998a4e62d6631398539884e63c163e3986458b8e6156636398af4898e618d23a398f808a8e63c2232398528888e63f321f189e1cc7cb458730d631a1cc5dec48730ac71c1cc798c50731663181cc2e4c407317531fecc5c4c5fb31ec71becc271c4fb30beb1decc7fac57b3098719ecc5e1c47b331d91eecc200c5bb325591aecc2e744bb317fd1cecc787453b30cb504aa4c7663e5a21d9860e823f27db30c71176cc5f146db30d63136cc7b6475b32d59156cc306c65b30ac7116cc798c79b33359166cc211c69b31647126ccf96471b30beb146cc286c61b30945106cc5e4c7eb3179b17acc7b1c6eb31e0713acc242476b3171315acc57341a593359848188d663c063d598f3e895625ab316071aaccd5a4165925598f968e5662e0e295985638c56615da215985ce8598a7cb317c5172cc358c6cb30847132cc291c74b31647152cc2fac64b30c1b112cc286c78b31ec7162cc2b1c68b317bb122cc781c70b31e63142cc599460b30d2d102cc2cb47f330ad317ccc2e4c2e25379986618798a4f3328990be24ee66148e2b9990408ce6618362399856389c627b3317c516ccc2ffc6b33081f12ccc313c73331ed914ccc2df463332f7110ccc240c7d332f190bdd4ba6618023699863889a662f8a3a9985ff8aa662fc23299840888a662fce3c9986538b2663db2349985be89266120638999db482e6251331ed9184cc2df4120520998f038fc6612062f19850d8591a6e330be504aa49c663e5a3b1986b18ac66190633198f31877fa46331f2d1e8cc358c5a331ebd1a8cc26f41005251986388e4663d8e291985e38c46617d621198f0d8f866180e2e19842d8d3a26c331e4d04844986610c21f009d0cc792454330ad3190ccbd044433094d0b894f06618e22c1986b18d06618a6241986c48e0662e2628198ae68bd026033170705764806610e23fe985e488da25fd31f2d1bf4c36dc4fd317ef1df4c787c57d32f7119f4c36ec47d30bbb1ef4c5eec5bd31fbb1af4c2fac4bd30c1b1cf4c286c53d31e1b18f4c341c43d3177b1f74c591c5dd309071b74c240c4dd31e031d74c2cb455d3167d1974c7b5445d30aed1e74c5e7412a92ce98b62823c269d309091274c7934165938e98f638a3a617d608469874c772441d30bc91fb4c329c5ed30b7d1bb4c36644ed309031db4c7f6c56d31feb06234cda62e4a23698b4c8f5a62d8a39e096b4c7fac1ab535698b03895a677520d2c9cb4c7cb452d30d6318b4c2cb442d30c071f34c281c5cd337211b34c2fac4cd31feb1d34c341c54d31ec71934c27ec44d317131e34cd2242fa92c6986388d1a62f8a24698fcd8e1a62d76286985dd8c1a6148e206984848fea612062fa98f248dea616fa27a98ba28599277530d6315d4c291c675315c7145448ea611a61e029ed4c358c5b531deb1ad4c206c4b5331011cd4c2fac53530c1b18d4c301c435308471f54c571c5d530d2d1b54cc2a4165926a986b18eaa619b62aa98b6d8caa617d622a9860d8f2a63d8e2ca98b038d2a6148e24a986968e2a6165a28a984818c2a656521e029054c306c71113f29869b8bca612ee372994a489ca652523b299dc8823aa56531f9311944cca61836177a9194c234c2e253d2985468b4a62dde35299f44894a670920a189c94c2a442eb129298b968c4a61aba21298fae87eb27c5308011714c21c46c5309631314c7ffc74530cab1514c5aac645309331114c7ccc78530ccb1614c28ac685308eb1214ca5247053168d1414c263460531f0f1014c35d47f93177517e4c33746f931f5d13e4c23042bc93bc993c8823aa5793298904814cf26195623c98f558f72612662dc986598d726189625c984258e7263bb20a3894e4c792c639309330625487262e5a3ec984ae8bb262eba1fac9b64c20044d9308711d64c258c559316c51964c7f1445931ec51e64cb784599308f11a64c278c49930a911c64c216451930c4d1864c244441931f011fa4c7c645e931f4106444dd2610e2274984b18ed262e4a2b4984228cd26188a234984788f52613c62d498f488d5263ca6254985288e5262e320b5894a4cb94412c5314985f587b1a429324890b894f9263c362e49844382bb26c9308011324c5cb47493095d1524c5d7464930c611124c798478931fad1624c7c04689309ab1224c5acc156538499ac487cb2509316db1824c276c40930c1b1fc4c786c5f1316071bc4c291c4f1308fb11c44ee261af62b8986038ce26108e23898baa8f626165a2d898f6a8240a6b13208112c4cf90473133f8114c4c780c6313167d10c4c7e7415d93e898f968ba2619b636898b6d89a2664123a8985f58aa2618363289868388a26148e3c8984818b2263c0634898b3e892262bfa0aec9c44c291c3c05288984818c2263c06208984be8fc2617fa17129784c291c6e130c8d1384c306c17f53b098b898ac2615da33098ae388c26183617069e84c22443ba92d0986008d4263e5a250986b18e4262d9229098f648c4261b6e2109857b8f82617ee2e099f588d82666c2260984698c82274131e111504c7a4414a1320986b18882619b63c098b6d8b02617d63409860d890263d8e380985238a0262e26300984be8240a401309031ff8cd5c42ba92ff18f968dfc61ac627f18ef58efc610362bf18b0d8cfc6620223f185f58f7c618362df18f0d8d7c62cfa25f184be8d6c273e3080114f8c21c463e30bb510f8c99447de309511778c35446de309911378c7c0475e3161104784abc674e20c009978ca4842e2522f186008f3c63e5a2cf18b648d3c62e2e24f19fa88fac271e308011478c21c461e309e11078c578414a13f718b2985c4a5ee30c711bb8c5f144ee30d631db8c2a1456e316850b324cdc612fa23718b268f5c612062d718bea8d5c662c20c4692b8c5f1472e315c514b8c788c62e315fd0b69485c63d223e718f808b9c6122a3671845882c824ce30aa905764e9c62c322a71850c8c9c61952)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b9513eac231c77ab0cc715eac2b1c67ab0beb11eac7fac7bab0c1b16eac7b1c6bab0d8712eac581c73ab171314eac9f941a5931d58be2887561ac63ed58fff8bb5645aa36d58b8989b562bfa3ad58f018ab563db232d59e928253a45ab17c51e6ac7ffc59ab1ec71a6ac2fac49ab087b1c6ac35ec51ab0c07186ac261c41ab0d2d1faac7d345eab29551baac7d7c4eab23551daac200c56ab1e0319aac7b6411f9235586008f5563e5a2d558bce8d55612aa255585aa8e5561b82081494aac5f1462ab1fff10aace1547cab1ed9172ac780c6cab0cfd132ac9e5474ab0a73152ac2ed464ab0d91112ac24cc78ab0bcb162ac5f2c68ab1f55049a49156126617ca9c2ac7ffc50ab094f182acb09440ab1f331fcac79cc4f292f958f6c8de561afa090293cac3644772b0bb504a84ae563e5a339586b188e562cc63d958f318b6561846359585ce89656552a399584018a656108e31958b238865617d63e95850d8ba563d8e36958f0389a562e263a9585c982cb2552b0d63194ac364c452b17131e4ac23f4592b1ec71a4ac2fac130d249586388e2562f8a28958f968c2561ac620958fff8fc562ff22f1584fc8dc5615f22715869f8ec56105e2b1584d78cc567db2231591f28f45610da2d158b118d4562cc6251598088e456118e291586638c456158e211585f58f8563fd62e15860d8d8562f362615869d8e8563d8e2a1586c38c8562c0e221585238f0565ab22c1585968d056194a241593f28e0562e26281584a68c0563f26201597a08ff9610062fe585248df963f3a1f7893f2c358c77cb15e315f2c234c67cb08fd040148f9618e23de58be28b7963e5a35e586b18979646ca39e584638a796198e31e585638879617d63ee58ff58bb96183636e58bcd89b961a0e3ae585c38ab963d8e32e58f1d88b962c0e3ce585238b3965ab234e58576893961a5a38e585968a3963d4a30e585a18839662ca3f658b898bd962b9a3765846989d965e823b6584018ad962d1233658b0e826e246cb1f2d1eb2c358c5acb16631ab2c798c4acb0a231cb2c350c52cb0b431d844c5961ac621658af18f996129a2e658fc98d9965e8226659afc8200a74cb1ec31532c7b1464cb08cd1132c27f41aa53c658f968b19610ba346585ce8919612aa38658f6a8200a50cb0a5d05764c1962f8a206591828fe96194e2fa58f6c8de964f3227a585be8ee96634a2ba586238ce96175223a58ff58f6963fb60d9896d2c5cb46b4b0be912d2c77a4734b1fc914d2c29a43f5931a58b3e886963bca3ea584818ba966ae20bd49b52c20044d4b17331d52c342c554b16ab1952cb094454b29291e52c2fa4594b1de91a52c5f24464924a584008e29619e628a58b798c296604a20a595e28fc9612662f258f998dc961aba27258be48ec963c162b258b998cc963bd2232584b487c027a4b35251692c7ccc424935258685894962d56392596128a496525231258534877a2424b16f31f12cd2145c4b1e911b12c79cc4c4b0d8b1d12c7d2c544b08eb1912cb784444b29491e12c5b1449092c258b968d0961a1624258b558e0965252282591a887eb2604b172d1012c5bcc7f8b2bc517e2c7ccc6f8b1fc913e2c5aac3f593bc5860d8291a578b0cf319e2c5bcc478b09331ee2c7ccc5b8b1e0b1ae2c5aac4b8b292905f44e716179229c5851c8c7162bd221c58434877627d8b1f8b1762c352c6d8b15d90fdc49b161ac63ac596ac8ab16120632c58f0188b1618363cc584be8b3164bf234c584bd893162ef638c58b898a316588a30c5910887b1a418b0d631fa2cb5645e8b09031ba2c780c4e8b0c1b1da2c25f4568b0cfd19a2c5cec468b097b1ea2c5dec5a8b2c451aa2c301c4a8b0beb1ca2c7b1c528b171318a2c2d4c428b0cd31f22c35e45c8b0ab71b22c36444c8b08c51d22c21a4548b17591922c77a4448b1e8b1e22c24cc3c152c4585968d116430a24458f6a8e116152a09549422ca4a4608b3f291022c32ac7f0b0aab17c2c5aac6f0b09ab13c2c24cc770b0b3315c2c7ccc670b16b311c2c29cc7b0b0b4b16c2c262c6b0b16f312c2c23ac730b0ab314c2ca81479093185842389e62430b2fb906b14fa1617fa2e858b898da163d8e2685928c8ea1617d62a8584e68ca16180e0d2c9142c5a8412913c8592428b2162d8a348586c88b782490b08711c42c258c510b17251842c3114410b08451f82c278c5e0b08f11b82c7a444e0b0a511d82c5c64560b09fd05ac4cc162f122de09182c5f147a0b0ca71682c29145d31350586c8829424a0b39e1054c4e4163e220b989482c2004620b08711082c24447c0b1e111702c85c411e136058400898162f923a05932887c02540b08011902c59844c312205866985992780b1f2d1602c358c680b3b991202cfe04700b31f91402c21b4600b167d1002c200c7ff325f917fcc5c4c6ff31ec713fcc271c77f3251915fcc2fac67f31feb11fcc301c7bf3178716fcc34b46bf309cd0bfe497e61ac639f984698a7e616a6301098fcc7cb443f30d631f7cc2bb45df324f91b7cc2fac4df3179b1d7cc7b1c55f33301197cc5c4c45f316071e7cc308c59f30c1b1a7cc2b1c2cc524f98f238e3e6118e3798947cc7714742130f98600883e63e5a3f798b268bde612fa3779848189de6108e3b7986238ade617d633798ff588de61a0e3d79844d8b5e613f635798fe3895e65cf2397985768a5e619d2317984a0885e617823e79841087f525cf317c51b3cc7cb44cf308511d3cc5aa454f3091d193cc347444f308a91e3cc294c58f31fd51a3cc2d1411212479860d8e1e6143628798b238c1e6120620798f018fee62cfa255897dcc34b46f730b2d13dcc273477731ecd15dcc5934677325190b8948ee618363db98fcd8b6e62c0e33809adcc358c4b7308471cdcc291c5373164718dcc820443730beb1f5cc306c5d730a1b1b5cc785c4d731ec71d5cc2b1c55731e07195cc798c457316631e5cc34b459730b2d1a5cc5d4c5f3124b984a18e2e64ab20802945cc281c61731607105cc7fac7e730c1b179cc361c6e73) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x863156ec781465bb09af116ec7a0c79bb082f166ec20c469bb080d126ecdd8471bb0bc9146ec2e14127130dd8600883763e5a3f5d8f3e8bd762f32375d868e89d7613523b5d8baa8ad7612aa335d86508250246bb0c011eaec7cb45abb25a11aaec2d544abb17551caec2a5452bb0d1d18aec36841831215d860a8f976176a2e5d8bfa8d97670ba265d84388e97613222a5d8b488c97611e2225d98c08f17619e62c5d8f728d1761266245d8b6582e5270bb1fff1d8e4a1762f8a305d86b1881763ffe3f9d91268be765a9a379d91ce89e76108e3b9d85238ae762c8e339d957a8f6d2473b1fff1ececa8b45b3b170f1acec2b644b3b23ad1ccec253c533b096118cecc6b4433b0d3f1f4ecb9b45d3b21ed1b4ecca743ebd269d963089562753b0b5d154ec23743f59329d86b188a763ffe3c9d9a8e8b27617d6349d8f63892762e26389d92fc8a2761006309d945c882761a5a3f1d8fa68bc761b22371d860a89c76176a3b1d84a88ac7614e6331d849988c7617963d1d8be58b4763eaa16349a8ec5cb44a3b0d631c8ec7ffc523b0c07188ec261c423b08c71f0ec34b45c3b16631b0ec798c4c3b0ac31d0ec5d4c543b1e83190ecc764443b17131e0ec200c583b09c71a0ec571c483b0cfd1c0ec7fac503b0c1b180ec5d1c403b25591ff6c348c5fdb16ed1bf6c2d0c4fdb0db91df6c20bc57db0b8519f6c2f2447db3b391ef6ccf245bdb0be91af6c7eb44bdb1e0b1cf6c29a453db1e1518f6c24cc54a121ed86b18fbb649da2eed85f58dbb6180e26ed84638ebb61a5a2aed85968cbb62cc622ed8ba98f3b62e262ced8ae38d3b618363c389276c300471db1f2d1476c358c61db167b1076c341c7edb1ec717b6c2bb46edb171313b6c97e476db080315b6ca2e466db0c1d11b6c28747adb0d2d16b6c798c6adb1ecd12b6c5b1c72db0a1b14b6c7dec62db175510b6c25547cdb0ca1054a4b9b61ac6366d9236899b61a5a3a6d85968a9b61726326d8f31889b6118e3c6d85f58b1b62f36346d85c38c59248db1f2d1c36c301c50db16071836c2fac40db0c1b1fd6c341c5f5b0ac71bd6c2bb44f5b09430f314eeb63c162bad8f808ceb612661e3291d6c5f147b5b1f2d16d6c7b646b5b2d5912d6c240c735b0c1b14d6c79f4603131ad8f96886b63ffe3ead91568bab65ab236ad848189ab618363aad8b838aab615da32ad8f3e8cb52455b17c51e56c7ffc55a92cad84388d2b63d8e24ad85e38e2b617d628ad8f0d8c2b6180e20ad842d8fcb61a5a2f2d8fa68dcb6139a272d97a08ecb61a122b2d84788ccb62d8a232d8f488f4b61a620c489696c2bb46a5b1e7d1296c253c725b24a51496cda94625b1f331096c79cc7c5b08711716c2ed46c5b09511316c3544745b09911cf04a8b61802322d8be2888b63e5a3c2d8fff8b0b610a2342d84ec890b67b52382d96ac8a0b64d52302d8481880b618363fcd858d8bf362e0e37cd856389f3615da3bcd8f3e8af362c3a33cd860e88f36129e3dcd8b0c8b736103235cd8f318973619b239cd8bd08a7364b4231cd8fd48873611423ecd869f8bb363ebe36cd867089b36161a3acd86a08ab36719a32cd90e48acc2459b09330b654f3362e262ccd8bfe8d336138e24cd8ff585e1a719b08011466c32ac619b16ab1066c26ac7e9b093317a6c7ccc6e9b16b313a6c35cc769b0ab315a6c5ec4669b1f0111a6c28847a9b1e3116f04b5362f8a354d8fff89536492a394d8b878a53613b2314d96ac8853618363e4d8ffc8b9362df2364d8afc89936158e3a4d869f8a936135e324d91b2820ba449b17c51e26c7cb4589b1fff1a26c5c74489b086d1c26cb1d4509b2af51826cbfd4409b094f1fc6c33645f1b358d1bc6c92544f1b170f1dc6c2764571b2d5919c6c780c471b0c1b1ec6c7fe45b1b2559069f4d6361002258d86008e6362f8a298d8f968c6363ffe218d97068fa362e1e2e8d84ec8da367b52268d96ac8ea364d522a8d8f018ca361836228d8fce8f2364ab22c8d9ce08d2361432248d840c8e2361a7e288d8faf8c2362f42208d84e08fc36161a2f0d93ca8dc36176a270d84a08ec3614e62b0d8f398cc361842230d84998f4363e662d0d8f198d4361956250d8bb98e4361396290d8f808c4364392210d8fd88f83611820c549706c7ffc6c1b30b51306c34fc741b2b951506c231c641b0ac71106c2fac781b0c1b1606c5e6c681b16071206c2cb4701b094d1406cbd04601b17891006c36447feb080d113a4bfd65f2a17c49bfac258c4feb2c251dfacc09457eb1f3319fac79cc47eb0d8b1efac7d2c5beb08eb1afaca5244beb09e31cfac7b1453eb374918fac5a8c43eb1e6b1f7ac2dac5deb09331b7ac32cc4deb0cab1d7ac2c2c5b492af586388cbd62f8a22f586b18f3d63ffe2cf584238d3d6148e24f58b238e3d617d628f5860d8c3d6143620f58bcd8fdd63d8e2f7585638ddd62f7627758f038edd61a5a2b7585968cdd67832237585c98f5d6129a2d758f318d5d65e822575869f8e5d62f1229758f248c5d62cca21758ffa8f9d63eb22e7584ec8d9d63db226758b878e9d6129e2a75924a8c9d61b22227584b08f1d653c232e0963ac7ffc68eb2fb5123ac7fe470eb0d3f143acfb6460eb3fd5103acae547f6b3de105234bed62f8a37b586b189ed63ffe3bb5905a8aed6108e33b5852388ed62c8e3db585f58b6d6183635b5850d896d62f3639b58f638a6d6158e31b58bdd886d63c0e3eb58b898bad61a5a36b5859689ad615a63ab58ba98aad6783232b58b3188ad62cca3cb5869f8b2d63eb234b584ec892d63db238b58b878a2d6129e30b584b08f492416b17c51f9ac7cb45e6b0d631b9ac7ffc4e6b3fd51d9ac34fc566b3035199ac5c3c466b09d91e9acf6a45a6b26a91a9ac780c4a6b0cfd1c9ac57f4526b1f9d189ac5c4c426b39c11f1ac28645c6b0d911b1ac7b1c4c6b08d91d1ac7d7c546b17a1191ac2fac446b27951e1ac2ed4586b0c071a1ac29cc486b0d2d1c1ac24cc506b1f4d1e2a4c0d615b2203584b08c7527fab0d6317eacfb646fab) (ReplayFast.packedGroup 6 0x1fff19a9c7d7c46a737131ea9c79745aa7173d1aa9c30f44aa726411ca9c34f452a7170f18a9c341c42a717071f29c7c1c5ca70d3f1b29c2b644ca70beb1d29c306c54a70a1b1929c5fe444a7163b1e29c7cec58a70dbb1a29c301c48a71e471c29c7e6c50a715c71829c28ec40a722ad1fc9c824c5f270d2d1bc9c2cb44f271f4d1dc9cf0645727084d19c9ca24c472716651ec9cca4c5b2717131ac9c57344b272f411cc9c34245327168918c9c7d0c43271ff51f49cbd0c5d2708051b49c20bc4d2708431d49c20c455273fc30fd84ca4e3e26229384a68f24e5e822c938bc48d24e3fea24939b018e24e404632e09449c31c461273a1906b14824e2f8a3f1386a48bc4e16922f409b89c5f144e271fff1d89ce04c56270cf91989ca17446270d491e89c2d245a2708651a89cbd044a27179b1c89c7e6c52270bf91889c7fe4422716f91f09c57e45c270beb1b09c306c4c27170f1d09c34fc542709af1909c20bc44270cdb1e09c35ec582708c71a09c206c48272e4311b24e04e4ac628138be28c04e1a92201385a48ff8e2f4a2fe384328df8e5e8227e38bcd8ef8e3f362be3842d8cf8e17d623e3860d8f78e3c362de3866d8d78e1af625e384238e78e118e29e3840d8c78e2e0e21e385e38fb8e3c062ee384818db8e11b226e38f968eb8e3ffe2ae39fb18cb8e15da22e3850e8f38e3cfa2ce3860e8d38e2eaa24e384a78e38e3cc628e392d08c38e1a7e20e39e9285c3a7ec71f2d17b1c358c6ec71fff13b1c21b476c72e4315b1c57f466c7255911b1c5c3c7ac7171316b1c34fc6ac72ff5196a4958e2f8a39638f968a58e1ac631638fff8858e50ba3e6385d28b98e2d4a366396ac8998e4d523a63860d8a98e10363263861d8898e12763c63845d8b18e14f6346384bd8918e2ef638638b838a18e1a8e30638fa38818e158e3fa392418be8e2e3a37a3843689e8e11b23ba397218ae8e2e1e33a39d9188e8e1a7e3da38f028b68e5d4635a38f018968e120639a385ce8a68e10c631a386c98330a43470beb1f51c301c16592ea386008da8e3e5a26a386b18ea8e108e2aa38b238ca8e17d622a3850d8f28e3d8e2ca38f038d28e1a5a24a385968e28e7e4628a385c98c28e10c620a3842e8d5527e470d631791c5c4c6e470cc31391c5d4c10c53b2385918ac8e180233238f9688c8e5a463d2396aa8780a5a4708471a91c311c4a4716471c91c2fac52471feb1891c286c4247179b1f11c5fec5c471e071b11c34b44c470b2d1d11c7d345447084d1911c8f0c44471f131e11c253458472f411a11c3434484717891c11cd80c504732e11811c7d74404717831fe1c35cc5f8708f31be1c24cc4f8716b31de1c7dac5787176b19e1ca5243d4523c386388f70e2f8a2dc38b968d70e3ffe25c38fa18e70e2e9a29c386868c70e1a1221c38b448fb0e5e862ec386dc8db0e100a26c384178eb0e10622ac384218cb0e3f6222c386b98f30e16e62cc384998d30e166624c38bc58e30e195628c385258c30e3bb220c38fd68fd0e18521e3897a1c21c46e871fff13a1c26bc768717d915a1c341466871f3111a1c7ae47a8717b116a1c77246a870d7312a1caf147287093314a1c23c462870bf310a1c26447c870cc506244b90e180236438f968990e4b423a438baa8a90e16aa3243852e8890e3e2a3c43860c8b10e104209409a21c7c5412812443846c8e10e2f8a28438fff8c10e6cfa204398c18fe0e2e1e2f8386028de0e2c0a278384828ee0e135e2b8384178ce0e1a7e238385868f60e3f622d838bd88d60e2fa225838ee88e60e1262298385988c602630717c510c1c7ffc7d073a831741cc5f41a7d3683849989a0e3d1617589d41c337455070bb51941c305445070c0d1e41ce644590709911a41c333470b924838f968e20e3ffe288385768c20e2dda2083977e8fc0e3e262f03853e8dc0e1206270384238ec0e2c8e2b0385f58cc0e143623038bcd8f40e3c0e2d0386968d40e165a25038fa68e40e109a290384a68c40e5e8221038bc48f80e139a2e03941e8d80e10e226038b968e80e12c62a038fff8c80e101a220399708f00e1ae62c0385b98d00e1266240385998e00e19e6280385e58c00e2f96200386558fff63ed62ffd8f758dff62be627fd84788eff63eaa2bfd8fd68cff613c623fd85e88f7f615fa2dfd8fe18d7f61a2a25fd851a8e7f6166a29fd86288c7f6191221fd84928fbf63f8a0d52977ec30046dfb1f2d137ec7ffc75fb3b3d157ec8eb465fb1e03117ec240c79fb094f167ec307469fb0a1d127ec336471fb2f3d147ecadf461fb1f5f107ec5d547efb095517bec96846efb0ca113bec5c3c76fb2c7d054a4adf63ffe337d99de88df62e1e3d7d8fff8b5f66cfa357d9cbe895f6725a0d3e9cbec5f1452fb1fff18bec781442fb082f1f3ec24345cfb08310fd84d9f61ae6267d8bb98e9f612662a7d8f998c9f63c66227d86798f1f63ce639f0963ec5f1468fb0d63123ec7ffc70fb0bfd143ec5c4c60fb37bd103ec34fc7f7b0a0517dec348c10c537bd925289ef66d4a3bbd96568aef63e661ff299dec5f14477b1fff1edec30145b7b16051adec24144b7b09af1cdec20bc537b0d3f18dec2e14437b0bb51f5ec36445d7b08c51b5ec25444d7b0a731d5ec25cc557b0933195ec32cc457b1f6b1e5ec232c597b29490b924d2f63e6224bd8be18e2f6182a28bd8bd88c2f63bea20bd86b98fcf61266092a979ec7ffc6e7b17a1139ec5d545fb93b3d86388acf61ac6333d8fff88cf6108e3d3d86238b4f62c8e353d85f5894f63fd6393d850d8a4f62f36313d8f63884f63fb63e3d8f038b8f62e26363d8696898f6165a3a3d8fa68a8f63d9a323d8ae6888f62ea63c3d97a08b0f61a12343d84c4890f66fba383d96ee8a0f6407a303d84b085c3a407b1fff1feec8d745fbb0d610faf4df763ffe27dd866c8ef7615b22bdd84a78cf762e1e23dd8f3e8f7761152179896eec5f146bbb1fff12eec857473bb1f5f14eec8d7463bb170f10eecc3747dbb094f176ecf4946dbb0d3f136ec281475bb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x299b8b968c66e161a219b9fd58fa6e3f5a2e9b850a8da6e10aa269b8b658ea6e74fa09ca954dc5b0c13c5329b9166833ca4537099304f14f26e13ca1f00964dc7dac693708eb124dc33ac71370933144dc7ccc613716b3104dc29cc7e371733178dc7bcc73e1371b862e82bb24e370c230b894ec6e108a08f0958dcac1413c5331b8f3988c6e2de639f09e8dc78cc5a3709331a8dc29cc4a370d9104a84e46e3e5a291b86b18c46e19b6211b8b6d8f86e3db62e1b85f58d86e1836261b850d8e86e1a0e2a1b8f638c86e148e221b8b638f06e15da2c1b8b318d06e3cc6241b85ce8e06e1846281b86018c06e1b261712900dc21c47fd71fff17f5cb6ac6fd70bf513f5c9a2c77d70db515f5c59d467d71f5f11f5cfeac7bd7206b16f5c95ac6bd71f3312f5c79cc73d716f314f5c354463d7095110f5ce7c47dd73e2d1775c26446dd71e331375c22cc75d708f11575c24cc65d70cb31175c5c2479d70b091675c584469d7080b1275c782c71d70c4b1475c5b2c61d7084b1075c77a47ed70be917b5c8dac6ed7172d13b5c22b476d70a1515b5c79a466d7386b059448dae2e5a3d6b8fd68b5ae3fda356b860a85e524ad708011cb5c5cb452d7173318b5c342c42d709cb1f35c77a45cd70be91b35c89ac4cd71fad1d35cc94454d71fed1935c34842f29226b84008f1ae142a2c6b84b48d1ae2f2a246b866087c0270d717951435c776460d71e750b1c481ae753a172c9fd5c32ac5f5716ab1bd5c26ac4f5709331dd5c7ccc575716b319d5c29cc475716f31ed5c2acc73e12dab8fff8d6ae535625ab9695834fa73570b830f514a6ae415621aa98d5c7fb43f5921ab91a58faae1ae62eab8fb98daae126626ab86598eaae3c662aab86558caae161622ab8ef48f2ae17d22cab84008d2ae2e5a24ab85348e2ae18d228ab8fd68c2ae14521f009055c5cb47e571e5d1795cacac6e5708dd1395c2d747657252b0fd64acae3ffe332b8faf88cae2cea3d2b8b868dc4a5a572acb1a95ca4a44a570cab1c95c24cc52570d7311a54c4ae16520be89095c272c7c5708551715c28546c5716151928498ae10e23a2b84b18a8ae3ce6322b8b79888ae3e963c2b84758b0ae1aa2342b84a8890ae5292382b84f18a0ae1322302b8b51880ae12a63fcb84788bf2e2e1217249be5c79ac4f973a7d06b54ef2e2d260a9895e5c8d2c679708f311e5ce72c7b9716b316e5c574c6b970d8312e5c5dac3d4539cb84b18a72e1ae631cb84798872e12663ecb8b598bb2e3ed636cb8bb589b2e529237329d65c32cc16152acb8b968cb2e469622cb86b98f32e3ee62ccb84798d32e126624cb86598e32e2d6628cb86558c32e3ed620cb85858fd2e2ed62f4b94a48dd2e3bd2274b8b518ed2e3d462b4b854e8ce426697224b0f1948d2e65c23d4b869885ec25a970d731aa5cbbd43ee5254b86598e52e16161de894a5cd9f42f61314b86c485d32429729490b514f92e2e5a2e4b8f358d92e16d6264b84998e92e19662a4b86558c92e161628249125c24cc78970a7304a84b12e2e5a344b84b18912e3c16384b85858a12e1266304b86598812e19563f8b8fb58be2e16d6378b8fd689e2e52923b8b84f18ae2e13061ea299c5c7ccc47171ea31ec5c23ac52912d8b85f9831226b1717c512c5c358c7317171314c5c234c631715c510c5c24b47d1716651745c59142e99368b8522859924d171fff1d45cdd4c5517390b1945c33e44517348b1e45cbacc59170bf90b874d22e3e5a248b8fff8e22e4f66288b942e8c22e4126208b8bcd8fc2e3ff22f0b8b7c8dc2e2bf2270b85f58ec2e1a7e2b0b84d78cc2e105e230b84238f42e118e2d0b8b318d42e46ca250b85ce8780a721717c51485c7ffc621733b31085c9ecc7c1737b31705c5e946c1720931305c5e6c74171f9b1505c216c64170beb1105c306c78171e1b1605c336c68170c071205c211c701708c71405c206c601717071005c2f1c7fe71e0317f9c240c6fe70cfd13f9cd9cc77e70d3f15f9c2c3467e73e7311f9c5c3c7be708d916f9c30046be71f2d12f9c7ffc73e73cf314f9c2bb463e71e7d10f9c58747de723731779c253c6de716191379c206475e721c91579c228465e738cd1179c350412813cf386b18b3ce3ffe34f393ca893ce2bfa38f385398a3ce2e2630f38499883ce176a3f7386c88bdce3f26377385e589dce2f963b738b168adce3eaa33738fa6824d246e70c011eb9c7cb45ae7161d1ab9c58644ae708191cb9c7ea452e708a118b9c250442e70d4115984f9ce15b22e73866e899ca6ce7269d0f96499ce3e5a3a7386b18a9ce3ffe32738586889ce68e63c738b898b1ce2bfa2d2c9a39c7cb448e71fff1c39c7c4c50e72ff51839c29f440e7094f1fd9c2bb45f67171d1bfa4dece4886285c93d9c5f147767086515d9c2e9450b933b38fff88ece3cba3db394198b6ce5d6635b398d985c3a4b671f2d1cd9c20f4536715dd05764c6ce3ffe21b39d998face55a60d3e9759c5f146d6728811359c276475670d071559c5c1c65670beb1159c306c79670dbb1659c301c69671f9b1259c571c716720931459c34b461670b2d1059cf0647e6728930b324bcce17d6179a9b99c278c4e671ec30b514ecce3e5a2b338fff8ccce167a2333841e8f4ce2bba2d338b878d4ce15da2533856c8e4ce1a0e29338b838c4ce17d62133860d8f8ce180e2e338fcd8d8ce4126263386968e8ce3e9a2a3385da8c8ce1b22223384a88f0ce70ba2c338f398d0ce142a24338b0a8e0ce3e6632509419c5f1460671fff1019c5e947fa73dd317e9c34fc6fa70b3d13e9c781477a7170f15e9c20bc67a70ad911e9cd9f47cf93dd38be28b74e3ffe35d395698974e2e1e39d394408a74e180a31d386838874e135e3ed385868bb4e17d636d3860389b4e1a5a3ad38fa68d2f255a70ad915414cb4e3c661f009169c58c42f613cd3861487eb259a71feb0fe34d34e2fb624d385ed8fd4a71a70beb1469c7fac61a715db1069c7f6c7ea70d1904cc4bd4e17d60d069ba9c31c44ea717c51da9c358c56a7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff178bc5f7c6e2f0c3f138bc78fc762f0d67158bc355c662f0b57118bc31dc7a2f08ef168bc7c7c6a2f285d128bc253c722f0db5148bc59d4622f1fb5108bc33647c2f1f5f170bcc99c6c2f3c17130bc7914742f082f150bc3584642f367d110bc57e47cf93c178fff8b05e1ac234179fd58905e4736381790e48a05e1a7e30179ff38805e17d635e69ff3c7cb45fcf0d631bf3c336c4fcf08471df3c231c57cf081919f3c300c47cf16631ef3c7e745bcf0b531e664d79e1ac625e786838e79e3d8e29e78b898c79e5dce21e7840c8fb9e69ce391a9773c7cb46dcf34e71373c2bb475cf0c5d1573c57f465cf0d911173ce84479cf0c151673c7d3470b934e786388939e2e5a38e786b18a39e2dda30e78fd68839e142a3f679ab38bd9e16a63767846989d9e2cc63b6786638ad9e158e33678ff588d9e18363d678bfd8b59e2c0e2a669ab3c31c44acf0c031cb3c364452cf0c4718b3c591c42cf385d1f33c7fac5ccf0a1b1b33c7d344ccf17fb1d33c781c54cf314b0f164c99e1ac622678fff8f19e10a62c6786b08d19e7f56246791cd8e19e43922867869f8c19e794e206785f58fe9e3bd62fa786c88de9e12a227a785398ee9e12662ba78f198ce9e1b6623a79ad38f69e10322da79f53858626b4f1f2d12d3c7b6c734f391b14d3c286c634f0c1d10d3c5b1c3cc53ea784008ba9e180236a78fd489a9e11423aa784a08aa9e1a8232a78f8088a9e2c2a33e09e53c261c594f08c7139c4d29e2f8a24a78fff8e29e148a28a786a28c29e128a20a796c38fc9e2e3a2f2791c38dc9e484e272785be8ec9e2fbe2b27861f8cc9e3c7e232786b38f49e16ce2d2786ab8d49e16ae2527863b8e49e11de29278f8f8c49e105e2127942e8f89e1b6a2e278b3a8d89e11b226278faf8e89e1b222a278b968c89e2bf2222786b08f09e12a22c279b3e8d09e7f5638c69213c3004704f0c711413c7ffc604f3bc71013c5f847f8f081117e3c2d9c6f8f0d9913e3c29d44ed13bc78b968af1e3ffe33c79aa388f1e2fbe3dc7861f8b71e3c7e35c786b38971e1aae39c785ab8a71e18ee31c784778871e3e3e3ec784178bb1e50ba36c786da89b1e2cea3ac7846c8ab1e3ebe32c78afc88b1e1ac23cc79b3e8b31e7f5634c786c88931e12a238c791cd8a31e3f5a30c785398831e2ce63f478ef68bd1e13da3747849989d1e16663b478bc58ad1e14963347851c88d1e3bb23d478f988b51e141a17b09aa3c30044a8f1f2d1ca3c2144528f0a7518a3c9aa4428f2d591f23c240c5c8f3e411b23c20644c8f16191d23c306c548f08471923c311c448f0a811e23c3604588f0a5d1a23c7e74488f0b1b1c23c5dec508f0beb1823c7fac408f0ce11fc3cdc845f0f15db1bc3c7f6c4f0f09551dc3c2cb4570f0d1919c3c27541b3123878bff8f61e3ffe398696c3c5ffc6b0f1fff12c3cfdec730f0ae714c3c5b9c630f0ad710c3c5b5c7d0f0b771743c7bbc6d0f099f1343c2cfc750f083f1543c58bc650f0b7d104348a1e1ae63c8784798b21e126634878b598921e195638878fb58a21e2ed6308790e48852a410f0c011f83c57e45e0f26071b83c300c4e0f08471d83c311c560f0a471983c2fac460f1feb1e83c306c5a0f1deb1a83c576c4a0f1fdb1c83c5b6c520f08191883c5864420f08a11f03c25045c0f16c11b03c34641b31260786b18e81e2ffe2a07867e8c81e7df6220785f58f01e3bd62c07841d8d01e1a7624078f638e01e17b228078b898c01e16a62007846c8ffee73f62ffb91fd8dfee2c3227fb9f448efee18ea2bfb856f8cfee1ac225fa91fdc5ffc7bf717a116fdc96846bf70adf12fdc2834529539fb8bff8a7ee2c6231fb8f98887ee16f20bae9f7dc30045df708511b7dc346c4df70cdb1d7dc5f6c55f70847197dc206445f716191e7dc240c59f71fa91a7dc228449f717a11c7dc36d451f70c75151d4c3ee550620fb9fd5887227ef70c0117bdc31c46ef71fff13bdc95ec76f717e115bdc204466f70b6711bdc2df47af70a7516bdc36646af73b6911d6495ee3ffe397b966d8a5ee2fbe317b861f885ee3c7e3e7b86b38b9ee1aae367b85ab899ee18ee3a7b84778a9ee3e3e327b8417889ee50ba3c7b86da8b1ee2cea347b8fda891ee3ebe387b86008a1ee3e5a307b86b1881ee3ffe3fbb86b08beee2bf237bb850689eee46763bbb8f3e8aeee3ffa33bb857688eee1a0e3dbb85838b6ee2e0e35bb85f5896ee3fd639bb860d8a6ee19b631bb854d886ee3cb63ebb8ba38baee184e36bb8fcd89aee2b8e3abb840c8aaee2c3232bb97a088aee2e263cbb8fd48b2ee114234bb8ae6892ee2da638bb85618a2ee462230bb8511882ee135e3f3b8f988bcee2f62373b86b989cee6cfa3b3b84998acee184a333b8f25829e246770c011e9dc21445a77203b1a9dc2fac4a770d1b1c9dc336c527717db189dc211c427708191f1dc58645c770c031b1dc7ea44c7708a11d1dc33f454770ce1191dc5b0444770d991e1dc7864587708d91a1dc3644487709511c1dc356450770a73181dc24cc3d15203b86b18ff6e3ffe2fdb8bcd8df6e107627db869d8ef6e3d8e2bdb97a08cf6e17b223db8b898f76e2b9a2ddb976d8d76e16a625db846c8e76e6cfa29db8bd88c76e2c6221db8f988fb6e16f209ae976dc300c6db70c47136dc591c75b71feb156dc286c65b717fb116dc781c79b7174d0f164b36e180234db8f968936e1ac638db84288a36e16fa30db853a8836e7d123f5b91d68bd6e5ab2375b9f2089d6e2c323b5b84238ad6e2c8e335b860d88d6e15023d5b86c08b56e17d6355b850d8956e1636395b84bd8a56e2ef6315b8b838856e19c23e5b8f638b96e3c0e365b85768996e2e263a5b86968a96e3bca325b8f668e11244b71fdb1e2dc7fac15b52c5b8b968d16e3ff2245b85868e16e5336285b9be58c16e5936205b862a8fe6e17da33c297cdc571c6f370c1b040d49e6e182a3b9b8bfa8215257371edb19cdc286c2d8d239b85068f66e182a3c8296cdc2fe44035359b8b318966e2c4623649ccdc306c2b8d) (ReplayFast.packedGroup 6 0x361f84288987e2d2a3a1f9e578a87e475e321f840c8887e11423c1f95f78b07e17d6341f868d8907e2c76381f865d8a07e180e301f84238807e165a3fef93cc8bfbe1b1237ef8ba289fbe2d723bef8f608338257df0c0119f7c31c447df17c51ef7c77ac5bdf179b1af7c33ec4bdf09411cf7c5b0453df1ec118f7c370443df3a6f1f77c33645ddf16cf1b77c25144ddf0b7d1d77c9e6455df09091977c311c45df16471e77c7fac59df0a1b1a77c27ec49df1e071c77c2f5451df0d2d1877c273411a920ef850d8fdbe3c0e0d2c97b7c5b3c6edf080113b7c7ba476df0b7915b7c58c466df17b111b7c35cc7adf177316b7c24cc6adf1f3312b7c78cc72df1f6b14b7c7d2c62df1f0110b7ca5247cdf0a911737c5c946cdf16c514f0499be16f21ee89d37c31c454df08351937c2ed444df269b1e37cfeac58df08d51a37cc6dc48df1dff1c37c9c6450df30111837c331c40df0ac71fd7c7fac5f5f0c1b1bd7c78ec4f5f09fb1dd7c5ae4575f1dd519d7c362458d123af86008f6be18e22daf856d8d6be2db625af8ff58e6be183629af8f4d8c6be3c7621af855d8fabe2c0e2eaf85238dabe165a26af93cc8eabe1b122aaf8ba28cabe2d7222af8f60828c2795f16191657c5b6c695f1edb1257c306c715f0a1b1457c291c615f16c71057c9e647e5f27191797c5b3c6e5f0cd91397c2ed4765f269b1597cfeac636d332f8bd088cbe2c323d2f8b6d8b4be13b6352f860d894be3c36392f8b038a4be148e312f847d884be165a3e2f84818b8be3daa362f8baa898be1ac21dde9d17c5ffc545f1fff1917cd29c445f3b371e17c31fc585f1e7f1a17c2b9c485f16e71c17c2b5c505f16d71817c2ddc405f1eef1fe7c267c5f9f0b3f1be7c20fc4f9f174f1de7c3364579f2c4f19e7c2b7c479f2bf71ee7c358c5b9f224f1ae7c25f44b9f17931ce7ca53c539f17ff18e7c2ed4439f269b1f67cfeac5d9f2acf1b67c2fac4d9f08c71d67c798c77ed2acf86008cb3e3e5a22cf8bff8f33e3bd62ccf86838d33e636e24cf86bf8e33e3cc628cf86638c33e158e20cf8b638fd3e3fd62f4f860d8dd3e1436274f85438ed3e148e2b4f8f6d8cd3e1806234f840c8f53e11422d4f8fce8d53e1282254f85768e53e1b820b1c94a7c5ffc629f161910a7c7b6c7c9f3e891727c286c6c9f0db51327c5b1c749f1e631527c9a6c649f3fab1dfb4893e4bee3c4f8b3e89e3a589f0c751a27cbfc46e6d244f8f968e13e3d8e284f8ae38c13e17d6204f860d8fe3e108e2f8f8b838de3e43121e0293c7c7cb4771f0d6315c7c5ffc671f0bb511c7c9a6c7b1f3fab16c7cbfdc6b1f3c8f12c7c5c4c731f1ec714c7c571c631f0beb10c7c306c7d1f0cdb1747c231c6d1f17071347cc6dc751f08191547c2bb4651f0d7f1147c31742cc53c8f8f968b23e1ac6348f8bff8923e761e388f8afe8a23e16a6308f85768823e1a0e3f0f98db8bc3e17d6370f86bf89c3e118e16629d87c2004561f0c011987c5ffc461f31b71e87cd9f45a1f0d7f1a87ce46c4a1f08191c87c2284521f240f1887c598c421f08c71f07c2fac5c1f1deb1b07ce8444c1f09411d07c7d34541f0d411907c3644441f09511e07ce174581f0a731a07c58545759240f8bff8e03e1446280f85d78c03e141a200f8b7c8ce827fef16e5062a4bfde2ffe37f78b0c89fde6b4e3bf798db835fa57ef17ff19fbc5e8447ef16191efbcfa245bef0c751afbc358415bd25f78bff8e7de7e6e29f7856f8c7de1ac221f786b18fbde176a2ef7934d8dbde7f5626f7987b8ebde18062af784238cbde148e22f785f58f3de18362cf78ef58d3de3d8e24f78b6d8e3de2e2628f7963b8586261ef0d63107bc5ffc7eef31b717bbc35fc6eef367d13bbcb5dc76ef171315bbc2d4c66ef267711bbc598c7aef2b9b0b0c4b5de2ffe35778f63895de2b8e397785f58a5de183631778463885de4ab23e778f318b9de16863677910b858ba4cef0d631d3bc2d4c54ef1663193bc231c44ef0beb1e3bc77ac58ef0d631a3bc5ffc48ef3fab1c3bcc6dc50ef0d7f183bcf6dc40ef08191fdbc5b6c5f6f1edb1bdbc306c4f6f0a1b1ddbc291c576f16c719dbc300c476f0b530b314f6de1b222db784a88d6de14e625b784998e6de3c6629b786d98fa9a636f21c9162d486de18023eb798808bade7d1236b7848189ade10323ab78b0c8aade108e32b7862388ade11423cb785f58b2de3fd634b784a0892de19f638b784fd8a2de2d8230b786e0882de11aa0bd49f9bc31d45e6f31011b9bcfa244e6f25a10b0c4ecde18022b3786388ccde3e5a23378fff8f4de72ae2d378fc08d4de3dc225378bf08e4de182229378b138c4de1a4e21378bd38f8de14ce2e3785b38d8de11ce26378af38e8de19022a378b788c8de194e2237853a8f0de19b22c3793548d0de5ab224379c4b8e0de72d22837840c8c0de2c322037860d8ff5e2f422fd784cd8df5e187627d7849d8ef5e2ef62bd78b838cf5e1a8e23d7986b8f75e12062dd786238d75e6b7225d78ff58e75e164629d7855d8c75e13f621d78ba28fb5e17aa2ed785728db5e3fea26d7926b8eb5e12ce2ad798d28cb5e146222d785768f35e3e862cd78b5c8d35e11d217d8926bc9a6c71af0bb5146bc3054172930d78f968835e2cfa3f578f6a8bd5e15da3757852e89d5e3f3a3b5784aa8ad5e6e42335784b388d5e1a5a3d578fa68b55e1b22355785da8955e182a385c9cabc300452af0c7118abc7cb442af08511f2bc825c5caf0a751b2bc9aa44caf2d591d2bc206454af1619192bc306c44af38491e2bc228458af0b1b1a2bc24ec48af17071c2bc351c50af0ac7182bc2b4440af1ed11fcbc2a045f2f0af11bcbc33844f2f38971dcbcaf24572f0d6319cbc2144472f08471ecbc311c5b2f16471acbc2fac4b2f1feb1ccbc286c532f0cfb18cbc7b1c432f089b1f4bc2aec5d2f1e071b4bc5c4c4d2f08911d4bc5d14552f0d2d194bc7b34452f17531e4bc5ae4592f08d51a4bc598c492f31a50fa14e25e2c9a289784be8c25e41320b2c904bc5f147e2f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47c196ac9ef06f8825bc1860d9af062ef64bc18b839cf0615da53c18b8e98f06ed8243c1a7609f7062f425dc1850c9b70611d24dc1852e9d706134e55c185aa997063df245c184b39e7063c1a59c19b249a7063cc249c186309c7067fa21f00a8e0c5cb4c3833fab20e0c9a6cfd830bb52f60c7eb4dd8321c91ffb53b0611b266c0bb60c785cad8335b9183c59b063ff246c186869eb0646965ac18b969ab061ae64ac185b99cb062ee652c1849998b06166642c18f999f30619565cc185259b306424a4cc18fd69d306460a54c18bc1993062d4e44c18418824e2f18308d9139756306180268c18638923063e5a70c18fff9430616a260c18b68903063da27f41851397d06162e6f418bcb93d0614ae774185ab95d0611ae67418aeb91d06186e7b41851b96d0615e26b41853a92d067d1273419c4b94d065ab26341860d90d062e767d418bbd975062e0e6d4186a393506158e7541a22095506f88265418576915062e3a7941840696506a28269418f1b925063cc671418f9c8330aa283172d30a0c7fe48283234b3f20c35ccbc8308f33720c24cc9c8316b33b20c32acac831f6b3320c5dac8c831fad3d20ca524b48317833520c328c94830ac33920c5f0ca4830b7904cb589062e2642419c748780af8831f2d2e20c22a4d883161d2620c2aa4e88317452a20c240cc8832b69055d511063e5a78418bd0961061ac26841850c9210612ae70418baa9410616aa6041868e8a19280831fff3fc0d0a04bf0317df37c0c30fc9f031e3f3bc0c24fcaf030d6733c0c355c8f030c773dc0c23bcb7031f1f35c0ca17497030db539c0c59d4a7031f5f31c0c236487030d613cc05f6063e5a5d8186b19b6063cc64d818b319d6062f265581848e996062e264581861182bb2f3031fff2cc0cd9f4d3033fab24c0c8e6ce303272f28c0c34fcc303172d20c0c7cb4fd031fff2f40c2834dd0324d72740c57b4ed031fad2b40c5c74cd03200f2340c26bcf503234b2d40c57e4d503082f2540c2aa4e503359b2940c2bb4c5032f53046350a0618027c818f96972061ac66c8184289320614ea74819c4b952065bfe64819f20912067b7278819040962067f0268819354922067b5270819c249420616fa60818b3e9020618367f018f0197c0614326f019ce093c0615da7701858d95c0616b667018b9d91c064ab27b018bd096c0613826b018afe92c06173a7301867094c062f5263018b8990c063e427d01869c974063d8e6d01928c9340616f2750185f5954062f1265018603914061a5a79018fa69640611b26901b90092406fc027101846f944063cce6101858f904063f6e5c00bf00da804bc037a013700d98049c035c013b00c2abcac03480105af598063f7e4601a400836baf40316172d00d20043d4d6a018bfb9280690020cb6b900c7a5ca40316373100c795c840316f93e00c343469795c01bc009b0062ede4c0185ef9d0063c9e54018ffc990061a1a440186c88f1d2f00350012c00c247cd00308af2400c7fe4e0030b0d1a5e540067ffe60019dff900065ffe0cfe9fffc57fc5fff1ff91bffc2c344fff367d11a54effe4e5e2bff8b378cffe6cfa23ff84068f7fe2df2234a96ffc7cb46bff0d6312ffc340c73ff0a8314ffc5a0c63ff081710ffc20dc7dff15f7177fc287c6dff1e5f137fc36fc75ff1f7f157fc25b465ff0813117fcd3fc79ff17a1167fcc3fc4c5d34ff9a9f893fe11b238ff953f8a3fe3bbe30ff9dc4883fe17d63f7f8ef58bdfe2f36377f85c389dfe50923b7f850c8adfe4afe337f8bbd88dfe18363d7f8b038b5fe148e357f9f3f8780a4aff0c011cbfc2d5452ff175518bfc368442ff0be504a04f9fe18e22e7f86968d9fe165a267f86c48e9fe6bf20908953fcb4fc64ff2799113fc240c78ff16cf163fc5ef468ff23df123fc2fac70ff1deb143fc5d6c60ff0d3b103fceefc7f7f0a1917dfc7b6c6f7f0a1b13dfc5b1c597d3bbf86008aefe18e233bf8fd488efe697e3dbf84a08b6fe1a8235bf8654896fe2e5e39bf8afc8a6fe557e31bf86c4886fe165a3ebf8b038bafe183636bf856389afe4e323abf85868bdba557f1745195fc2aec457f1feb1e5fc331c597f272f138c4d2fe3ed224bf85378e2fe2df228bf85068c2fe3e6220bf8bd88fcfe1ae62f3f85b98dcfe1266273f85998ecfe3c662b3f86d98ccfe19e6233f85458f4fe520a1698969fc9cbc7731353f8600894fe2fd2393f84e08a4fe6cbe313f8eef884fe11b23e3f91ef8b8fe17d6363f869d898fe1af23a3f85378a8fe2df2323f8506888fe3e623c3f8bd88b0fe1ae6343f8479890fe1266383f8b598a0fe1956303f8fb5880fe2ed63fdf93ef8bf7e773237df8be18c21a4fbf27991defc240c57bf16cf19efc5ef46bbd23df84238f77e4f322ddf9faf85b3a6bbf080112efc300473bf3f5f14efc2fac63bf1deb10efc34ec7dbf0941176fc35e46dbf0c21136fc29bc75bf16f9156fc283465bf1f31116fc5ec479bf0d73166fc2dcc69bf0933126fc2ccc71bf1e33146fc2a2c61bf1f01106fc78442d313f5f84638bd7e4e32375f8ffc89d7e161a3b5f91a58ad7e1ae6335f85b988d7e2ee63d5f84998b57e1666355f8f998957e3c66395f86798a57e3ed6315f8af98857e15163e5f8fa58b97e6d922cbc9b2fc31c44cbf25a11d2fc5d8454bf29a1192fc77ac44bf17eb1e2fc2fac58bf1feb1a2fc35ec48bf0c071c2fc211c50bf1e7b182fc34b440bf0b2d1fcfc240c5f3f0d891bcfc7b544f3f09091dcfc2554573f09cd054a4ce7e18e2239f8f968f67e1ac62d9f8bff8d67e3ffe259f9d178e67e1a06299f86418c67e1506219f8b418fa7e102e2e9f850b8da7e106e269f851b8ea7e2bee2a9f850f8ca7e3cbe229f86df8f27e3efe2c9f8ef18d27e12fe249f849f8e27e14ea289f99978c27e7c3e209f8eef8fc7e423e2f1f92d08dc7e3ec2271f8ef58ec7e17d62b1f8b4d8cc7e2c76231f865d8f47e180e2d1f84238d47e165a251f93cc8e47e1b12291f8ba28c47e146216b8908fca1242c313e1f86008b87e18e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e013f68c799cb8015ed1903582152dda31f2d2768c5e84eda378d12b68d2344cda31f9d2368c2584a5a17ad18fff96b461ace6ad186ab92b4650ba72d18b3a87d7aa5a31fff3168d3d4485a30a753e68cf6e4b9a33e893668c306c99a30a193a68c206ca9a3177b3268d178489a30d6105875e34612c258d1844b9a346b182339ea468c7ffce1a367512868c359cc1a30d572068ca174fea316752fa8c7d7cdea30b6127a8c5c3ceea3339f2ba8c772480816751853a91d4641021e02bda8c5ffcb6a31fff35a8c31fc96a31e7f39a8c2b9ca6a316e731a8c2b5c86a316d73ea8c2ddcbaa31eef36a8c267c9aa30b3f3aa8c20fcaaa36a1132a8cce7c8aa317ff3ca8c323cb2a30ad934a8d5c4492a3084738a8c311ca2a30a4730a8c2fac82a31feb3f28c306cbca31deb3728c5e6c9ca315db3b28c7b1caca31fdb3328c5dec8ca30ac73d28d7c44b4a30d7f3528c5fe494a342513928c5e84a4a30b613128d178415bd425184389f14618e25c518be29b14612c64c5186b19d1462ffe5451b748991462e2644518b299e146bd22585185229a146128a485185be9c1462c5e50518484981462f124051b2c89fe4652525f9186559be462d564f918f559de46126657918f9999e461966479186b99ee4618965b9185a59ae462de64b9184759ce4610965391847898e465292439184f19f6463ba25d918b929b64617064d918f589d6462c72559185dc87762cb230c0122c8c3464f3230d912cc8c3664d3230a1124c8c5c44e3230a5128c8c2504c3231e7320c8c308470657e918b9082502bd2317ff35485ba462f8a4e918bff96a42ed2317c52b48c358ccd2317ff2348c57f4f52317132d48c3514d5233d250ba752a4619ba72918be294a462e5a62918bff90a46725a7c918ba797246148a6c918b1793246176a74919fd59524679a64410b248c300489231f2d3c48c5ed4b1231dcd3448ce8449123085d3848c26d4a1230b913048c3464812309413f88c5c441b315f1186b19bc463cc64f118b319dc462f26271aab88c5cb4ce2317ff2388c2584f62366112d88d4044d6230db52588cfeace6231fad2988c81acc6237e112188d1044fa230d7f2e88de444da23174f2688c2fe4ea23256b2a88c7cccca231e732288c5bcc7c5979118be2964461ac6691186a29244616fa71118601944462bfa611192ac9044673361712bf08c5f14bc2317ff3708c7f249c230c293b08c5d3cac230a450b17598462ffe4611856f9e84618ea6010ad08c571c2e256a118bff9284683c2721186479484615b2621184b0908462ffe7c11a7f097046a0226c1186da9304618ea7411856f950467f566411903588e6a882317f93c08c95acb0230be93408c7ccc90231e0b3808cceb4663550118bff98046be42401193cc9ff861afe5fe18ba79bf862ff23d24a7f0c3004efc317ff2bf0c211ccfc30c4723f0c291cf7c30beb2df0c7facd7c30c1b25f0c77ace7c30d0729f0c7b1cc7c30d5b21f0c5decfbc30ac72ef0df604dbc30d7f26f0de784ebc309c12af0d1784cbc3272f056f5178618ea49e0bcf0c5f14b3c30ba934f0c29141b5149e186009c7862eaa51e185aa9878617ca3442a0f0c7cb4fdc317ff2f70c2364ddc36e212770df384edc30d7f2b70c9cbccdc30adf2370c31d4f5c32ff12d70cfa24d5c37e212570c9684e5c30a192970c5decc5c31f9d105450b8613820a18be70c7cb4b9c317ff3670de28499c30db53a70c31d4a9c30adf3270db18489c3086d3c70ce46cb1c308d93470cd9f491c36f613870c598ca1c308c73070c2b1c81c30beb3fb0c306cbec30a473bb05bd862ffe4f618b118a03aeec31deb2bb0c341ccec31e8723b0c7b1cf6c37d812db0d2d84d6c32d69066352d86180273618be294d861ac663619b3e90d86c2c27d61850c9758613826d6184a09358619427561acb0955862bfa65618b89915861a8a79618f2285ea2b2c30d6334b0c300c92c3165d38b0c214ca2c3240f0b89585861002416186009f9863e5a5e6186b19b98619d24e618fce9d98618ba566184a0999861806466186a09e9861b225a6184299a98612a24a619d089c98614e652618fa698986126642619c2e9f1863c665c618b0a87c02d8c30c012630c5cb4e8c31f2d2a30c5ffcc8c34ea12230c231cf0c30ac72c30c5b1cd0c30beb2430c306ce0c30a1b2830c77acc0c3083b2030c34ecff430d072fd0c291cdf431edb27d0c2bb4ef4316ed2bd0c22a4cf43161d23d0c2aa4f74316a92dd0c5d3cd7430c0325d0c2f64e743094129d0c3364c7430cfd21d0cfeacfb431fad2ed0de684db430a1926d0c7ea4eb431f692ad0c2ebccb430d9122d0c2314bd4179a18600966862ffe69a18bf4926863e4271a184bc94686175e61a186c890686118a7ea185b497a862eb26ea1941d825429d431f2d3b50c358cad4317ff3350c798c8d4316633d50c5e4cb543091d3550c2bb495430d073950c5c1ca5430beb3150c306c854308473e50c571cb94317133650c903c99430b533a50cd9f4a9430c033250c336489430b7d0ba75e2863e5a58a1a4909a286be4248a185769c2861a0e50a18b839828617d640a1860d9fc862b8e7520af90c7cb4de430d632790dac84ee431e632b90c598cce4317932390c2e74f6430c23312056c8671d21712b590c358c964308c73990c2b1ca6430beb3190c306c86431ec73e90c291cba4309033690c780c9a43085310d85d4861ac65521842399486118e452184819e4863c0659218b319a48610a62050a490c7cb4e243161d2890c2474c24309032090cfed43cc57e2192d0978864afe39c0b710c5e849c4317ff3b10cb7dcac431f2d3310c5ffc8c432ff13d10cfa24b4430a193510c358494430adf3910c95fca4430d7b3110c5dec84430beb3e10c306cb8430d073610c291c57914c2184009d08618e254218f96990863ffe4421ac609e086808258218f709a0862c4e482186939c0862f4e502185339808616ce402184739ff062bce5fc1860b9bf06142e4fc18b789df0614ea57c19f4499f06712e) (ReplayFast.packedGroup 6 0x42c98f639f326104e5cc984a39b32617f64cc9b46485c4ae9933fab2a64c9a6cc99324d72264c3054f1931fad2c64c57b410a968c98638923262f8a70c9864694326184660c9863190326f29216d2bfa4c77f4be931e0337a4cdc849e9308473ba4c291cae930beb33a4c306c8e93179b3da4c7b1cb6930bfb35a4d062492914b498be29cd2612fa534986a298d263c8a434984819f5262f525d4996b48311ada930c7126a4c5f14ea930c8d2aa4c308cca930c6322a4ce844f2930cc32ca4c5734d2931645048452526cd120c8cb8a4c5cb4a293096330a4c36b482930bad3f24c22f4bc930cbd3724c2af49c9316bd3b24c5b8cac931ee73324c7b5c8c9347893d24c2a3cb4932ff13524d9124949317a13924c9684a49316df3124c236484930bb53e24c3644b89309513624c29cc989309333a24c5f2ca8930c150f1a5912618024449850c9e1262c3258498fd49a12619d2484984749c1263b92504984a0981262f5e40498f949fe2611b25f8984629be263e9e4f8984ac9de26113257898f4599e2612660c8aa3c4c2b64f71309612dc4daa24d71316df25c4c5c34e7130cff29c4c5fe4c713234b21c4c35ccfb1317732ec4c24ccdb131f3326c4c78cceb130cf32ac4c7a2ccb131e7322c4c2004f31308712cc4c3644d3130d5924c4c2944e3130b5928c4c31a4c31316c513785062618e27e898be297a261ac66e89862993a26168a7689849695a26139a0908b344c358c8d1317133d44c7b34b5130c231d085aa2617f227fea544c31c4e513172d2944c7cb4c51309632144c358cf9131fff2e44ded44d91351092644d8fc4e9130cbd2a44c5af4c91315e72244c575cf1130c3f2c44d9d44d1130a752444c57f4e1130b9d2844c5e74c1131f9d2044ce25cfe132d592f84c8204de1317132784c306cee1309032b84c7b1cce1325192384c2364f6130d912d84c5cecd613177b2584c2face6130c072984c34b4c6130b2d2184c7d34fa130a492e84c7b54da131f792684c2554ea1317af2a84c5b7cca1308c52284c2ed4f2130c152c84c2d64d2130d352484c2e2ce21316b306155442610e261098638904263e5a7e0984b1978261ac66e098fff938263d1a760984c69582611ce6609846b918262fbe7a09b3a89682614ea6a09867e928262bfa720985ce948262f3a62098fce90826be427c099c4b970265ab26c099040930262e2674098fdf95026183664098481910263d8e7809928c960261b2268098b9d920262ef6700985f594026180e6009869690026165a7ff1852497fc63daa6ff18fbc93fc612aa77f186d795fc63fea67f1846f91fc62f867bf185da96fc6182a6bf1869a92fc62dea73f1841594fc63e660b2ab1f8c300487e30c713ef8c5cb4bbe31fff36f8d13c49be31ee13af8c5f84abe3081132f8c30448be316273cf8c349cb3e317a734f8c299c93e30b6738f8c305ca3e30c8130f8c29d483e35f213f78cb564bde31e173778c306c9de30b5b3b78dd3c4ade309e93378c2b648de317f93d78c2584b5e36cf13578c2ed495e30cdd3978cfeaca5e344113178c7eb485e330e93e78c7f24b9e323050b535b3c612ce4cf19e928c192e9e31f272a78cce7cc9e31dc92610513c6996278f1b878963c6162e68f18bcb923c6186e4930b878c7cb4a1e34f713078c5e8481e309613fb8d40c4bee3675137b8c7e74a5a14f7184009ddc62e5a57718fff99dc6cf624771856c9edc6cae25b718fa49adc611924b7186649cdc618ee5371853a98dc6cea24371af909f5c619fa5d718bfb9b5c62ff24d7186c89d5c61ab255719122857a2cae31f2d22b8c358cf2e31fff2cb8db1c4d2e3493124b8c7f9ce2e31fd728b8c78fcc2e30a7520b8d9d44fce35f212f38ce25cdce32d592738c8204ece315fd2b38c5e74cce315ff2338c306cf4e309032d38c5c4cd4e3177b2538c7b1ce4e30beb2938c301cc4e30b2d2138c7b54f8e309552e38cea0c2bbd6c718438931c612c674718fff951c63e0a64718642911c611de7871860f961c614ea6871b3a8921c6be4270719040941c619fa6071848f901c64f327fb18bfc97ec6109e6fb186c893ec66a4a77b185ac95ec63e660d8ab3d8c31c48f631f2d3dd8c358cb763503135d8c29d49763675139d8d7c84a763389731d8cb564876320813ed8c57f4bb630b9d36d8c5e749b631f9d3ad8c306cab63090332d8c9e648b6317133cd8c5cecb363177b34d8c236493631ec738d8c9464a3630beb30d8c5e2483630c073f58c34b4bd630b2d3758c7d349d630a493b58c7b54ad631f793358c25548d6372013d58d8ac4b5634ab13558c369cb8014ab1a4989cac63fce52b19fff8577ac56308012158c5cb4f9631f492e58c24dcd9634c2119cf532c6100274b18638952c62e5a64b18f96912c61ac678b18fff962c61aca68b185b2922c62eca70b1852b942c63e3e60b1b3a8902c614ea7f31867e97cc62bfa6f3185ce93cc63f3a7731af9095cc6712e673196ac91cc62e267b3185af96cc618366b318f6392cc64a32733186c894cc62e76633185f590cc6180e7d318696974c63e9a6d318524934c6166a75318fbc954c6105665318557914c63fea79318f99964c62f866931859585bd292630c013898c31c4a2631fff3098dbb44826374313f18c2d44bc6316d13718c7b449c630a273b18c2d5cac630a753318d7c848c632d593d18c78dcb4630c1b3518c5cec94631ff528a05c8c6108e52318b23988c617d64231850d9f0c63d8e5c318f039b0c62e264c318f66834b2e8631fff2a18d80c4c8630d672218c355cf063285d2c18deb44d0630db52418d40c4e0630ad92a08540c63ffe4f50b018c31c480631f2d3fe8c358cbfa30a7537e8d9d449fa33db93be8c8204afa35f2133e8ce25c8fa315fd3de8c2e74b7a3179d35e8c7e7497a30c1b39e8c240ca7a3279931e8c5c4c87a3173b3ee8c5decbba308d936e8c7b1c9ba325193ae8c2facaba3178932e8c301c8ba30d2d3ce8c2cb4b3a31f4d34e8c292493a31ed538e8c7de4a3a3095530e8dc80483a3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60d98f059036616167f59849997d6619666f59867993d663ee677598bd895d663f62675986989f4a28eb317c53dacc5cb4b6b3096335acd696496b30b0339acc5c0ca6b3088331acc57fc86b30bf93eacc8d2cbab30d7336acc2dcc9ab317733aacc23ccaab3093332acc2ccc8ab31f333cacc5accb2b30bf334acc292c92b3176b38acc328ca2b30a2530acd396482b30acf3f2cc2914bcb30b2f372cc20c42c714e5986c89d966690a5659869899966199a0c48a32cc5794f4b30a4d06ba56966af326a598f01929664f327259867e9496690b262598bfc90966dfc27c5991a5971661ae66c598bb993166126674598f99951663c6664598679911663e1678598f45961663ce66859848c9162290b31ecf382cc2fe4a0b30d91302cc8d2c80b322753fccc35ccbf330d3137ccc33349f3316c53bccc24cc5b155799840099e662e5a479984b19ee661ac65b9984239ae66188e4b9985239ce662c8e539985f598e663fd64399860d9f66614365d99864d9b6661b364d998bcd9d6662cb655998aed9966619f645998f439e6663d8e599984139a6661ab649998fed9c6661576519984fd986662ef641998f039fa6611aa5e998b899ba662ca64e998afe9da66c1325699b84c99a663d9e469985fc9ea6646965a9986b99aa6616e64a998fb99ca6612665299859998a66196642998f199f26619565c998fb59b26615164c9985859d2663f5a549984f1992663f9244998fde9e2662bd258998b4c9a2663c224899863487c02e13317f9284cd90648231609986009026618e27f198be297c663e5a6f1984a293c6616fa7719848495c662b9a67198b6991c66125a7b1992b896c6610ba6b19868c92c66fa32731984a494c662d626319844090c663e425518be8cc3004ba330851368cc5e449a3308813a8cc5c84aa3379e1328ccce1c1aa9451986b99e46611e6591984999a4662d66491986559c4663ed651198bb5984665252214aa08cc3004fc330c712f0cc358cdc331745270cc3624ec331e892b0ccd484cc331dd5230cc7d34f43317532d0cc2f94d4330a55250cc5974e4330941290cc2ba4c4330d91210cd8064f8330d312e0cc5b14d833234b260cc3124e8330d732a0cc24cc17e564198638910662f8a78198b2296066148a68198484920662f1270198ae6940664ae2601986c890066dfc27fe98fc797fa646966fe9846293fa610d23fe0bbf4c2c7cafd315df33f4c7edc8fd3176f3df4c799cb7d31e5739f45afa64f324be9b7f08793ae7d30c7129f4c5f14c7d31f2d21f4c358cfbd366e92ef4c780cdbd3279926f4c57f4ebd30b9d2af4c793ccbd3171322f4c3644f3d31ec72cf4c2f1cd3d30beb24f4c786ce3d31e4728f4c216cc3d36fe120f4c2f7cfdd30c632f74c330cddd30bf92774c89d4edd316452b74c5e24121166e986b191ba6108e7ae9862396ba6148e6ae985f592ba63fd672e9860d94ba62f3662e98f6390ba6128e7ce985fd973a62e266ce98afe9b52299d30c013a74c5f14a9d30d633274c214489d3097d3c74c3514b1d30c533474c2d1491d309033874c211ca1d30c473074c591c81d30beb3fb4c7facbed30a1b37b4c5e6c9ed30cfb3bb4c226caed309fb33b4c781c8ed341893db4c2354b6d3337135b4c575496d317c104485cda6c5525369b6b498da65fe24369ac349f5a6bd525d69bfa49f8a2dad3087126b4c5cb4ead309632ab4c243ccad3160f22b4c263cf2d31f172cb4c5c9cd2d30b0f24b4c24dce2d3170d28b4c2e3cc2d31ff920b4c8d2cfcd30d732f34c2dccdcd317732734c23ccecd309332b34c2cccccd31f332334c5accf4d30cf32d34c32acd4d31f6b2534c5bace4d31f4b2934c5dacc4d31fad2134ca524f8d317832e34c5c94d8d30ca32634c7a8ce8d31ec32a34c7bb4c8d309e32234c264cf0d30c4d1674561a65fe26869af54921a62ede70698f33941a63cae606986c8901a618027fa9863897ea62f8a6fa98f9693ea61ac677a9b36495ea62bfa67a985ce91ea63f3a7ba98b8996ea610326ba9850c92ea63d8e73a984e394ea6178e63a984e090ea617d67da98ff5976a63c366da984a0936a612b675a98423956a6167665a9842d916a63e4279a993cc966a63ef269a98f27926a62f5271a98f57946a62c8a61a99007906a612127ea98bc48a782bd530c013754c7cb49d532c4f3b54ce704ad5325a13354c33a48d531f9d3d54c2974b55309413554c780c955308213954c291ca553332906aa58aa6100242a98b969f2a62d2a5ca9ac549b2a612ca4ca986b29d2a6176a54a986c8992a6172a44a984e59e2a666220950ac54c2004d15308712454c5cb4e1535d292854c2324c1530cc92054c789cfe5309172f94c5adcde530bb52794c3644ee5309512b94c29ccce531e732394c24ccf6531f332d94c33ccd6531e8b2594c5dcce6531e592994c2094c65316c52194c7ec4fa530bd10478574a6bc526d29860f934a6176a752986c8954a612a26529860a914a62e5a79298539964a63ce669298499924a63e6671298655944a6139661298fd6904a6b1920b94bf14d18a418015e2986009b8a6106a4e2985da9d8a68392562997f8998a69452462984be9e8a6436e5a29987c9a8a685c24b48a514c3004e4530c712914c5f14c4531f2d2114c358cf85308512e14d9b24d85315fd2614c2e74e8531f9d2a14c5c4cc85308192214c2864f0531ec72c14c271cd0531dc72414c2f1ce05309c12814c2facc0531feb2014c286cff931e1b2fe4c2504df931f1b27e4c256cef931efb2be4c211ccf931e5b23e4c2cecf79316fb2de4c216cd793172125e4c7c84e793279929e4c2354c7931f7921e4c5ea4fb9316452ee4c7ce4db93089126e4c2424eb930c632ae4c2524cb931f4d22e4c20b4f3931dd52ce4c2b94d3937a0124e4c935ce393163728e4c7a5cc3931ff91a5e507262e5a7ec984c797b263e2e6ec98b939d3229d93172d3b64c3054ad9358c9126b59b261ac646c98f019eb26108e5ac986239ab26148e4ac985f59cb263fd652c9860d98b262f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63458f1f90d161ace7d4586ab9751618ee6d458477935163e3e7545bca29551615b2654584b09151617f22daabca2c21c4b28b17c534a2c5cb4928b096338a2c7ffca28b170f30a2c2364828b64853f22c7d7cbc8b170d3722c34fc9c8b1ff93b22dae14ac8b2bcb3322c8d2c8c8b0d733d22c2dccb48b17733522c23cc948b09333922c2ccca48b1f333122c5acc848b0cf33e22c5e2cb88b0cab3622c7dac988b0a4b3a22c5baca88b1f4b3222c5dac888b1fad3c22ca524b08b17833422c77b4908b1eed3822c5c94a08b0ca33022c254c808b17c33fc2c278cbf0b09af37c2c77649f0b09933bc2c23a4af0b0a3933c2c31348f0b29a13dc2c20bcb70b748504785ae1610024b858be29ce162e5a538584b198e1617fe43858fff9f61614c25d858fd09b6163e024d858f199d6162e6655858459996167fa2458584999e6163e66598586599a6161896498585a59c6162f5651858f359861615d6418584759fa1610965e858f6e9ba1652924e858bc19da163bda56858f7699a162e4a468586519ea1612a65a858be19aa1613c64a8584d79ca163bb2528584c998a1611d24285851c9f216189a5c8594d09b216105e4c8598c09d2162c8a54858bc48bd02c90b0d6126dc5121614ea78859f4496216d6426885b8a49221699d27085b38294216a60a608584f490216bd527f05bb8297c1614326f058bd093c1611b27368bb82c7cb4ae0b1f9d336459c161ac647058ef59ec1610365b0585f59ac1618364b0584239cc162b8e31b0a982c3004c60b0c712182c7cb4fa0b0d632e82dffe4da0b1dfd2682c780cea0b08472a82c311cca0b0a472282c591cf20b0beb2c82c7facd20b0c1b2482c286ce20b179b2882c576cc20b083b2082c57ecfc0b0d072f02c7b1cdc0b08272702d9a24ec0b1fdb2b02c78eccc0b0abb2302c251cf40b177b2d02c2fecd40b1e072502c5c4ce40b1ecd2902c5b4cc40b092d2102cd484f80b25712e02c2174d80b26212602c2424e80b17d92a02c2ad4c80b09b52202c7d0cf00b0cd52c02c2e44d00b09412402c3234e00b0d552802c2704c00b1ec12002d924478217ff9ba7c97fe6aff26ff984b093fe63e2e77f9846c99fe2aff30961048759fe612c247f98b079efe6131e5bf98b939afe6126e4bf986b09cfe6100253f9843898fe62e5a43f984b19f7e617fe5df985879b7e62e1a4df985c79d7e63ff255f98530997e63f4245f98f809e7e63c6659f98b999a7e67fa249f984999c7e63e6651f985a5987e62f5641f98f359fbe615d65ef98b799bbe611d64ef98f6e9dbe6529256f98bc199be63dda46f98b929ebe619465af984a9991a2d5f3172d257cc258ce5f32929297cca524c5f31fad217cc7a8cf9f316a32e7cc5c94d9f30983267cc254c13c574f9a0dc953e611b264f9b9b4913e6e1f278f98b5b963e63cde6d28b47cd71e4425548f98bf682fa2e1f30801287cc21c4c1f3172d207cc7ffcfef379792fbcc2594def30d6527bcc5d94eef308672bbcc215ccef3160123bcc2ed4f6f30b952dbcc5b2cd6f31ecb25bcc272ce6f3093329bcc2cccc6f31f3321bcc33ccfaf308732ebcc58acdaf31e7326bccf8b4eaf30d512abcc3444caf30b0922bcc7c2416e979798400965e610e26979b73c925e6b77271798480945e613c261798af0905e63fce7e7985da979e6ca521e50b73cc20049cf308713b3cc2c04acf31f51333cc7f5c8cf30bb53d3cc2fe4b4f317b1353cc305494f30d73393cc7dcca4f30933313cc32cc84f30cab3e3cc572cbda15c7986c89e2a2d8f3172d263cc258ce8f30bb52a3ccfeacc8f3269b223cc3154f0f370792c3cc2c0cd0f31703243ccdf2c154570798b96941e663564410b03cc200480f3172d3fdcc7d24bf7308c937dcc2cdc9f7315e93bdcc782caf730d0b33dcc24cc8f731f333ddcc33cc42595bb984009aee62e5a4bb9b5449cee63e9253b9846498ee6176a43b986c89f6e617f25db984a89b6e6562215e8a6dcc5cb4eb730bb53a64556e61ae665b996a5916e6126679b98655881aab373172d34dcc2ed493733fab38dcc9a6ca3731fad30dcc81ac7fed41b9846c9fae610e25eb98be29bae612c64eb9b9b49dae6efd256b98b8699ae6a67246b98f829eae6110a5ab986429aae61b4e4ab986cb9cae62d6e52b98f3798ae6183e42b98b389f2e612e25cb9848f9b2e62ff24cb9a45c9d2e6109e54b98522992e62b9e44b984219e2e6106258b98fd89a2e64ac21638a45cc2004e1732c25285cc7cccc1731e73205cc362cfe730d912f9cc7964de730a51279cc31a4ee731e112b9cc7c04ce732c01239cc2accf67309332d9cc5accd6731e0b259cc26ace673292916d254ce6100263398be290ce62e5a7d39adec974e612ca6d3986b2934e616ca75398bb2954e610ce6539842b914e62cbe793985af964e617f26939a7ec924e6179e71398b22944e6148a61398527904e610e27e398638978e612c66e3986b1938e61b2276399092958e63e6666398bb9918e61ad67a398bd8968e63f626a398698928e617a272398478948e615e662398f79908e616667c398b59970e63f966c3984f5930e619d6743994a4950e674ca643984f1910e61b0678398651960e615866839857a920e6166a7039867e940e63c0660398423900e617d67fd98bcd97f663d8e6fd99c808e8429fb308433becc20c4afb31f7533ecc7ec48fb3162b3decc2ccc16e55bd984009af6610e24bd98b969cf6612c653d9bb6c98f66c9b243d985809f7662ea25dd98fa89b7663fae4dd98b1b9d76617f255d984d8997661ae645d984799e7668a3259d984999a7662d6649d98f619c766195651d98fb5987662ed641d984f19fb663f5a5ed994949bb6652924ed9862187a8aedb308012b6cc5cb4cdb30901236cc7f9cf5b316172d6cc2fe4d5b338f1256cc29cce5b31e73296cc24ccc5b31f33216cc32acf9b31f6b2e6cc35acd9b31fad266cca4a4e9b329492a6cc5e0c3d4564d984009136610e278d98b96963668eb268d98fa492366119270d985fc943662bd2) (ReplayFast.packedGroup 6 0x4410b72ac2d749cab5c553b2ac2ed4acab3fab332ad34448cab16cf3d2ac9e64b4ab0c0d1dcc5a9562ff2392ca52ac231ce4ab0ac7292ac2facc4ab0c1b212ac5e6cf8ab1607282a57156176a2e9ab62ac8c6498ab16473a2ac286ca8ab1e0711ab591563ffe4455851f9e156127e5855942e9a156a062485586da95042e0ab775106c75415618e260558596901561a5a7f9586c495a22bf2b1f2d37cac82049f2b3f812cca5de5618e257958f9699e561ac647958bff9ee563ffe5b9585c69ae562f1a4b9586bb9ce563d3e53958b9f98e56157e43958bdf9f6563fbe5d95853a9b656125a4d9586039d6563c0e559585f5996561436459586839e6562c8e599585769a6562cfa0902a4cac31c4e32b1f2d28cac358cc32b17ff20cac7ffcfd2b1e6d2f4ac25b4dd2b0d6d274ac2db4ed2b171d2b4ac21b4cd2b5e15234ac2a34f52b0b8d2d4ac5e34d52b1f67254ac339ce52b1f57294ac335cc52b1e77214ac2bbcf92b0a9f2e4ac5cfcd92b0cbf264ac2efce92b1fdf2a4ac29d4c92b092d224ac301cf12b16072c4ac781cd12b0beb244ac306ce12b0a1b284ac77acc12b16db204ac5decfe2b16472f8ac780cde2b2799278ac7e74ee2b08d92b8ac2d3cce2b7515238acc1e4f62b087f2d8ad0c54d62b7315258ac30349b717315866f94c56dfc26315bf108223a862b17a13e8ad1784ba2b0a19368ac337c9a2b0b6104475d45617ea5515ac8a994562f42451584b09e4561432088eac8ad0454d22b087f248ac9cbce22b0cdf288adbf84c22b39c136b4504562e1a7e15a6dc8337abc2b17ff370ac7ffc9c2b4a893b0ac2fd4ac2b6865330ac31fc8c2b1e7f3d0ac2b9cb42b16e7350ac2b5c942b16d7390ac2ddca42b1eef310ac267c842b0b3f3e0ac20fcb82b08d9360ac5cb4982b17ff3a0ad4994a82b6365320ade394882b4db93c0ac2b7cb02b0c75340acfa24902b6705380ad7aa4a02b0c8f300ac2fe4802b234b3ff2c35ccbfcb0b7337f2c5dcc9fcb1f733bf2c24ccafcb0b3333f2c7ccc8fcb0cb33df2c78ccb7cb0cf335f2c2fcc97cb0cab39f2c7daca7cb15f331f2c2a2c87cb0b0b3ef2c7eb4bbcb7e1136f2c57a49bcb1fa93af2dc794abcb0beb32f2c211c8bcb27993cf2c5d3cb3cb0d9134f2cd21493cb36c92b2c5c796100251e586009879618e241e586b19fb962ffe5ee5869d9bb963ff64ee58f439db963d8e56e5841399b962e2646e58afe9eb9618465ae58b699ab962cba4ae5858a9cb963e2a52e585e698b96128242e585249f3961a825ce58fbc9b3963e024ce586b482ebae9cb1e032a72c291cc9cb0c1b2272c2fec3e1978e58bff963961afe68e59397923962ffe70e5856f9439618ea60e59f4490396ce0a7f65af5497d96191e6f658bfc93d96d6ca77658bff95d96ed2267658f6391d96dfc27b6585f596d96630a174eb5b2c780c96cb0a4739b2c306ca6cb0bfb044658d962f8a436586b19f5962ffe5d6584be9b5962f264d658f229d5962c5e5565990b9959615be4565863a9e596d64259659f449a5961206496584239c59617d651658ef598596bd52416586479f99613f25e65a7329b996dd220d7ea732c5ffceccb0c632b32c2b0ccccb16232332c8d2cf4cb0baf2d32c35ccd4cb08c52532c21a4e4cb1f311b60549962ffe626596fb9319284cb21c93e32ca524b8cb1f833632c77e43d454c659f449d1962ffe546584b0991961ac2446586479e19615be586597f897aa2d0cb08012432c3004e0cb0c712832c7cb4c0cb1fff2032d7494ff4b1ee12fd2c5f84df4b0c1127d2c589cef4b0d272bd2c5e9ccf4b0a6723d2c2d9cf74b08e72dd2c579cd74b0c1725d2c5bc4e74b0a7529d2cfa24c74b6b2121d2ccdc4fb4b08d92ed2d5294db4b17a126d2c2584eb4b1f272ad2c5864cb4b0a1922d2c7ea4f34b1f9d2cd2c3174d34b08e924d2c780ce34b09a728d2c211cc34b0c4720d2c2314fd4b0beb2f52c7facdd4b3a112752c2aeced4b09fb2b52c20b4cd4b17d52352c2df4f54b17452d52c7ce4d54b0c632552c785ce54b1ff92952c2984c54b1fa12152c7cc4f94b17c32e52c7c04d94b0a792652c34cce94b0b3304a5552962e5a64a5a6dc9129612ce78a58b86962963c2e68a58ffc92296469670a586b99429611e660a58499902962d667f25865597c963ed66f258bb593c963f5a772594a495c962f0667258f5191c963bda5ac0bd92c9cbc3c2d5b2586b19ac963bfa4b258f019cc96108e532585f598c962bf643258f639f496678228c0ae92c3004da4b0c712692c7ffcea4b5bc52a92c2d44ca4b16d12292c7b44f24b0a272c92c2c5cd24b17972492c295ce24b0b572892c235cc24b15d72092c30dcfc4b0a752f12cfa24dc4b08d92712d3094ec4b4db933125589617d60d3ab312c255c8c4b170d3d12c78dcb44b1ff93512d4504944b234b3912c34eca44b17733112c2fac844b1f333e12c211cb84b21253612c9e64152d4c2584009d0962f42542584b099096112e4425850c9e0963f52582584749a096132e482584629c0961ac250258f989809614c240258fd09ff162df25fc584ab9bf163e024fc58b869df161a6657c58f1b99f16166647c58be19ef1612960a78ade2c21c4d78b096325e2c7ffce78b4b4529e2c5a34c78b098d21e2c5d9cfb8b17572ee2c59dcdb8b0c9f26e2c7cfceb8b09bf2ae2c79c4cb8b0d7122e2c5f7cf38b0a752ce2cfa24d38b4ce924e2d9c14e38b08d928e2dfb14c38b08df20e2c35849a517ec58be297b162e1a6ec5af5493b163f7e76c58f8795b1612c266c58ffc91b16c58a7ac5852296b16185e6ac5842192b16106272c58fd894b168fb21774b162c353c858b2c253e62c3644b98b1f333662c79cc998b0a513a62c7844a98b50c53262ca4a4898b2da53c62cb52cb18b1e0b3462c5ec4918b09333862c5cc4580150c5840098316195640c584d59fd1612665f458b599bd161ae64f4585599dd162f6257458b9887c02ce8b0daf23a2c803cf68b1f312da2c35ccd68b3f3d04fa52d163ffe7345a24294d16187e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb3a26c306ca89b0d3b3226c341c889b089b3c26c27ecb09b1fc73426c2c6c909b0aed3826c5bb4a09b167d3026dae34809b08973fc6d1e34bf1b0ce10b0c5be36105a4f8d8f669de3611aa578d926b99e3615ca15d4a3c6c358cf71b7c412dc6c314c5cf16b8d8b9692e3617f2738d91a594e361ae6638d8fb990e3612667d8d86599763619566d8d8585936363f5a758d9035956363bd2658d8fd4916363cd2798d84bc8265ab31b0b2306465a6362e1a498d8f1b9c6363ff2518d91a5986361ae6418d8bb99fa3611e65e8d84999ba363e664e8d8b599da361956568d8fb599a363e96468d8bb59ea3652925a8dae129aa36c51a4a8d844b9ca368a32528d86e19abe2c51b1f2d2146c211cf91b0c472e46c2facd91b1feb2646c34ece91b0d072a46c2a1cc91b51412246c2bb4f11b0dc32c46c59f4d11b1de52446c328ce11b1e832846c210cc11b0b1d2046c2aa42d2d7f0d860097c3618e26f0d8f9693c361ac6770d8fff95c36b1ea670dbe0691c3614827b0d8b2096c362da26b0d8f6892c3616ae730d8eeb94c36146e630d86c090c3614ea7d0d9c4b974365ab26d0d860d934362e76750d84bd954362ef6650d8b8391436158e790d8576964362cfa690d848192436108e710d8b239443617d6610d850d904363d8e7e0d8f03978362e266e0d8696938362ea6760d8f66958363e9a660d85bc918362cc67a0d854a96836132e6a0d8f1b928362c1a720d8b7c94836b76a620d84ab908361ac234bcbe06c3004b81b640d3606c2104981b0c413a06c779ca81b65f53a78590363e5a440d86b19e036a01a580d84769a03619da480d8b099c036cbea7054a806c3004c01b1f2d2006d4bd4ffeb46f52ffadf7d4dfeb79f527fac7d94efeb08e52bfac217ccfeb208123facb564f7eb27992dfac306cd7eb164f25fac5dece7eb0cd929fac2554c7eb5f7521fac35842e3d7df58600977d63e5a6df58b64937d615ee75f59354957d67d6265f5856c917d612c25f74bcfad7e54b3eb231934fac211c93eb0a4738fac2faca3eb0c1b30fac77ac83eb16db3f7ac5decbdeb08d9377ad7dd49deb0d613b7ac2584adeb1edf337adf8842d1d46f58fff9ebd62fbe5af58f1f9abd614ee4af584779cbd6113e50d4a97ac7ffcc5eb0a75217ac5f7cf9eb0a3f2e7ac78fcd9eb0a77267ac23bce9eb089f2a7ad40c4c9eb7ad1227ac2b64f1eb0b61322a563d63ffe68f58f9e923d62bce70f58aeb943d619ee60f58fcf903d63efe7f75bd9a830fabeeb0c0137bac7cb49eeb1fff3bbadb9d4aeeb1e4133bac5b248eeb1ec93dbac5724b6eb0b2735bac5c5c96eb09b739bac29dca6eb097731bac2bdc86eb1df73ebac2fdcbaeb0b8136bac29d49aeb26a93abac8204aaeb3eb132bac20648aeb27993cbac5cdcb2eb517534bac2ed492eb3fab38bac81ac9a215175843b985d64d8a41758ffb9f9d62ff25e75942288312dceb0c01273ac7cb4eceb0d632b3ac7ffccceb6bb5233ac5904f4eb17972d3ac2d5cd4eb08d7253ac775ce4eb0c37293ac28dcc4eb0d81213ac29d4f8eb38972e3acb564d8eb0c1b263ac25ece8eb177b2a3ac5c1cc8eb0ac7223ac2bb4f0eb167d2c3ac240cd0eb0847243ac591ce0eb0beb283ac286cc0eb1ec7203ac781cff6b17132fdac34b4df6b175327dac7b34ef6b16632bdac2a54cf6b1e3723dac9cbcf76b09572ddac779412a96bb5860092ed618e273b58f9694ed63ffe63b5a95a90ed618827db58bf0976d610226db58608936d62f4e75b585b3956d611ce65b58ef3916d6182e79b5850b966d6190269b5ba78926d614ea71b596ac946d613d261b5860d906d616b67eb58b8397ad6ed826eb5857693ad62ff276b58b3e95ad6d9e266b5848191ad6188e7ab58ff596ad613f66ab585ea92ad615ca72b58bfa8935aa56b1fff315ad3cd4856b60b53e5ad12d4b96b58b5365ac29d4996b16753a5ac5f7ca96b1e3f325ad91543ebd44b586819e2d61b7e5b34ac5ac7ffcd16b7f35245ac5f7ce16b0a3f285ac78fc50b960b58b4f902d612be5b34bf9ad7e54be6b08bf379ac23fcb4694f358fff9dcd612de5735847799cd63bde4735850f9ecd614ea5f94ad9ac3004d66b1f2d259ac7ffce66b5a35299ac7d94c66b08e5219ac227cfa6b085f2e9ac357cda6b0a75269ace25cea6b2d592a9ad9d44ca6b0c1b229ac5decf26b09552c9ac5c7cd26b7a35249acfeace26b6635289ac358cc26b0d2d209ac301cfc6b0beb2f1ac7b1cdc6b1713271ac97e4ec6b175f2b1ac87245505663586b1918d611a63cccbd1acfa141ac55a358fff9a8d686aa4a35a91a9c8d614ea72d0a91ac7cb4c46b0d63211ac7ffcf86b080d2e1ad8f54d86b0a83261ac5a0ce86b16132a1ac24fcc86b1ddf221adc154f06b40d52c1ac5fe4d06b5035241ac9e64e06b6fe10b67540d618e260358423900d62c8e7fd585f597f5614366fd58bcd93f561a7677d58f0395f56165a67d5869691f561b127bd5848496f5614926bd585bc92f56469673d5853794f562f864518b1eac300487ab0c713eeac7cb4bbab0d6336ead43549bab5f953aeac7af4abab0dbd32eac2ef48bab0c6d3ceac8c64b3ab1edf34eac211c93ab0c4738eac291ca3ab164730eac2fac83ab1feb3f6ac306cbdab0a1b376ac77ac9dab179b3b6ac356cadab1fdb336ac27ec8dab16db3d6ac5decb5ab1e07356adf88495ab0b2d396ac5a3ca5ab0bf9316ac362485ab09093e6ac5e24b9ab234b366ac5dcc99ab0d913a6ac7ccca9ab2275326ac79cc89ab08cf3c6ac2944b1ab0a11346ac366491ab0bd5386ac2084f3c150d58fff98356147e285ca06ac3004feab27192faacee64deab08c727aac2b1ceeab16c72baad2954ceab090323aac2facf6ab0c1b2daac286cd6ab167b25aac581ce6ab1f7b29aac2cb4c6ab1ed518b650d562f8a7d558b9697556c8aa6d55853a93556d8aa7555afca95556e0aa6555b72a91556176a79559fd59655640d669558fd6925569a2271558b6794556148a615593cc905562e5e7e559dcc979561852) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bb27cec5c4cef3b16652bcec7714cf3b0cd323cec2b4c58417b9d8b8696e76a3da6b9db9ce92e7612c21f26b9cec31c4a73b17c531cec7cb4873b0d633ecedcfb4bb3b7fed36cedc0749b3b7c9d3acec2bb4ab3b167d32cec77948b3b09033ccec211cb33b0c4734cec291c933b164738cec2faca33b1feb30cec306c833b0a1b3f4ec33ecbd3b1ec7374ec27ec9d3b177b3b4ec5eecad3b1e07334ec35548d3b16653d4ed4a74b53b164d354ec7934953b1713394ec77141211529d8aea98a76125a429d8b9a82352f93b08012e4ec258cd93b0bff264ec5c74e93b09612a4ec2e3cc93b5b1d224ec2984f13b1fa12c4ec7fe4d13b1f13244ec7c04e13b3fd1284ec78ccc13b1733204ec24ccfe3b1f332f8ec5eacde3b1e6b278ec23acee3b1edd2b8eca524ce3b09e3238ec5e0cf63b1ec3065156c7610026b1d8be292c762e5a731d84b194c761ac6631d85ff90c76171e7d1d8530974763f426d1d8ffc934763e02751d9fe8954763c66651d8699914762e66791d8499964761666691d8f99924762f56711d8f359447615d6611d8b059047613167e1d8b799787611d66e1d8f6e938765292761d8f76958762f06661d8651918763d867a1d8be19687613c66a1d8bb492876141e721da60e94876108e621d8b239087617d67c1d850d970763d8e6c1d8bdd8cbc2983b08713a0ec780ca83b2799320ec33f4883b080f3c0ec3114b03b0d91340ed11a42eb1481d8626823c2e03b0c71280ec5f14c03b0d49200ec2d2412117fed8f9697fb61ac66fed8bcd93fb610b677ed85f595fb63c3667ed842391fb6178e7bed8f0196fb612066bed8b3e92fb612fa2148b9f6c5f14a7db0d6331f6c341c87db17073ef6c2facbbdb0c1b36f6c36ec9bdb08473af6c571cabdb1e0332f6c240c8bdb097d3cf6c5c4cb3db0cd334f6c234c93db166538f6c35246cc151ed8be2987b63e5a41ed84f49fbb65fe25eed850c9bbb62c324eedb8769dbb661f256edaf5499bb695da46ed85769ebb6f9da5aed86a49abb6185a3660a576c59f4e5db57cd2976c7794c5db72a9048150bb666520a46be76c5f14b9db1f2d3676c358c99db244f3a76c2bb4a9db17133276c341c89db0beb3c76c36ecb1db08473476c599491db0cd30f015c3b6100250ed8600983b610e240ed86389fdb62e5a5f6d84b19bdb61ac64f6d85ff9ddb62fc2576d860899db65d32476d8f0b9edb666e25b6d98d29adb614c24b6d8fd09cdb63ff2536d922798db63e02436d9fe89f5b62e265d6d8f199b5b62e664d6d8b299d5b61266556d8f99995b61696456d8bd59e5b63cd6596d85759a5b62de6496d84759c5b65292516d84f1985b61b06416d86229f9b619465e6d8b929b9b61b864e6d8f6e9d9b63dda4468ab36c3004ccdb0c712336c5f14f4db1f2d2d36c358cd4db0d852536c2694e4db1f252936d2654c4db5dad2136df6b4f8db17e12e36c3044d8db0c812636c2604e8db1df12a36c259cc8db33712236cc694f0db0aed2c36c341cd0db0b072436c5c1ce0db09612836c2facc0db1feb2036c306cff5b1f272fd6c256cdf5b084727d6c2e6cef5b1f5b2bd6c2ceccf5b15c723d6c2864f75b16192dd6c780cd75b279925d6c32c4e75b171329d6c5ea4c75b0b5321d6c34e44cdd7dada67499ab2bb5b080136d6c5cb49b5b09633ad6c2ffcab5b0b0332d6c5c0c8b5b0aad3cd6c26b4b35b15df34d6c2584935b170d38d6c2984a35b1fa130d6c57fc835b1f013f56c7fe4bd5b1e333756c24cc9d5b17ab3b56c79acad5b1edd055159ab6180246ad8f969eab61ac65aadb1969aab63c064aad84819cab64f3252ad8b3e98ab615da42ad86839f2b6160e5cad8b839b2b617d64cad8ff59d2b6183654ad865d992b61af644ad86039e2b63cb658ad8f3d9a2b62b8e48ad8b899c2b617fa50ad8469982b66cc240ad9a909fcb6125a5f2d8ba29bcb63daa4f2db5969dcb6dc5a572d850c99cb62c32472d91389ecb615425b2d8f5082522d65b0c012596c3554e65b0a952996c26844509632d8f9690cb61ac67d2d8423974b6188e6d2d8523934b617d6752d8ff5954b61836652d8ef5914b61a0e792d8f63964b613f6692d8bbd924b615da712d8b89944b62dda612d8b3e904b62ca67e2db516978b69c5a6e2d84b082c3a9c5b0c713b16c7cb4ac5b16193316df1048c5b0d1d3d16c3624b45b1e890fea5a8b62e1a4a2d8ef29c8b61aaa522dabe6988b6f85a422d84b082e3af85b09612e16c2004d85b09632616c2ffce85b0a612a16c7e84c85b1ff92216c7c04f05b3fd12c16c78ccd05b17332416c24cce05b1f332816c5eacc05b1e6b2016c23acff9b1edd2fe6ca524df9b09e327e6c370cef9b0d83065155f36180267cd9ce091f367e6e7bcd8b5496f361b420940b5e6c2004979b0c0139e6c31c4a79b1f2d31e6c7ffc879b0a413ee6c5904bb9b16d136e6c7b449b9b1ff13ae6c5e5cab9b0b5732e6c235c8b9b15d73ce6c775cb39b0c3734e6c28dc939b0a8138e6c3604a39b0af130e6cfa24839b08d93f66dcd34bd9b17a13766c25849d9b0d613b66c2984ad9b1fa13366c225c8d9b09573d66c7c04b59b16193566c5c34959b1e333966c5ccca59b1dc93166c78dc859b09333e66c7cccb99b1ff93666c322c999b0b4b3a66c5bcca99b08eb3266ca524899b17253c66d3d34b19b08473466c311c919b0beb3866c7faca19b0d073066c226c819b09fb3fa6c7f1cbe9b0aed37a6c59f48f194f4d84389dd361206574d93cc99d362f7a474d91b482a5af69b0beb2da6c306cd69b0d0725a6c291cb329734d8f9694d361ac6634d842890d36d31a7d4d84ab97536a49a6d4d8f01935361206754d8429955362cfa654d8576915361a0e794d8583965362e0e694d85f5925363fd6714d860d945361a36614d8fad9053616767e4d8ae3979362e266e4d85a99393616f2764d85da959367f56664d934d919363dd27a4d860a9693610aa6a4d903592936112e724d867082862a49b1f2d3126c2144849b08473e26c311cb89b0a473626c2fac989b) (ReplayFast.packedGroup 6 0x658386999160e2e66798384599660e166669838f999260e1966718384a59460e11d6618384259060e13c67e838aec97a0e158a0878b741c20049d0756833b41d740c18dd5683840099a0e14c246838fd09ea0e3e025a838f199aa0e12664a8386b99ca0eb9fa5283842198a0e1002428384389f20e2e5a5c8384b19b20e17fe4c838bff9d20e3ffe548385309920e3f42448384189e20e3e0258838f199a20e2e66488384999c20e3e66508386259820e145640838f959fc0e2f565f038f359bc0e11d64f0394a49dc0e194657038f5199c0e113a47038f6e9ec0e2bda5b038ef69ac0e11ea4b03849c9cc0e3d265303844482932c60708012181c5a9cfa0709a72e81c2984da071fa12681c7c04ea071e332a81c20c4ca071f3116e05140e18421f00bc81c7794b20708a9058e5a40e100249038b969c40e12c6510385ff9840e14c241038fd09f80e3e025e038f199b80e1a664e038b999d80e1166560384999980e166646038f999e80e19665a0386b99a80e18964a0385a59c80e2f5652038f359880e15d6420384a59f00e2de65c0384759b00e10964c03ae7e9d00eb006540385819900e2e06440385569e00e135a56acac01d1bf4d0070beb2401c211ce00709032801c9e64c00717bd2001ca524fffb67fd2ffed37f4dffb0cd927fec5e3ceffb1f8f2bfec5f0c7ca167fd8fe291ff6e7fa7bfd84e796ff62bb26bfd8be192ff63e620878b9fec258ca7fb084331fec7e1487fb0b853efec328cbbfb09e336fec208c3f1d4dfd8b929d7f612c655fdb4fe997f61b0645fd84219e7f613c659fd85628273ad3fb087124fec5cb4e3fb096328fec2ffcc3fb0ca320fec7a8cfdfb089d2f7ec254cddfb1edd277ec278cedfb1ded2b7ec264ccdfb537d240e51bf612c67afd86b196bf62f366afd868392bf63d8e72fd8b8994bf62ca662fd84f190bf6b9fa7cfd846c953f2b9fb166f367ec7cbc99fb1f313a7ec20c41b6154fd94a4993f61b0644fd84389e3f618e258fd8b969a3f63e5a48fd85ff9c3f6194650fd8f51983f6158640fd844e9fdf63dba5f7d8b769bdf63bda4f7d85769ddf62bfa577d9d0899df62b9a477d84849edf61a125b7d84789adf6a6fa4b7d8fc29cdf62f8609cea9bec5c94c6fb0cc521bec7764fafb0a3904e7575f610026d7d8be2935f62e5a757da75e955f612c2657d8f87915f6131e797d86b0965f6dc5a697dac3e925f62e1a717d85c7945f614c2617d8fd0905f63d867e7d84e9979f63e026e7d91c8939f63c66767d8699959f61166667d8559919f612667a7d8599969f619666a7d8b59929f63cd6727d84a5949f61096627d84d5909f619467c7d8421971f62f066c7d8607931f62bb2747d8fd6951f6100a647d864e911f6141e787d856287ee2b0fb0801343ec5f1490fb172d383edb8b4a0fb170d303ec2e3c80fb0a613fdec7e84bf7b5c2d37dec7c049f7b17833bdec78ccaf7b173333dec22cc8f7b3fd13ddec24ccb77b1f3335dec32cc977b1ded39dec312ca77b1e6b31dec23ac877b084b3edeca524bb7b0ca336dec5f0c9b7b1dd93adec283cab7b080532dec303c8b7b08310f1c5e6f610e259bd84b19a6f6817a49bd8b829c6f63e0a51bd8642986f62f4e41bd84db9faf612de5ebd9f449baf6ed7a4ebd84b08583aed7b2ff12b5ec5864cd7b0a19235ec7724f57b1fa92d5ecc3e4d57b42bd255ec211ce57b64bd295ec2facc57b179b380e50af63c067cbd8481972f64f326cbd867e932f62f7a74bd8427952f619b24f88b25ec5f14897b1f2d3c5ec211cb17b0c47345ed2174917b0beb385ec7faca17b1f25305ed2654fcb940bda79e9fcf611b27c3caf9ec5f84de7b0c1119b853cf62f8a773d847395cf612ee673d8b4f91cf67d127b3d84b096cf63e1e6b3d8b0c92cf61432733d97f894cf661f2633db69e90cf6134a7d3db80e974f6e7da7fecb69ec5f149a7b1f2d3a9ec358caa7b0a19329ecbfc48a7b0d613c9ec237cb27b4aed349ed7aa4927b244f389ec2bb4a27b7ced309ec5c4c827b0d073f1ec2c1cbc7b1f25371ec2fac9c7b1feb3b1ec35ecac7b0c07331ec211c8c7b1e5b3d1ec79ecb47b1e03351ec240c947b08d3391ec2ff4a47b3661311ec24b4847b1ed535965f0f618025c3d8f969b0f61ac64c3da2ee9d0f6d2ba543d8b64990f63d92443d85939e0f616da583da6ee9a0f612c2483d9f589c0f61a6e503d866d980f62db6403d84ed9ff7664125fdd96849bf7666c24fdd85f59df76183657dd8f0d99f7617fa47dd86699ef7645e25bdd8b2d9af762cf64bdd8b039cf76148e53dd847d98f76125a43dd84819f7763daa5dddb5969b7761ac20876a6eec5f14ebbb0d492aeec30b4cbbb0961117851776180279dd8f96967763eca69dd84729277619ca71dd8b339477612be61ddbcae90776eaba7edd8f0197b7612066edd8bde93b76d5ba76ddb80e95b762f3666dd86b091b7617d67add8b8f96b761af60d54b56ed937495bb0d85396ed1574a5bb17c5316ec358c85bb0d7b3e6ec5decb9bb0beb366ec306c99bb1ec73a6ec2eeca9bb22050b8959376100244dd84b19e3761ac658dd86b09a37614c248dd8fd09c3762e3e50dd8f80983762e1a40dd86aa9fd763c665f5d8b999bd762ebe4f5d86bd9dd762ef6575d849999d763e66475d85f59ed7618365b5d85759ad7611d64b5d8f639cd762c0e535d94a498d762e26435d8b299f57611a65d5d84f19b576125a4d5d86c190572eabb0a472aaec306ccabb177b22aec355487e9795d84be965762c9a2008b4aecfa2492bb0d613b2e5c5762f8a515da90e8358ac2bb3f7104f150576109a0992bf2ec341cbcbb09fb372ec2bb49cbb167d27165d9763e5a565dab369997684ba465d860b9e9762bbe5a5db9f69a97612c24a5d84c79c9765fe2525da57698976bd520aeca12ec7cb4f8bb7b9d2e2ec259cd8bb73ed262edffb4e8bb701d2a2edb8b4c8bb2ff1222ec2864f0bb16192c2ecc3e4d0bb2bc9242ec5f14e0bb0d63282ec211cc0bb1647202ec2facff3b0a1b2fcec7b1cdf3b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e372949c5a5cc5270d61294150a4e12c20896be49c5864b9270a193649c7724992708013a49c5f14a9271f2d3249c358489270a613c49c7e84b12709573449c7c049127170d3849c78cca12717333049c2acc81271e373f89c24ccbe271f333789c5acc9e271ff93b89c312cae271e6b3389c23ac8e2709ab3d89ca524b62779133589db44c96270aed3989c341ca6270beb3189c211c862741133e89c3614ba271f2535e65b44e15524d1384549d44e2d2e5513854b9944e170a4513842191302f227172d2c89c5c74d22708e92489c7eb4e22709972889c5e0cc22717c306515044e3e5a7e1384819784e4f326e138b3e9384e12fa761385769584ee786661386839184e2f527a1385f59684e2c766a138f2389a82942717c53909c7cb4a4270d633109db78c842709a53e09c5e94b82709613609c3584982708973a09c255ca82716193209c2864882753e33c09d1f8cb02709033409c9e649027167d3809c25f4a0270aed3009c913c802773c33ff1c5c4cbfc70d0737f1c5ea49fc70beb3bf1c58ecafc71e4733f1d5f0c4d4147e384239ef8e148e5be385f59af8e18364be386839cf8e2ef64440a9f1c7cb4c7c70a5d21f1c7e74fbc70b552ef1d0bb43c056de384009378e2f8a75e38b969578e3e5a65e384b19178e1ac679e39c4b9678e5ab269e3860d9278e2ef671e38b839478e12c261e386b09078e14c27ee38fd097b8e112e6ee384ab93b8e3e0276e39dc495b8e16aa66e38baa91b8e3c667ae38b9996b8e15666ae385f592b8e3bca72e3849994b8e3e6662e38b5990b8e3d8e7ce385769738e1ae66ce384759338e135674e38b899538e2e3a64e3852e9138e2ca678e38fd69638e143268e384f19238e19f270e384829438e180a60e38b029038e101a7f63862197d8eb9fa6f63b14185a5a9ec70c013bb1c31c4aec75a4333b1d298c8ec70cf93db1d458cb6c7084135b1c310496c717e139b1c3044a6c73e8931b1c7cb486c709613eb1c3584bac71ff936b1c5be49ac715f93ab1c7c9caac7096732b1c785c8ac709a73cb1c5a9cb2c70a1934b1cc69492c7359b38b1c23a4a5015163a1319858ee4c64163af319f98ea4c666a2af31d9d44dcc70d612731c2584ecc766632b31d530c1a6d66638f969198ebf2a7a63a3919698e3f3a6a63850c82c3a94c7080d2a315c98e1ac24ca2a931d530cc4c70961069b5098e19b67c63a95e89aa2b8c708713631c258c98c71fff3a31c36343ea9546386b09918e99464463b4319e18e2f4e586384739418ad0c760632431c26dce0c709772831c25848145606384389018e2e5a7fa386b197e8e7d126fa3a35193e8ecd4677a39c4b95e8ecea267a3904091e8ebf2a7ba3a39196e8e12066ba393cc92e8e2e3a73a38afe94e8e2ede63a38aef90e8e11be7da385879768e3c9e6da38bde9368e11b275a38b899568e540a65a3928c9168e3c6679a38b999668e156669a38bc49268e126671a38f999468e2d6661a386459068e2de67ea384d597a8e11e26ea38fd693a8e108a76a3848895a8e3f921698b351d5c8c2f8946a384389ea8e2f8a5aa384b19aa8e13d24aa3a3a19ca8e814652a38b8298a8e3e0a42a386429f28e2ede5ca3bb5e9b28e2f4a4722a651c3004e9471f2d2a51c7d94c94716672251c5c7cf14717552c51c35ecd147177b2451c2face1470c1b2851c5e6cc147701d1edc5028e2f8a7f23a99197c8e3e4e6f23869b93c8e161e7723a39195c8e134a67238bd29f4f28e4738973d91cb564b6475f953591c306c964767053991c5dec93c153238be298c8e9b86432386a49f48e16925d2384d29b48e2f4a4d23b2919d48e164e5523968488bc2ca470c712291cfa24f24716192c91c2864d2471fa92491d448ce2475d3d04845448e1002612386009048e18e27e238f969788e1ac66e238bf09388e18227623860b9588e1902662384b39188e5d327a2399b89688e634a6a2385309288e3f427223858c9488e19b2622392279088e3e027c238b899708e1a666c2384599308e1666742386599508e1296642384259108ee78678238bd49608e3fb268238aec9208e978670238f0b9408eaf86602385f59008e1a0e7fc3857697f0e11d26fc3ade193f0e134e77c38f9885ee2af870d6333e1c211c8f8708c73de1c8edc3c055bc384749af0e118a09a6a5e1c2c8ce1d973c38f9694f0e12b663c386ad90f0e17d67dc38ff59770e1a0e6dc386238de3a9b870c013ae1c31c4ab8717c532e1c7cb48b872d593ce1c9aa4b3870c1b34e1c206c93870b5b38e1c5deca387170730e1d530c838762c33f61c5f84bd870c113761c32049d8709673b61cc694ad870b553361c2bb48d870a5d3d61c2864b5870c193561c5a94958716053961cba64a5870b190bd458b0e100242c385309f30e3f425cc38f809b30e15664cc38b599d30e135658c2aa61c3004c9871f2d2261c5b24f1871ec9060c5630e2f8a68c38b969230ebf2a70c39c249430e2e3a60c397219030e14327f438aef97d0e120a6f438b0293d0e3f5a774385ef95d0e3f9e67438fc198a0a8e8717c53da1c239cb687097735a1c5a7c96871f0f39a1c237ca6873e8931a1cbfc4868755433ea1c5e94ba872d5936a1d7e549a870c1b3aa1c5dec5c8555438be29950e3e5a45439e949e50ebd525943a5769a50e134a4943b9f682bb2e287364928a1ca524c287239120a1c7a8cfc87172d2f21c258cdc870d832721c5e0cf48576438b969590e12c66643a1329190e17067a43954d87eb2b48717c53521c2fd4948779bd3921c33e4a48708a53121d75f4848709e93e21c5814b88709053621c3014988740433a21c3584a88708713221d210c888716713c21c25c4b08715cf3421dde0c115d4843a3c19c10e12be50438be79810ea506175ea021c21c4ff071e712fc1c35c4df070daf27c1c30bcef070a612bc1c7e84cf075503160051e0e10027b8384b196e0ec6066b83b74192e0e165e7383845b94e0e139e63838f9790e0e14c27d838fd09760ed2066d838f809360e3e2675838be19560e3e62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x488bb1859c22e2f4e508b84739822e182e408b8f0b9fc2e134e5f0b8b539bc2e1a1a4f0b84219dc2e1062570b8fd899c2e2f86470b86b99ec2e11e65b0b84999ac2e2d664b0b8fb59cc2e2ed6530b94a48328ac61767512185c8204fa170cfd2e85c9e64da17580b2685c2004ea17172d2a85db82cca175f952285d682cf2172e432c85c3594d2170b652485c2c7ce21708d92885c2ed4c2170d912085c2544fc171e352f05c915414e56e0b84db9382e12ee760b8efb9582e2e6e660b8ffb9182e156e7a0b866c99b4ab4170d633505d7e54941715fd3905cb90ca41708d93105c5c4c84171ec73e05c9464b8170beb3605c5e2498170c073a05c34b4a8171f4d3205d700488176601046f5e02e141a4db8ac05c3004d0171f2d2405c7994e0171f652805c2394c017096f2005c5a7cffe7095f2ff9c5d7cdfe7164f27f9c2554efe70cd92bf9c9cbc2e3d67f3860091fce3e5a7bf3b1b996fce9ae66bf38f3292fce3eca73f3847294fce19ca63f38b3390fce12de7df38b4f977ce12be6df38f40937ce2f0275f38536957ce1ada65f3bcae917ce84c679f3bdb9967ce12aa69f38b8f927ce2f8a71f386b1947ce10a261f3a479907cee03a7ef396ac97bcecea26ef3904093bce183676f393cc95bce163666f385ad91bce158e7af38b2796bce19c26af3866c92bce2c3272f3850c94bce7f5662f3939790bce2f527cf3a89a973ce2ebe6cf38469933ce3cc674f38b89953ce3e7264f38f63913ce4a3278f385f5963ce722268f386dd8599291e70d633879c5e6ca1e7085b3079c2fac81e71e1b3fb9c211cbee70bc737b9c9e649ee717133bb9c593caee757c333b9c33648ee7272f0baf5edce1af65b738bbd9adce17d64b73860d9cdce2f365373b80e8b562c6e70c0121b9c7cb4fae716c92eb9c2c9cdae742631f58535ce180275738638955ce2f8a65738f96915ce1ac679739f44965ce5fe26973bd99925ce712e717396ac945cea2a66173860d905ce13367e73861d979ce12766e738b9d939ce2ef676738b83959ce1a8e66738563919cecf667a73b3a8969ce41026a73afca929ce5c8672739f20949ce709262739b39909ce2bfa7c7385ce971ce4f326c73850c931ce103274738b89951ce11b2647384e0911ce3d8e7873928c961ce1282687385f5921ce2f1270738f90941ce1b7660738603901ce1a5a7fb38fa697ece3c926fb38b3293ecea21277b38fbc95ece99625c00b3d9c30048f670c713dd9c7cb4b76717e135d9c204497670c1139d9c5e9ca7670a6731d9c239c87670c173ed9c3204bb67098136d9c5bc49b6776c13ad9ce5a4ab670b2332d9c7fe48b670a313cd9c3434b3677f3334d9c2bb493671f4338d9c5c74a367465330d9c259c836768d33f59c2364bd677ab33759c20649d671dc93b59d9b04ad670d853359cba648d6778d310925eace2f8a5ab38f969aace1ac64ab38bf49cace3f3a52b3986b98ace489e42b384749f2ce3c065cb39b909b2ce2e264cb38bec9d2ce188e54b38b23992ce1a5a44b38b5c9e2ce3fd658b3850d9a2ce15a648b38fed9c2ce157650b38bdd982ce2cca40b386cc85d12fe6708512f99cc694de6709672799c3384ee6748d32b99c5864ce670cd92399df1045d317b33860096cce18e26b338be292cce3e5a733386b194cce1a92633385a490cce154a7d3384d2974cecd466d33974c934ce2fc275338608954ce2f4e65338533914ce11ce7933860b964ce1902693384c0924ce16327133866c944ce66e26133a8a9904ce91a67e3384b3978ce634a6e33aa19938ce15da76338683958ce160e66338b83918ce17d67a338ff5968ce18366a3386bd928ce180e72338423948ce3cf662338ae3908ce3c067c338481970ce2e266c3385fe930ce11a674339222858b2a8671f2d3219c358c88676ad33c19c2064b06755d33419c780c906715fd3819c2e74a06717133019c7b1c806709c73fe9c571cbfa70beb37e9c7fac9fa70c1b3be9c5a6cafa7095b33e9c58ec8fa71e473de9c2cecb7a70c3b35e9cc1e497a717a939e9c785ca7a71ff931e9c849487a735613ee9c7cccbba70d0d36e9c5f649ba717733ae9c8b4c3ef155d386b19974e108e45d385239e74e17d659d3860d9a74e1b3649d3869d9c74e3d8e51d385639874e2e2641d386589fb4e75225ed384d39bb4e2df24ed3b3699db4e3c2e56d386118598acda721252369c5834f5a71f332d69c5dcc401d6ad38f9692b4e11d272d38fce94b4e18ba62d384d390b4e3c067cd38b7c9734e148e6cd3860d9334e158e74d38b319534e3c2e64d390929134e2c1a78d391a59634e3e661772b469d4f8c143148d38f969c34e10a250d38b4a9834e19c240d38b0c9fd4e14325f53bda99bd4e3f3a4f53862e9dd4e3c065753939799d4e148e4753967c8785af6a71f2d2da9d354cd6a7084725a9c311ce6a70beb29a9c7facc6a70d0721a9c27ecfaa70aed2ea9c59f4daa70d1d05ea5354e3e5a755386b19554e120665538b3e9154e15da795392279654e1a0e69538b899254e17d67153abe19ec92a2a71f2d30a9c358c82a70d1b3f29c2c6cbca70beb3729c306c9ca70d073b29c7b1caca70a473329cf2242e2546538be29e94e2e3a5a53a8e09a94e19b24a538f129c94e5d3252538f9292652c4a708012129c5cb4f8a717a12e29d164cd8a71e652629c2594e8a70d652a29c5d94c8a70a672229c295cf0a717b72c29cfa24d0a766a32429d414ce0a747232bc95414e17ea6053abfc9014e5fe27f93adc997e4e2c326f93850c93e4e61f27793b3c995e4e1ac20b1eb3c9c5f148f271f2d3dc9d64f41ac55b938be29ae4e120a4b9386029ce4e2c0a539385af98e4e155e439385e79f64e10865d9384189b64e2f864d938f989d64e3eea55938afa9964e7e7a0a2aa2c9c3004f3270c712cc9c5f14d3274f6324c9c2904e327164128c9c2b44c3271ed120c9c5e5cfd2708d72f49c30dcdd270a812749cfa24ed274a132b49c2fd4cd2742932349c27a4f5277c932d49c33e4d52709052549c5814e527) (ReplayFast.packedGroup 6 0x4b1b8f939cc6e3c2e531b84b398c6ed4aa0ca6a18ddddaccd457d1b8be29746e2bfa6d1b8f019346e95d6751bb28d9546e134a5eeab28dcd6e48a3720813c8dc5e9cb2370a67348dc239c92370c17388dc259ca23717f523295846e2e5a411b8f969f86e1ac65e1bb5b59b86e99d64e1b860d9d86e2e0e561b85639986e15da461b8b769e86e2cfa5a1b84819a86e108e4a1b86239c86e2c8e521b85f59886e3fd6421b850d9f06e3d8e5c1b84fd9b06e2f764c1b8f039d06e2e26541baaf59906ec3d6441b8f319e06e2cc6581b85119a06e3c3a481baef59c06ecd46501b8bcb9806e14ae401b846b9ffae186e5feb844b9bfae12ae4feb84cb9dfae15b257eb85fc99fae121a47eb91a59efae1ae65beb8fb99afae12664beb86599cfae195653eb858598fae3f5a43eb90359f7ae3cd21de8aef5c3004dbd70c7126f5c5f84ebd70c1105ea557ae2f8a65eb86b1917ae1a5a79eb8569967ae2cca69eb86c2927aefe1a71eb8533947ae14ae2080b0f5c5f1483d709a53f75d2bacbdd766a33775c5e9c9dd70a673b75c239cadd70c173375c7c9c8dd71e173d75cba64b5d709673575c2b64d4a94aeb8bcb9cbae14ae52eb846b98bae186e42eb844b9f3ae3c6e5ceb84ab9b3ae15b2272ea675c7cb4e9d71f9b2a75c291cc9d72d592275c240cf1d7167d2c75c2364d1d70aed2475d66ace1d7776b2875dc074c1d717972075c295cfed708d72fb5c30dcded71e3727b5c9cbc12ad776b8bd395dae14ce676b847391dae182e7b6b8f0b96dae4e5e0966b5b5c300496d71f2d39b5c358ca6d7085131b5d39ac86d70c1b3eb5c7e6cbad7160736b5c291c9ad715c73ab5cb564aad71e0332b5c240c8ad717133cb5c234cb2d7167d34b5c58b492d70aed38b5c7b54a2d70d0730b5c2fac82d70d7b3f35c2554bcd717553735c3284f8d54e6b86009d9ae3e5a566b8428999ae12f6466b8bbd9e9ae2e0e5a6bbff69a9ae15da4a6b8ef29c9aeb76a526b8baa989ae1942426bbc959f1ae11c25c6b86409b1ae1502701ca635c3004e8d70c712a35c27a4c8d7628b2235c2904f0d716412c35c2b44d0d716d12435c7b44e0d71ff12835c5e5cc0d70a572035c235cff570c372fd5c2a04df570d8127d5c2bc4ef5715f12bd5cfa24cf571f2d23d5d112cf75709572dd5d4b2cd7576a2b25d5d64ace75741ab29d5d66acc7570aed21d5c59f4fb5709032ed5c211cdb570a4726d5c2faceb570c1b2ad5c59eccb57177b22d5d6ed4f3570835054a566ae1ac669ab8683926ae2e0e71ab85f5946ae183661ababe196842835717c53f55c7cb4bd570d633755d42ac9d570aed3b55c341cad570b073355c5c1c8d570beb3d55c7facb5570c1b3555c256c9557163b3955c211ca5571e473155c7d6c85570b3b3e55c571cb9572d593655c780c995727993a55c7d0ca95717133255c2a94895709a53c55c2d4cb1570ab93455c2de4915717a93855c7ba4103150ab8be2982ae10a240ab8b3e9fcae12065f2b84239bcae188e4f2b85239dcae17d6572b8ff599cae1836472b8b3d9ecae19f65b2b844d9acae3c764b2b85439ccae128e532b8bbd98caeb76a432bbc959f4ae134a5d2baa959b4ae11224d2b98d29d4ae106a08d4aa95de40cca5708a92295c22e41185792bb34582a52b25717c53495c7cb4925717a53895c2414a25716053095cb56482570c1b3f15c5decbc5717073715c5a1c9c570d473b15c2bb4ac5708c33315c59f48c571de53d15c2c74b4571fe90baa5a8ae2f8a4a2b8f969c8ae2e3a522b8436988aeb056422b867c9f0ae120a5c2b86029b0ae2c0a4c2b8f1b9d0ae132e542b8b4b990ae1a1a442b91a59e0ae1086670aac15c5f14d05779cb2415c78dce0571ff92815dbb2cc0571f252015c2a94ff972d592fe5c306cdf97093b27e5c5cecef970d472be5c7d0ccf970d0d23e5c8d2cf7970ab92de5c35ccd79708f325e5c5a5ce797093329e5c5accc797084321e5c32acfb971f6b2ee5c5dacdb97294926e5de44ceb970ca32ae5c2b0ccb9717c322e5c5de4132d79cb86b19672efd9669cb8b899272e3d8e71cb8ae39472e17d661cb860d9072e108e3078bf65c57f4bd970c2329c55bb2e1ac64ecbb5659db2e2e2656cb8afe99b2e3c0646cb84239eb2e17d65acb869d928c2d59709c72565c7face5970b3b251854b2e2f8a62cb8f9690b2e1ac67ccb8af19732e3e266ccb84be9332e2c9a74cb9c4b9532e120664cb85529132e134a78cb8bd29632e108e68cb86239232e148e70cb8b239432e17d660cb8ff59032e18367f4b850d97d2e1a766f4b867d93d2e3ff6774b868395d2e1ab6674b84fd91d2e3f8e7b4b8bbd96d2e158e6b4b8f0392d2e14a6734b8b1694d2e3d06634ba62590d2e15da7d4b8b8e9752e3f9a6d4b8b969352e3e5a754b85ff9552e3ffe654b858a9152e12aa794b84069652ea282694b85729252e3c6e714b86a19452e2cc6614b8b4b9052e18ba7e4b8afc9792e10326e4b91a59392e3b92764b8bd49592e1ae6664b85b99192e3ee67a4b858c9692e12666a4b85999292e1966724b86559492e1b56624b86359092e10d67c4b8fd69712e18fa6c4b84ee8207298971f2d3a25c7874a8975bb53225d0a742ba9444b8b4a9e12ed096584bbc60878dad09717c52425c7cb4e0970d632825c2144c09709052025d0e2cff1751532fc5c3384df17161927c5c2864ef1749212bc5c913ccf17171323c5d5f0cf7170beb2dc5c341cd7170aed25c5c57f4e7170c5d29c5c780cc7173fb50b3150e2e2f8a7d8b8f969762e10a26d8b84be9362e2c9a758b9c4b9562e1206658b84d29162e108e798b86239662e148e698b85f59262e3fd6718b860d9462e1a0e618b8fe39062e16367e8b856397a2e14a66e8b867093a2e2cc6768b84a195a2e6e360a18b345c7cb48d170d633d45cb564b5170c1b3545c5c1c95170aed3945c59f4a5177231048158a2e2f8a428bb3f99f22e19f25c8b8bd29b22e120a4c8b86029d22e2c0a548b93549922e712e448b96ac9e22e1836588b840d9a22e2ef6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e07846b9d81e186e560785409981e1b024607844b9e81e11c25a0785fc9a81ecff64a0784ab9c81ea80e520785769881e2e86420784a19f01e2d2e5c078f1b9b01e3c1a4c079f3e9d01e19ba39caaa03c7cb4c80f086d2203c2834f00f7ffb2c03c78dcd00f0cdd2403ce72ce00f200f2803c265cc00f09792003c317416f17ffb842897fee1a866ffb85d493fee3fca77fb8fea95fee7ea60890b3fdd2fec8ff70b553dfdc2c543f995bfb86009afeebe7a0c70a5fdc3004e7f70c7129fdc7cb4c7f7090921fdd312cfbf70a410576577ee2f8a6dfbbeed937ee19f275fb8bd2957ee114a65fb8b52917ee5ab279fb860d967ee163669fb85ad927ee2e7671fb84bd947ee2ef661fb86a3907ee158e7efbaedd97beebcf66efbac7d93bee15b276fbaa7d95beed5f666fbb5b591bee2f6e7afb84bb96bee3bee737ab57dc7cb495f70b6d397dd33eca5f77cfb317dc239c85f70c17287d5f3eeb6f65cfb846b9b3ee186e5a7aa67dc299ce9f70a572dbd553ee2f4e64fb8bcb913ee136e78fbadbd93cd2b1f70897347dc7c9c91f70d37387dd6decbf2950fb8600983ee3e5a40fb84289fdee15b25f7bb9bd9bdee16da4f7b84369ddeef6f6577b864099dee1302477bbc3d9d16af6f75a7b2dbdd9d44d6f7208125bdd59ec1205737b860094dee3e5a637b86b190deed6d67d7b8593975ee2e2e6d7b85c0935ee2cda757bb3a8955ee4102657b8481915ee4f32797b9622965ee2e6e697b8603925ee17d6717b8f63945ee2e26617b85a9905eedfc27e7ba1dd87fdabcf70c01373dc7cb49cf71f653b3dc239412a9567b8f96999ee1ac6467b8bce9e9ee2bfa7c5aad3dc3004d4f70c71253dc7cb4e4f70851293dc5904c4f716d1213dc7b44f8f70a812e3dc3604d8f74e6b263dc21b4e8f7487b2a3dc2a5cc8f76fe1223dc78dcf0f743bb2c3dc2384d0f7085d05aa521ee1ac6707b93cc941ee108e607b8b23901ee17d67fbb850d97eee3d8e6fbb8f0393eee2e2677bb869695eee2ea667bba1dd91eee3c6e7bbb8ffa96eee10a26bbb847092eee469673bba9f194eee8a3263bb847c96a6a877717c53eddc781497b55dbb8be29b6eefd764dbba35d9d6ee2f2e55bb852b996ee11ae45bb861b9e6ee112e59bb84ab9a6ee15b249bb93979c6ee6cfa51bb8f1b986ee3c0a41bb9f3e85a5afd7717a72f5dc299cdd7708e7275dc305ced771f272b5dc259ccd7743db174c51aeecea27abb904096aee19fa6abb848192aee4f3272bb8b3e94aeed27662bbb65d90aee163e7cbb8bb7972ee11be523ab65dc21c4997709633a5dd02eca9771e8d325dc363489770c9f3c5dc7c3cb1770ad9345dc2ed491770d91385dc24d4a1771fcb305dd94ec105540bb84009fcee2e5a5f3bb59d9bcee1aca4f3b85b29dcee121e573b85da99cee15b2473b86c89ecee62825b3b912585f2ad6770871259dc258ce677523b299dc7c14c6770c85219dc583cfa770ad92e9dc2ed4da770d91269dc2d64ea77098b2a9dc362cca770b33229dc7cccf2770aab2c9dc81ac4ad5693b8b96924ee12c6713b86b1944ee2e06613b8f81904ee3bee7e3b84af978ee2bbe6e3bafca938ee176a763b8afe958ee2e26663b86c8918ee3d8e7a3b85f5968ee180e6a3b8696928ee3e9a723b8bfa96fc2a47717c5311ddcf6c8477783b3e1dc21dcb8771e4f361dc2c3c98775f953a1dc3364a8776be9321dc2f7c88771e052ded5e0ee9fb6583bbfed9a0eebf2a483b8b8e9c0ee11b2503ba01d980ee61f60b8ea01dc5fd4b3717fdb869b97f6e2e6e6fdbb57587fda9fb717c53bedc7814afb75bdb33edd7e548fb70d373dedd0f6c2e6d5bdb8f969af6e173a4bdb86618218ae7b70d0f29edc5c7cc7b7164f21edc2b64d2e97ddb86009776e3e5a6ddbab6d9376e3cca75db8fb29576e11ca65db8b339176e2cae79db84b79676e2d3e69db84af9276e1a1e71dbbdb99476e15b261db84aa9076e2e3e7edbb76d97b6e91e6701cb76dc82049db727993b6dda5d42c9d56db860099b6e3e5a46dba8ad9eb6e3d925adb8ae49ab6e164e4adb8b8b9cb6e136e52db8bdb98b6e12ee42db8efb9f36e2d025cdb85c09b36e16da4cdb869b9d36ef6e654db856c9936eceb644db843b9e36ee1b658db90409a36e4f3248dbb4ba85cdae1b70d63286ddc074c1b7179b206dc216cfeb70beb2fadc786cdeb70bc727adc5c4ceeb757c32badc9cbc3fed675b86b191d6e10a27b5b8b4a96d6ed2b66b5bb80e92d6e2f36735b842d94d6e17d6635b8f0d90d6e1a367d5b86039756e108e6d5b85e39356e11c2755b8f019556e1206655b8b899156e2eaa795b8f6a9656e11a6162cb4adc820492b7517538adc9e642e6d515b8f969856e1ac6415ba8a99f96ec2365e5b8b8e9b96ef3964e5bb54d9d96ee736565bafcd9996e5ab2465b860d9e96e16b65a5b8bbd9a96ee8b64a5bb3a89c96e4102525b8bce9896e2bfa425b84819f16e12aa5c5b8b899b16e3daa4c5b90d187b1ae8b70c012a2dc31c4c8b717e1222dc2044f0b70c112c2dc5e9cd0b70a67242dc239ce0b70c17282dc3204c0b71f27202dc785cff374b9b183257e6e2f8a6f9b84d293e6ecd46779b8bd395e6e14ce679b847391e6e182e7b9b8f9396e6e3c2e6b9b974c92e6e15b26fe0b9cdc3004a7370c7131cdc5f14873716d13ecdc7b44bb37179736cdc295c9b3708d73acdc30dcab370a8132cdc36048b3708973ccdc78dcb33717f934cddc66c93370aa537655c66e3e5a519b84289866e5ab2419b860d9fa6e2e765e9b8bbd9ba6e11c24e9b86869da6e16aa569ba9f199a6e4696469b842e9ea6ecb964518ad4dc5f0c132d6a9b86b192a6efa36729b8b8994a6e3d8e629b85f590a6e1b767c9b86039726e108e6c9b93cc9326e11b2749ba38d9526ec136649b8bcb9126e14ae789b846b9626e186e689b844b9226e3c6e709b84ab9426ed4aa0a96b04dc31c4813717c53f8dd0c6cbe372519378dc34b49e371e493b8dc5994ae375109338dc361489e1471b8bd39ec6e14ce5b1b84739ac6e182e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb380bc7faca02f0c1b300bc286c802f179b3ff3c33ecbfcf0d0737f3c7b1c9fcf08273bf3c226cafcf09fb33f3c2a1c8fcf1fc73df3c2c6cb7cf16db35f3c5eec97cf171339f3c2364abcd53e78f7298f9e1a520938a1f3c7cb4fbcf485d2ef3c86dcdbcf478d26f3c3474ebcf1e4d0aea5579e18e265e78be29179e3e5a79e7b9b39679e15da69e78b769279e2cfa71e7be739479e6cfa61e790079079e106a7ee7926b97b9e15ca6ee7aef593b9ee03a76e7846a95b9e2baa66e78f2691b9e105a7ae7848496b9e3b8a6ae78b6992b9e2cca72e784d194b9e144662e7858e90b9e8f1a0a0ebe73c2004b9cf172d3673c2fe499cf234b3a73c35cca9cf1f733273c24cc89cf0cb33c73c78ccb1cf0cab3473c2c2c91cf15cb3873c81aca1cf1fad3073c2fa481cf1de93fb3c7854becf096937b3c91ac3f294f678b969dd9e1ae657678fb999d9e1266476786599ed9e19565b6785859ad9e40d64b67989287eb2e6cf50671e5854d9e19fa7966b1b3c2fe486cf234b3eb3c35ccbacf1f7336b3c24cc9acf0cb33ab3c78ccaacf0cab32b3c2c2c8acf206b11555e59e11b259678b969a59e9b72496785da9c59e1b225167a8d388e6ac2cf0c0120b3c21c4fccf09632f33c5864dccf08192733c2284eccf1ee92b33c2504cccf0b792333c3504f4cf16312d33da19cd4cf0b252533d519ce4cf09b12933c2f44c4cf08f12133c33ccf8cf1ef32e33c24ccd8cf16b32633c2bace8cf0ceb114d5519e1002646786b99119e53c2786784999619e152232d2b433ccb8490cf2c113833c2a4453c150679fd59819e9b724067903597152ff4f0c0f2fd3c57e44ffd6fa7863893e9e3e5a77a79b3095e9effda67a7857691e9e12127ba78b3e96e9e41323520b5d3c3004974f0c7139d3c5cb4a74f0a4131d3c5904874f1ff13ed3c5e5cbb4f0a5736d3c235c9b4f0c373ad3c255cab4f652732d3daa9c8b4f0cfd3cd3c2ed4b34f0d9134d3c2364934f239b38d3d36e4a34f095130d3cd9f4834f0c9d3f53c8d2cbd4f0a733753c20946d054ea78f969da9e3d8e56a78ae399a9e17d646a7860d9ea9e108e5aa78b8396652d54f17c52553c7cb4e54f0d632953c780cc54f08472153c311cf94f0a472e53c591cd94f0beb2653c7face94f0c1b2a53c286cc94f0cfb2253c341cf14f1ec72c53c27ecd14f0bfb2453c5eece14f0aed2853c5c4cc14f167d2053dac9cfe4f08a52f93ddc9c19196f278fe893c9e16621f00bb93c5f14ae4f17a33393c24148e4f61273d93c225cb64f0ad937c65ac9e9a4e4b27ae939cc9ed24e5327846c98c9e191a432785119f49eaa4e0996ae93c5f14da4f45870b325349e2f8a75278ae29149aaa4f367d10075949e2e3a5126a293c265cf24f200f2c93c23646cf969278be29249e154a712786169849aa24f08d926dc5849e3c06412794748e842fc4f0c012f13c7cb4dc4f0d632713c578cec4f097d2b13c5934cc4f5bfb2313cc824f44f09032d13c211cd44f0c472513c291ce44f16472913c2facc44f1feb2113c306cf84f0a1b2e13c77acd84f179b2613c576ce84f1ebb2a13c33ecc84f0d072213c7a1cf04f089b2c13c316cd04f0d5b2413c7f6ce04f1e3b2813c31ecc04f09fb2013c7f1cff8f0b1b2fe3c2fecdf8f17bb27e3c781cef8f77472be3ded1ccf8f0b6d23e3c5c74f78f086d2de3d8f1cd78f701d25e3c2a04e78f1fe529e3dd4acf2b963c78be290f1e125a7dc7bae39771e2d4a6dc785299371e3f460c8cbae3c3004ab8f0c7132e3c5f148b8f62c73ce3c2a04b38f0d8134e3c2bc4938f15f138e3d071ca38f0d8530e3c7c94bc2941c78be29fb1e10a25ec785299bb1e2cca4ec78ff29db1e3faa56c7844899b1ed58e46c786469eb1e1a865ac785d48fd4ad58f08512563c3384e58f0a192963c23a4178962c7860090b1e18e27cc78be29731e99d26cc785299331e2cca74c78f249531e121264c7a8639131e128278c78ff29631ef2ba68c7846a9231e116a70c7976097d1aa18f0c013063c2c44818f1fd53fa3c7f0417115f47844a9bd1e2cba4f47857482f12ee8f0c012ba3c7cb4ce8f1f6523a3c3394f2b97b478f9696d1ec68e6b47852b92d1e2f6e7347b80e94d1ebb0e0aecb1a3c7cb4868f75473ea3c5e5cba8f09b736a3dc0749a8f7d8705765d51e1802554786389951e3e5a454784289e51e970e59478b649a51e139249478ae49c51e2e2e514784bb9851e3bee41478b409f91e2cda5e47843b9b91e79624e47b80e9d91e15b2564784969991e99d2464785299e91e13325a478f419a91e3fca4a478b9b9c91ef2ba52478fea9891e11aa424784489f11e139a5c4785449b11eb08e4c47867c9d11e3f4654478ffb9911e19ba44479a929e11e43ea338aac23c5f14d08f16652423c22e4e08f0bc52823c22dcc08f0db92023c27e4ff0f0bc92fc3c2e14df0f33c927c3c81acef0f2da52bc3c782ccf0f090b23c3c24ccf70f0b332dc3c5e2cd70f0a4b1ce452e1e3e5a7387857694e1efb0e6387b80e90e1e186e7986bec3db61cbb0f4ce932c35b61e2f8a4d87aac39d61e2d4a6586aac3d161ccb0f3ac105295161efa2617c4bcc3c3004b30f17c534c3c7cb4930f085138c3c2694a30f17a530c3dc074830f0a533f43c235cbd0f0a813743c36049d0f09573b43c7a0cad0f17433343c24748d0f09433d43c3384b50f16973543c78dc950f16193943c57e4a50f08973143cf9f4850f0cdd1fe15f21e18025c8786389b21e2f8a4c878f969d21e1ac6548784289921e98d64487aefd9e21e2bc658878f899a21e12fa48878b269c21e712e508784819821e1a92408785a49fc1e154a5f0784d29bc1e2f4a4f0784239dc1e188e5707852399c1e2c8e470785f59ec1e3fd65b07860d9ac1e14364b078bcd9cc1e2bb65307869d98c1e19f643078ffd9f41e1a0e5d07844d9b41e1ab64d078fed9d41e18f6550784fd9941e3f8e4507858d9e41e2ef659078f039a41e14a649078b169c41eb7f6510784849841e148241078b209f81e2da25e078f689b81e2f2e) (ReplayFast.packedGroup 6 0x43f7845b9f7de100a0d78aefbdd7dcdbef0bfd26bb537de13520d98bafbdd5dccbed55f78f8882422cbef4ef722fbc21dcf3ef7ef70646567de4a960b6ab4fbcda9493ef1f3316f05c7de1ac651f78603987de108e41f791d4824b2fdef1f2d2f7bc77ecddef7b4d05fd53bde176a76f7a37b95bde3bee66f7bc6087fda8def62f73d7bc305cb5ef1e17357bc236495ef3fab397bd36e4a5ef21c92e2a58bde3e5a42f7b3519f3de11b25cf79fd59b3de4d364cf7abbb9d3de6cfa54f791a5993de19f244f7a30b9e3de2cfa58f7907082bb2d1ef0801247bc21c4e1ef1fd1287bc2f44c1ef08f1207bc33ccfeef16f32fbbc24ccdeef1f3327bbc29cceeef17331d0255dde2e5a6777b9bb91dde135a7b778aff96dde131e6b778bfc92dde19ba6c78b9bbd8ddca6ef506705c758dde43924377ae2a9f5de18aa5d77b83c90722daef28e90f01535de5e121e02babbc21c4aaef17c532bbc258c8aef1e8d3cbbc2634b2ef0d8d34bbc239c92ef097738bbc26fca2ef08df30bbc7efc82ef66a33f3bc2ed4bcef1ff9373bc36449cef58773b3bc2544acef1651333bc33648cef0ad93d3bc2844b4ef0d4f353bc7c3c94ef0b7d393bc9e64a4ef4617313bc211c84ef0c473e3bc5814b8ef0beb363bc7fac98ef0c2f3a3bc33eca8ef09fb323bd3f6488ef08d53c3bc2b9417a958778b969a1de14e648778f399c1de126650778f99981de2f96407786559fede13965fb78b1a9bede43924fb7862a9dede142a2b90abdbc21c4cf6f17c523dbc258cf76f0d632ddbc2c8cd76f593725dbc7a34e76f098d29dbc3634c76f08e721dbc25dcfb6f08df2edbd9a8cdb6f4ea726dbc5c4ceb6f67372adbc7c3ccb6f0ad922dbc2fe4f36f77372cdbdfcdcd36f0bb524dbc3054e36f653728dbd9adcc36f1e0520dbc2814fd6f0c2f2f5bc36bcdd6f3e7d275bc7cc4ed6f0d732b5bcfcf43de966b7863891ade2f8a7ab78f9696ade3c066ab7842392ade188e72b7852394ade17d662b78ff590ade18367cb78bcd972de19f66cb78683932de13f674b78563952de11aa64b78576912de18c678b78b3e962de3c3a68b785ea922de2baa70b784c4942de105a60b78484902de3b8a6126bf9bc5f14be6f1ecd379bdf45c9e6f1dc537d35dcde15865737851199d12ce6f17c5239bc2414f66f08352d9bc7cb4d66f4617259bc2ed4e66f0c15299bc2df4c66f167d219bc353cfa6f0aed2e9bc3364da6f0d07269bc2facea6f08472a9bc780cca6f0cfd229bc28d4f26f2d1b0be5564de2f8a69378f96924de1ac67137ad4b944de10ee613784b3904de2bbe7e37a753978de7d126e37b351938de2e2676378b29958de88ae6637b5eb918de161e7a378482968de5fe26a37a30b928de2f7a723785be948de2cfa62378f27908de15da7c37866c970de1a0e6c378583930dee7da743785f5950de3fd6643786c2910de3e4a78378603960de108e68378f23920de118e70378fad940de167660378f01900de16a67fd7846997f5e18c66fd7b7d393f5e125a77d78f4195f5e198667d78bc491f5e109a7bd78f9c96f5e16726166b5ebc200497af17c539ebc258ca7af0ad931ebc2fe487af234b3eebc35ccbbaf0b7336ebc5dcc9baf1f733aebc24ccabaf0b3332ebc7ccc8baf0cb33cebc78ccb3af0cf334ebc7c2c93af1e8b38ebc5e2ca3af1e4b30ebc32ac83af1f6b3f6bc292cbdaf162b376bc79cc9daf0b0b3b6bc278cadaf78d7336bc780c8daf7f573d6bc211cb5af08a5356bc781495af17a3396bc2faca5af6127316bc7f3c85af0cfb3e6bc20b4b9af0831366bc290c99af1f853a6bc24e4a9af08d5326bcaa8489af082922815e35e1ac658d7867e9a35e11a648d7b7d39c35e1b2250d7a2c49835e2f1240d796f082462feaf0c712fabc5f14deaf172d27abc7cb4eeaf1e032babc211cceaf0c4723abc291cf6af16472dabc2facd6af1feb25abc306ce6af0a1b29abc5e6cc6af0cfb21abc341cfaaf09fb2eabc2a1cdaaf0ac726abc781ceaaf08d52aabc2bb4caaf16ed22abc59f4f2af1fad2cabd795cd2af0c6324abc7874e2af0bd528abc5754c2af098920abc20b4fcaf28f904845795e10e26e5786b19395e158676578ba99595e1346665785119195edf4e7a5784969695e3d5e6a578bc49295e109a72578f989495e3cd2625784789095e2bd27c57863c9715e17a26c578ee49315e2bb27457858e9515e148664578572823d288af0c713c2bc5f14b0af172d342bc7cb490af0bfd382bc7b34a0af1e03302bdbe9c80af08473fcbc311cbf2f164737cbc33c49f2f1dc53bcbc2facaf2f1feb33cbc286c8f2f7d173dcbc59ecb72f15fb35cbc341c972f0a8739cbc5eeca72f1e0731cbc5e8c872f09a33ecbc288cbb2f312136cbc2bb49b2f092d3acbc5994ab2f1eaf32cbc33548b2f16ed3ccbc59f4b32f0b1d34cbc5be4932f200f38cbc7724a32f7c4130cbc35cc832f1f733f4bc2c3cbd2f0933374bc32cc9d2f0ad93b4bc32acad2f0b0b334bc7eb48d2f15e93d4bc327417d15a978be29aa5e1ac64a97b68b9ca5e19f252978f0298a5e120a4297aa4b9f25e2e265c97a7539b25e3bee4c97869b9d25e15b26366aa4bc258cc92f1653224bd0c5cf12f098f2c4bc303cd12f0bb5244bc20c4e12f7fa7284bc3054c12f1fb1204bc3364fe2f1e252f8bc35ccde2f0b73278bc7dccee2f09332b8bc2cccce2f0cb3238bc7dacf62f0c0b2d8bc292cd62f15cb258bc278ce62f0b95298bc290cc62f16e529f350c5e15b227febe8bc2ff4ba2f1ecd30935b45e2e5a4d17ba0b9d45e182e55178efb9945e155a451784d69e45ecd465917841a9a45e176a4917a88b9c45e15b26a88a88bc2ffcc22f098f208bd185cfc2f0b7d2f0bc2b3cdc2f0cd9270bc8e6cec2f16dd2b0bc5eaccc2f3a7d0fd55185e3e5a7a1784819685e108e6a1786239285e17d672178ff59485e19f6621786839085e11367c1784fd9705e3f8e6c17846a9305e87ce0aecba0bc358ca82f5367320bc780c882f08473c0bc311cb02f0a47340bc591c902f)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76ef863795bbe891e234ab377ca5248ddf09330fb55ebbed65a0908ad77c5cb4d5df09632577c7c3ce5df098f2977c2e3cc5df090f2177c583cf9df234b2e77c35ccd9df08f32677c24cce9df16b32a77c32acc9df1f6b2277c5dacf1df6fcd0fd6563be18e268ef8f96923be12fa70ef8b26943be120660ef8423903be188e7f6f852397dbe2c8e6f6f85f593dbe3fd6776f860d95dbe1436676f8ef591dbe2f367b6f867d96dbe1a0e6b6f84fd92dbe2ef6736f8f0394dbe15da636f849690dbe3bca7d6f8fea975be2baa6d6fa94e935be11aa756f86aa955be139a656f92d0915be1212796f8f888203ab2df1f2d34b7df89c92df6ba738b7d1d3ca2df0d6d30b7c2db482df171d3f37c21b4bcdf67053737cfa249cdf574f3b37df33cacdf67cf3337c259c8cdf176f3d37c237cb4df15df3537d9a8c94df08d93937c5f14a4df78af3137c2c3c84df686f3e37c57f4b8df1e033637c291c98df0c1b3a37c2feca8df0c8d3237c241488df485d3c37c3614b0df1f2522425a1be1002486f8f969c1be1ac6506f8b89981be3d8e406f84e39febe489e5faf85f59bebe3fd64faf84ad9debe1b7657af842399ebe118e47af859d9eebe13765baf8f019aebe4f324baf85ce9cebe3c9e53af86c898ebe8d5e43af85ef9f6be3ff25daf90929b6be3e664daf8b999d6be2ee655af8bd8996be3f6245af8b189e6bea35e59afa4d79a6bede4e1eaea4d7c5f14e35f0c050fbc546be100261af8600906be2f8a7eaf845297abe14326eaf840c93abe138276af84a095abe184266af8fe887c028d5f0c013d57c5f14b55f09053557c2864955f08193957c318ca55f09c13157c5ea4855f17393e57c7ce4b95f09413657c5994995f1f213a57c5de4a95f1eaf3257c2f14895f7ea910075e2be18e258af86b19a2bec65e48af8b899c2be3d8e50af84e3982be178e40af85f59fcbe3fd65f2f8f0d9bcbe180e4f2f84239dcbe100e572f842d99cbe4f32472f8f279ecbe17f25b2f86c89acbe44ea4b2f8bc49ccbe1212532f8fe68d482c65f0c712197c5f14fa5f09632e97c358cda5f16532697c57f4ea5f1e032a97c211cca5f0c472297c291cf25f16472c97c2facd25f1feb2497c306ce25f0a1b2897c5e6cc25f0cfb2097c316cfc5f0c7b2f17c27ecdc5f0bfb2717c781cec5f08d52b17d6634cc5f0bdf2317c308cf45f0bf92d17c8d2cd45f0d732517c5dcce45f09332917c7cccc45f1f6b2117c79ccf85f09e32e17c3644d85f0a512617c2844e85f6bcf2a17c3004c85f0c712217c5f14f05f61272c17c20b4d05f15cd2417c5f54e05f1dd52817c2424c05f0b7d2017c7f94ff9f1fc12fe7c793cdf9f0b8927e7c3114ef9f16a5224255f3eb59e0908b3e7d2f3c8f9f0c1f3de7c2ed4b79f08d93a945af3e15a64acea5e7c2364e79f7dcf29e7c26fc9a5163cf86c890f3eb0ee0950bee7c5cb4bb9f0bff36e7d36e49b9f0aad3ae7c2ed4ab9f69cf32e7cd9f48b9f239b3ce7c8d2cb39f0bf93b0b5a73e3ff249cf9b3e9c73e2f6251cf8fd89873e100241cf84389fb3ed1ee5ecf8fe89bb3e3f124ecf8f189db3e66961f00ab67c7c04cd9f1e112367c7f4415817acfa0a185a8ab59f0b7d3567c7c442fa94acf8ee288e82e59f1de92967c2fa4c59f0c692167c5f243e017ccf86389733e2f8a6ccf86b19333eb64a74cf8efe9533e3c0664cf84239133e148e78cf8b239633e17d668cf860d9233e143670cf8bcd9433e3d8e60cf85fd9033e3c0e7f4f8b8997d3e3d9a6f4f9a9093d3e1212774f8ee292522ae9f080133a7dad3c2e59474f84009ed3e2e5a5b4fbca79ad3e12ca4b4f86b29cd3e2eca534f8f3798d3e193e434f8b009f53e163e5d4f846c9d53ada9f0b5f26a7d3f64179d754f84389553e3ffe4778b2a7c35cc8a9f3f3d0afa5e53e1802594f8f969a53eab1e494f8fb29c53e19ca514f8b339853e12de414f8b4f9f93e12be5e4fb92785c7adc9f0cf32727c5bccec9f1ef32b27c24cccc9f1f332327c5accf49f1e6b2d27c5aacd49f0ceb2527c87246785724f8b969493e176a624fb2279093e1a4a7c4f84129713e47366c4fa6dc9313e3e3a744f864e9513e1b225ea0b227da13c889f0b7d3c27c593cb09f0cd913ff5a13e18e2484f84819c13e108e504f86239813e17d6404f8ff59fe3e2f365f8f84fd9be3e2baa4f8f85ea9de3e109a578f8f2699e3e1422478f84849ee3e2f125b8f84389ae3e46964b8f86b99ce3e16e6538f9b3e98e3e1266438f85999f63e3c4a5d8f86799b63e2be64d8f84789d63e17a20c88aac7c21c4cb1f1f2d22c7c258cf31f0d632cc7d043cd31f1f0524c7c2214e31f0c8528c7c5e9cc31f09b720c7c307cfd1f16712f47c25c4dd1f176f2747d3a9ced1f66a32b47dfbdccd1f17132347d6634f51f091f2d47d0c3cd51f5b0f2547c240ce51f08472947c2facc51f0d072147c2bb4f91f16ed2e47da23cd91f7f372647c2b0ce91f0a232a47c22bcc91f200f2247c7cc4f11f0d732c47c9b0410f1688f85da9223e8e1e708f8b079423e15b2608f86c89023e9ece7f0f84a897c3e2f626f0f8fd893c3e14e6770f8b9895c3e3fa2670f84998b0028e1f17c53d87c24148c2d5b0f8f969ac3e16fa4b0f8b3e9cc3e109e530f857698c3e19b2450ea187c33e4fa1f0d252e87c5be4da1f08af2687c288cea1f7f372a87d243ccd6d650f867e9443a8a1f0d073c87c2facb21f08473487c780c921f0cfd3887c2ed4a21f0d913087dba8416b1410f86009f83e2f8a5e0f8f969b83e1ac64e0fabdb9d83ebbee560f99049983e2e26460f8f639e83e138e5a0fa7539a83e17d64a0f8ff59c83e3d92520f8ae49883e12ee420f8efb9f03e10ee5c0f8ffb9b03e1a364c0f84239d03e1676540f9e589903e1206440f93cc9e03e15b2580f8bfc9a03e19ba480f8bde9c03e2e6e500f92529803e6d4a400f8f999ffde43ea5ff78f399bfde2d164ff786c59dfde3e9657f7847599fde529247f78b519efde15865bf79ba49afde3e8a4bf78fe29cfde118a53f7900c98fde156e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44ffabbf9e3fe9afe58ff85f49a3fe3c1648ff84859c3fe161650ff8499983fe166640ff86599fdfe2c565f7f8fb99bdfe2eea4f7f8bd89ddfe3fa270c4abbfc5cb4ceff537f23bfc24ccf6ff092b2dbfc370cd6ff16f525bfde2fce6ff169d2cfb54dfe2e5a637f8f0590dfe3cd67d7f8ef4975fe153a78beb6bfd65bcf90d4d7f8b969d5fed2fe557f8fd6995fe1956457fa8629e5fe1266597f8fe88d182d2ff172d24bfc7fb4e2ff0a2928bfc35d4c2ff0a2b20bfc58acfcff09332f3fc2cccdcff2c01273fc2dccecff17310bd8559fe2e5a667fa42f919fe917e7a7f85af969fe171e6a7f8aff929fe4696727f86b9949fe16e6627f8bb9909fe3ee67c7f8499971fe16666c7f8f99931fe1966747f8f19951fe19e6647f8655911fe3d66787f8b15961fe1156687f8fa5921fe1616707f8fd6941fe997e607f9155901fe10027fbf8b9697efe12c66fbf8bff93efe3ffe77bf8ef695efe2bda67bf8af491efe18d27bbfa1df96efe3e026bbf8fe892efe158273bf847a94efe2c2263bf854982932877f08013edfc21c4bb7f096336dfc5ffc9b7f1fff3adfc31a4ab7f1f0132dfc7f448b7f0ac13cdfc23d4b37f1f0934dfc23c4937f0a4d38dfc5b14b97d51bf8400986fe10e241bf8b969fafe12c65ebf8bff9bafe3ffe4ebfb65f9dafe3bda56bf8af699afe2bd246bf8b349eafe3e025abf8fe89aafe15824abf847a9cafe3e1252bf847898afe149a42bf86629f2fe15265cbf8f4985c92d97f54bf0400532fe2e5a74bf84f6923e2a97f1de9325fc2fa4897f166918555e2fe194658bf85519a2fe7c522928a45fc21c4e17f172d285fc258cc17f17ff205fc7ffcfe7f453f2f9fc5eb4de7f0b03279fc7c0cee7f0aad2b9fc2d8cce7f234b239fc2dccf67f17732d9fc2cccd67f1f33259fc2b2ce67f162b299fc22acc67f1e73219fd34fcfa7f17752e9fc2934da7f1f091a82534fe2ffe753f8fff954fe17a2653f8fe8919628a7f08013c9fc5cb4b27f5adf349fc2594927f0d65389fc5d94a27f1601309fc7804827f67ef3f1fd60fcbc7f0d73371fc5dcc9c7f09333b1fc7cccac7f092b331fda8fc8c7f0aaf3d1fc7cc4b47f17c30afa5a8fe2f8a4a3f84029c8fe424a523f8527988fe16fa423f93cc9f0fe148a5c3f84239b0fe188e4c3f8b239d0fee7da543f85f5990fe3fd6443f850d9e0feffda675eac1fc21c4d07f17c5241fc258ce07f200f281fc5ec4c07f1fb1201fc2abcffbf16312fefc34c4dfbf0bd127efc2014efbf2c012befc23c4cfbf093323efc2bccf7bf1ef32defc2d2cd7bf0a2b25efc7cace7bf1e6b29efc2cccc7bf16b321efc27acfbbf0ceb2eefca524dbbf55df26efc360cebbf3a6504f15577e2f8a65df8f969177e12c679df8bff9677e3ffe69df86519277e1aea71df85619477e149a61df8f899077e3d267edf8b9297b7e3e8a6edfade293b7ee2ba76df8b3295b7e3c0666df86dd91b7e3f3a7adf85f58fe42b5bf6b5f356fc5cb495bf234b396fc35cca5bf08f3316fc24cc85bf16b33e6fc32acb9bf1f6b366fc5dac99bf1fad3a6fca524a9bf501f326fc5f0c89bf0a0f3c6fca4a4828558df91a59a37e1ae648df84799c37e8a3250df84999837e2d6640df86559fd7e3ed65f5f8bb59bd7e52524f5f94a49050aeebf17c52bafc20146d15675f8aed91d7e3fb67b5f8bdd96d7e1a32745eb5afc31c496bf17c539afc5cb4a6bf096331afc358c86bf234b3eafc35ccbabf177336afc23cc9abf499f3aafc24ccaabf1f3332afc5acc8abf0cab3cafc7dacb2bf212534afc5dac92bf1fad38afca524a2bf080f30afd407c82bf27993f2fc2b0cbcbf1ec3372fc211c9cbf0c473b2fc278cacbf0beb332fc7fac8cbf1f133d2fc5e6cb4bf0cfb352fc7b1c94bf0827392fc27eca4bf1713312fc571484bf25713e2fdf45cb8bf082d362fc573498bf08d52be75d17e18e2545f8be29917e100a445f85229e17e2cca585f85cc9a17e138a55f6a42fc21c4e0bf172d282fc258cc0bf17ff202fc7ffcff3f1e6f2fcfc307cdf3f167127cfc25c4ef3f17632bcfc583ccf3f091f23cfd267cf73f17b12dcfc7ec4d73f173125cfc7f44e73f50c529cfcb004c73f1fad21cfca4a4fb3f09332ecfc5e0cdb3f1e0b26cfc28aceb3f1f2b2acfc79accb3f0aa322cfc2fa4f33f0a4d2ccfc33d4d33f1fed06ba5267e1ae6719f8fb99467e1266619f86599067e3c667e9f865597a7e16166e9f949488aaa9d3f08713b4fc5f14ad3f0963334fcbfc48d3f25a13d4fd7aa4b53f0cf9354fc5814953f0c05394fdafbca53f67ef314fd927c853f1f053e4fc2214b93f08af364fc247c993f200f3a4fc7cc4a93f17c33c475927e2e5a449fa48f9e27eec3e589f8f979a27eb9fa489f8b379c27e1062509f86b99827e16e6409f8bb99fc7e12665f1f85999bc7e3e664f1f86799dc7e3e16571f8f4599c7e1956471f8fb59ec7e14965b1f8f399ac7e3e964b1f8fd69cc7e2c86531f846298c7e1b22431fb28f9f47e124a5d1f849c9b47e3b924d1f8f149d47e1832551f8fd489f82ca3f0963228fc9214f23f17252c8fc2464d23f1f85158d5247e2e5a711f84b19447e1606611f84419047e165e7e1fbf779787e46966e1f84189387e3f8a68b8bb0fc5cb4ac3f0963330fc8d2c8c3f0d733d0fc2dccb43f08f3350fc24cc943f0b33390fc5acca43f178b310fc32ac843f1f6b3e0fc292cb83f176b360fc7eb4983f29493a0fd407ca83f17c3320fc7b0c883f1dd93c0fc273cb03f09e3340fc210c903f0831380fc7e142c71501f8b969807e2d46401f84f68328affdf0a732ff7c79ccdfdf093327f7c7cccefdf1f6b2bf7c35aca61567ef840091fbe2e5a7bef84b296fbe2eca6d4eb5f7c21c497df096339f7c5a34a7df098d31f7c7efc87df0daf3ef7c30bcbbdf200f36f7c20c49bdf084329625d7be8d6655efa2f7997be118a166ea2f7d1accf3df5cfd2cf7c59bcd3df0d9124f7c35cce3df29e128f7c7cc4c3df093320f7c33345b157eef8b9697bbe12c66eef8b8193bbe1106) (ReplayFast.packedGroup 6 0xfac1c600aeb062e26dac1ce00a6b07f802eac18b32aab066a425138e560c5f15158327997960c240d65830a4f6960c59f52583097d7160f5005458373ed6160c7c9505831645209c7f3062f8abcc18552b7306134a9cc1fea0bb307a682acc1faa0b33079a828cc18638bd3061ac6b4c1ec60b5306171a94c18bc6b93062c5aa4c18f03b1306143684c18b23be3064f32b8c19e9282d3bb1830c714c60c358dd1837c875460c7a1591831fe34460c34356181f0c18b6082503618308016860c21c5218368df7060c7ec5418317b16060c274501831fd17fa0c2f457e8308316fa0c58c53e831dcf77a0fad055e831feb67a0c2ced1e830c477ba0c9e656e830c4f6ba0c92952e8338cd73a0c23c54e83292963a0c24c50e831e317da0c32bd76831f016da0c2de536830ac311c87ad063e5aab418f1db2d06128e8b41845cbcd061572b341848e87d0ba6830d6349a0c344dc6830b1351a0c8c658683701d41a0cbccc108dfd4185faaf507da82dd418bcfa7506b1be168ef6a0fd5055a8358df66a0c35bd1a830a9f33517d5063c1eb541844799a8baa8327994aa0c8494189de5418638a95061ac6c5418fc6a15064696f9418bb9ae5063e66d941c720a65079282e94193ccaa506424a0b4ee4a0c300512831f2d78a0c211d62830a4768a0c2fad22830c1b70a0c77ad42830d0760a0c5b6d028325a17f20c2bb57c8339c16f20c58653c83171d7720c23a55c830ce96720cb1c4ec3d8e418b3ebd9063bca2008db20c5f15ac831f2d4b20c358dcc830bff5320c23b58c830ced4320c320df4830a835d20c784db48309134d20c285dd4830a375520c287d94830dbf4520c25b5e4831eff5920c777da483be014920f9105c48317a55120dc0758483179b4120c2fadf88308475e20c231db88327994e20c240dd8830c635620c5b3d98831dff4620c7fe5e88394415a20fcc05a8830bf523596510764020d8ef220c300548830c716220ff20508830cf97c20fde0570831dff6c20c5c35308308637420c231d50830ac76420c5b1d10830beb7820c306d60830a1b6820c5e6d2083167b7020c581d40830a476020c7ded00830d2d7fc0c2cb57f0309036fc0c79353f031ed577c0c24255f03175567c0c25551f0309cd1f367de061002b7818438b5e062f8a9781fd40b9e061a1aa781e9c0b1e061b1e8781b46fbee063f62bb818bd8b6e063fa29b8185e8bae061062ab818b97b2e06100a8b818537bce061262b38185988ea03a70317c549c0c27a5c703160551c0c30158703172f41c0e8605fb0327995ec0c240dbb0316cf4ec0c5ef5db030b8556c0c34359b03083146c0c210deb031fb15ac0c35cdab030b734ac0c5dcdcb031f7352c0c23cd8b03093342c0c2ccdf3031f335cc0c32cdb30316b34cc0c33cdd303178b54c0c7dad93030a4b44c0c5bade3031f4b58c0c21ada303176b48c0ca525c30369fd0b9268606108ec1818523a06062c8efe8185f5afa061836de81850da7a063bd6ee818bbdaba063c0ece8192d0a3a06165af6818baaada06109ad6818572a5a061a1ae6818418a9a061086c6818fd8a1a068fb208f4fd40c5f1575030bf56d40c8d2d35030d737540c23cd550368df6540c24cd150316b37940c363d65031f6b6940c5dad250316057140c3015450329496140c5cbd050357fd05377f2061802bc818b96b7207ee029c8185fabb2062e1aac818effb32063ff28c8191a5bd2061ae6b4818bb9b520611e69481b46fb92061266a4818f99b12062d66848186c7be2063ed6b8818bb5b6206529298819092ba2062d9ea88193ccb2206108e88818523bc20617d6b081860db42063bd690818b6db82064b42a0819ce0b02062c3280818b94bfc063e52bf018b97b7c0612829f018421bbc063ed2af018651b3c063d468f01844e9d87bee030c715b80ee405ae03cd014b80c9e65ce0370355380c363d8e0383014380c34b5f6030b2d5d80c7935b603f3014d80c2425d6031e495580fe40596030dbb4580ef4041775f3018bcdacc063f36d30185f5a4c061836e301866da8c061af6c301840d9f88306030c077e80c581d7a030beb6e80c306d3a031deb7680c5b6d5a03177b3f107340618e28d018423bd4062c8eb50185f5b5406143695018bcdb94062f76a5018f03b1407f2028501c080834b3f2038a010be26e40618e2d9018be2a64063bfee901a06aaa4064e32c9019808a2406118ef1018563ac40617d6d101860da44062f36e10185dda84062c0ec1018b32a0406165afe018f248d8637c030c716f00c5f153c0308657700c2e955c0309d96700c7b651c030d8f7b00c5b3d6c030bf96b00dbf852c031dff7300c5c354c030c636300c231d0c030ac77d00c2fad74030c1b6d00c5e6d340316077500c2cb554031e4d6500cc03412118a018b32bc8061b0a52b4d900c2df5a4033d250b676480610ca66a2f100cb13d44030a196100cc3e4cf2582018b8e93a7bf803082d5e00c7b35b80308d50aea670062f8aec0186b1ab00615a64f36e600c247414a58c018be2bd0063c8ab4018b2688ac3a8031f2d4a00c2bb5c803171d245f6900612fa24b8e200c779415d984018438be00612c6b8018b46b60063d1a980184c6ba0062ecea8018f9fb2006137e88018f38bc0061ae25ffed800c2005a003172d4800c3305c0031fed1e24680062e5ac0018f19a000619567fffb65f87eb2bfff172d37ffdabfc9fff17833bffd95fcafff1fad33ffca4a48fff71ff3dffc24ccb7ff092b3eff5affef90e4bff93209cffe2e0e53ff9fc098ffe183643ff8fcd9c072fbff172d2effc370cdbff09f526ffc5cc4ebff16f52affcb004cbff169d22ffc7f44f3ff1de92cffc7ec4d3ff0b0b24ffc32cc3ee571ff8400947fe2e5a61ff86b9907fe3c167eff8fd897bfe3bd26eff8fe893bfe153a76ff8b4e95bfe12d266ff8f8091bfe1a667aff859996bfe1a5616f4b57fc7ffc95ff44ff397fc7d74a5ff2929317fc337485ff0cab3e7fc24ccb9ff0d73367fc332c99ff0a2b3a7fc7ec4a9ff0d75327fc7f442bc9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172d4e70c258dd9c30bff5670c5ffd99c31fff4670f7585e9c317ad5a70c2c0da9c317034a70c7c0dc9c308e35270c77dd89c3161f4270c257df1c30bbf5c70c23fdb1c30aad4c70c2d8dd1c3f8615470df21d91c316954470fe485e1c30bf55870c263da1c308d94870c7fe5c1c3234b5070c35cd81c30b734070c5dcdfec31f735fb0c23cdbec309334fb0c2ccddec31f3357b0c32cd9ec316b347b0c78cdeec30cf35bb0c7c2daec31e8b4bb0c2a2dcec30acb53b0c58ad8ec308ab43b0c31adf6c31e735db0c2c2db6c3176b4db0d34fdd6c3177555b0c21f596c30ca345b0c7dd5e6c30a4d59b0c2495a6c315e549b0c7c25c6c30cc151b0c294586c3169941b0c57a5fac309195eb0c59648b11dd61f230a75862d2aed61c6b0ab5862f3ecd61845f9e3031ac38e617ab0c35bd6ac316ef3c60755863e5a956186ddb9586ab2a17bad2b0c5f0d8ac322871007615861802f961d0b0ae5862cfad9618554a65861206e9618623aa586148ec9618ff5a25861836f1618f4dac587d682d1618b6da45861462e1618f608586342c31f2d60b0c2bb502c30d077f30c2fad7cc3169b6f30c58ed3cc31e477730c7d0d5cc335616730c32a419718e61846cbd986161ab661b6bfb5986151a9661854f89cbbccc31f015330c78c411e1c66185e887ec30cc30c017d30c7da574c30a196d30c7c843ef19a61866eba986494aaa619b52b29863e668a618f39bc9862d16b26186c5b49863e9692618475b89865292a2618438b098612c6826190fabf1862d46bc618f51b71866e929c618fe2bb1862d8aac618f62b318611e28c6196f0bd18613c6b4618488b518610b23bcaca30c347415d9e461ec30a918619bec4618f6fa11863edef861b6bfae18617ea7c86ec30c21c530c309637430f3e8550c30a8d6430c5a3510c31e8d7830c263560c309776830c5bbd20c30c9f7030c5a7d40c308bf6030c79c500c30d717fd0df21d7f43f9216fd0c2fd53f431f0f77d0c23655f430bf92fff73e8611b2f7a0c7d0c22a41331f7a18600ade863e5ad7a18ffca5e87c742e7a18b64a9e861b6ec7a18bdba1e861aeefba1857baee86f90edba185faa6e864696eba18bb9aae86d1becba18f99a2e867d62f3a18b6dace861836d3a19092a4e86148e715af1d0c300547431f2d61d0e0a8507431e657ed0c7d957b430ce56ed0c2dbd3b431e9f76d0c217d5b431e8166d0ddd1d1b437c877ad0c2fd56b43234b6ad0c35cd2b430b7372d0c5dcd4b4308f362d0c24cd0b430b337cd0c7ccd734316b36cd0c5e2d33430cab74d0c7dad53430a4b64d0c5bad1343176b78d0ca5256343e1a168d0c9e65234321250b27786862f8aa1a18b96b068612c681a186b1bfa8610a2bea18423b7a86188e9ea185f5bba863fd6aea18bcdb3a863d8e8ea1844dbda8613f6b6a1b80eb5a862e2696a18b29b9a8613c6a6a186c1b1a863d4686a18651bea86113abaa18be1b6a863f5a9aa18eecbaa862d5eaaa18ef6b2a863dda8aa1b8aebca868b7ab2a186c2b4a862f9e92a184c9b8a86148aa2a18b22b0a86109a3d08c150fa085f943eca15e50c35bdb9430a9f4e50c5e7df241eca18600ab28618e2cca186b1a32871a42f4a18542ad2862d0ad4a18f42a52862fdee4a18ff1a9287fe42c4a185faa12864696f8a18bb9ae2863e66d8a1eaa0a6286108ee8a18523aa2879282c8a185f5a22861836f0a18ef2ac2863bd6d0a18b6da42862ef6e0a192d0a82867382c0a186aaa0286f79a1618ff90eb4857e4309036f90c780d3e43167d4b907bc861a0eaf218443b3c8617d68f218f0dbdc8619b6b72186bdb5c862c367e20cb90c2005ce431f2d5390c34358e43d5414390c7ccdf64317335d90c5dcdb6431fb14d90c5ec5d64309d15590c20c596431fd14590c58c5e6431dcf5990c7c05a643eb414990c2cc5c6431feb5190c32bd86430adb4190c2cedfa430b7b5e90c2de5ba437e214e90c2e75da433e490b0d6b486108ecd21de808291b1a430c717a90c358d6a4389216a90fe4852a430b8d7290c5e354a4385216290e0c042c59852185fab9503f24366a35c90cfa25b2432c4f4c90cbfc5d24339c15490cc3e5924317e933c9624862f8af1218f96ac4861ac6d1218f5ea4486177ae1218689a84863cdac121918ca0487a682fe218423af886188ede218523a78862c8eee21e680ab88617d6ce218ff5a38861836f621850dad88617ead6218ef5a58862f36e6218feda98862db6c6218bdda18864b42fa2191a5ae8862c32da2186b9a688616e6ea218bb9aa8863b92ca218499a28861666f2218f99ac88619e6d2218fb5a48861496e2218fa5a88865292c221d210a08863e8afc218f92af0862e4adc21f610a7086424a08cef610c21c558430c716610c5ca518430b997a10c7c456843092f6a10c2425284317857210c5e2411e1a4218be2b10862cca842186c2be086424ab8218467b60862e529821a289824bbd0431f2d5410ff3059043b9c14410ebf05e04380215810f1f05a0431e6d4810c8c65c043168f5010f340580430bf52c6f6008618e2ffc186b1aff06171adfc18bc6a7f06111eefc1d260824b35f830c7167e0c358d1f830a857be0c5a156f831e856be0c7f8d2f832fe973e0c783d4f830bf5586071f061ac687c1be43bef0617eabbc1ac6fb6f0646969bc186b9baf062ee6abc18479b2f0612668bc18f99bcf062d66b3c18fb5b4f062ed693c194a4b8f070b82a3c18423b0f06188e83c185f5bf7063fd6bdc18683b77063d8e9dc18fe3bb707a802adc18b76b37062cfa8dc1ad77bd7062ca6b5c18f61b57062e2695c18651b970699d2a5c18b26b17063d060a52c2e0c9e65f383212504076e7061002d9c18be2a67062e5ae9c18f96aa7061ac6c9c186b2a270616caf1c186b7ac706153ed1c18bcfa4706f90ee1c185faa8706cfdec1c1e560a0706108efec18623afb062c8edec185f5a7b063fd6eec1850dabb0619f6cec18683a3b063d8ef6c184fdadb063f8ed6c18bdda5b063c0ee6c1ea00a9b0610dac6c18b3ea1b063bca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff97868c298561a30d916868c2e8521a31f017068c58c541a30ab16068c78cd01a30d337fa8c5ccd7ea30db96fa8c24cd3ea30b3377a8c7ccd5ea30d7367a8c582d1ea3098b7ba8c5bcd6ea30db16ba8c5da52ea30bd173a8cb3a42eb1a7518600b1d463e5a8751e1a8bed461432bb51866db6d462db69b5184edbad4617d6ab51860db2d463c368b518ef5bcd46148eb351847db4d46128293518f01b8d4617caa3518bce8355386a30c0141a8c7cb5faa31f9d5ea8c2975baa31e034ea8c211ddaa30a4756a8c2fad9aa30c1b46a8c77adeaa3177b5aa8c2505aaa30be506aa65547f9c2087ef2a8c2fac1a35a5518b4cb15462ba285518622be54611e2b9518b668278bb2a30c014ca8c5f15d2a317ff54a8d9c1592a33e8944a8d7aa5e2a3999158a8e8e45a2a31f4548a8c2a95c2a3a79150a8c206582a30a1940a8f6645fca31dc95f28c5e85bca309414f28c3085dca3c8515728f59459ca3ca514728c5d5deca30b3f5b28c7cfdf0c1d6518400a59462e5ae6518bffa99461192c65185bba19463f6efa51859bae94690bada51866ca69463c06ea51867eaa946176a544ee528c5ffd14a392517928c795d64a30adf6928c5b7df0c192518400b894610e2a2518bffb094730a282518ba8bf1463ea2bc51856bb7146192e9c51a42ebb14619b2ac518f01b314619fa8c5185dabd1461b22b451aa27b514612a294518539b91463ce6a4518499b11463e6684518505be1462ee6b8518bb4b61462df21eb0cc28c5ffdd0a3ff915428e7e443dddc8518400a214610e2f05184f0ac1463bc2d0518453a414619b2e0519c78a81461932c0518b39a014616660a8affc8c5ffd7f239f916fc8c267def219f918b96bbe4612c6af91fc30b3e46197a8f91855e98923ef2317ff5bc8c31fdaf231e7f4bc8c5d3dcf230cd952c869e463e5ac7918bffa1e463f3afb918f01aee4611b2db91a42ea6e4618feeb918f3faae4615cecb91856ba2e4616eef3918f77ace46133ed391859fa4e4615bee39186b0b1643472317c561c8c5ffd072316657ec8d9a8d7b230c7f6ec8c79fd3b230ae776c8c2b5d5b230b7766c8c7bbd1b23099f7ac8c2cfd6b23174f6ac8c2b7d2b230cd972c8c35854b2317ff62c8fe6450b23272f06bf7e646f396b99185fa936e3b32339610600666461ac6e99186ddaa6462f76c99185f5a26461436f1918f63ac6462c8e31b0e8c8c300523230ce970c8c597543230ca1050c706469d4e8191bf7bbfa4611b2be91ed48a7a43bd2325a1257667a462ffeee91987d82b7b5d231e0d2e2a73a463e5a8e9186b1bda462cfab69184beb5a4615da96918b89b9a461a0ea69186699b5db8d2309334348c32cdf5231f6b5d48c2dac4295da918ffca6a462c1aaa90f548cef141205aa918600b2a4618e28a918be2bca463e5ab29186b1b4a462ffe9291ea88b8a4619e2a29184e2b0a463c9282918b24bf2463b8abc9185d7b72462e269c918be1bb24612faac918481b3246108e8c918623bd246148eb49185f5b52463fd69491860db92463bd6a4918aedb124619f684918afdbe2461a0eb891844db62463fb6989184fdba246150ea8918fe3b22462ef68891868cbc24615dab0918ef2b424766229091c388b8247de22a0918aeab024617aa80918b5abfc461726bf118b8ab7c46163a9f1185e082503de231f2d5788c5ffd9e231f354788c3555ee2325a15b88c323dae233d254b88c5d3dce230b995388c26658e2316d5660061c461802fb118bffaec47f822db1184daa6c461282eb11abe6aac46191ecb119e92a2c462e9ef31184d48266366230c016988c358d262317ff7188c2145462308d56188c575506230bd57e88c36457a230b936e88c28453a230b1d7688c2f055a2308916688c7aa51a23162f7a88c210d6a237fef05287544618e295118be2b94463e5aa51186b1b1447b82285118f01be446108eb9118623b6446148e991185f5ba4463fd6a911860db24463bd689118bcdbc4462eb6b1118aedb444619f691118afdb84463ff6a1118683b044618b681118fedbf84613f6be118bbdb784612129e118576bb8462cfaae118ef2b384714228e118569bd8462b8ab611868cb58470c229611fe08b984611aaa6118aeab184613120bd4c308c3005f42317ff5d08c2505b4231ee94d08c2c45d42339c15508c2e6594236a910647628461802f21186b1ac8462e26d2118be6a48461a9ae2118aeaa8846a18ec211846aa08461282fc119ed0af0462e2a0d54ee08c31c538231f2d7608c358d58230cd36608c5c4d1823097d7a08c240d682308476a08c291d28230beb7208c306d4823179b6208c33ed08230d077c08c5ded702309096c08c2bb530230d4d7408c779550238e416408c235510231f357808c223412a9b0118438b40462f8a90118f96b804612c6a01186b1b0047f9c280118fb8bff86160abfe18b82b7f863e0a9fe18442bbf86190aafe184dbb3f863cde8fe184b7bdf8615deb7e18ef7b5f86183e97e18bb1b9f86cd46a7e1fc30b1f86f90e87e18b4abef87f242bbe185fab6f862c1e9be1846cbaf863ff2abe1a64fb2f8689728be18457bcf862b9eb3e1ecf0b4f87aac293e1a753b8f879bc2a3e18f92b0f87380283e1b9f6bf7862e26bde18576b778612fa9de18481bb7871802ade196698311b9bc30c7146f0c5f15ebc30d635af0ea785abc316654af0dbe9dcbc34ce952f0c59158bc3082d42f0c5c4df3c309095cf0cbccce3edd9e18f96a67862e3ae9e18436959fb53c317c564f0c358d13c3d56178f0d3a9d63c3166568f0ddd7d23c34ce970f0c213d43c3171360f0cda9503c315cd7f70c7ccd7dc3168b6f70c362d3dc30a6b7770e3b855dc30cfd6770c364416b18ee18f96bdb8617feb6e18fffb5b863c0696e1b093b9b86108ea6e18623b1b86158686e185f5beb863fd6bae18683b6b86150e9ae18576bab862ddaaae18b3eb2b863bca8ae1843ebcb861132b2e18ee4b4b862f9292e1858eb8b86a18aa2e18f41b0b86525282e190fa82a8bf9c308015e70c21c5b9c3) (ReplayFast.packedGroup 6 0xfb718634aedc63c66db718f39a6dc6690aeb719d0487c0356e3080165b8c57a516e31e0b79b8c342d66e3093369b8c7ccd26e31e3371b8c36cd46e31e8b61b8c79cd06e334857eb8c5b157ae31e916eb8c29453ae3095176b8c5d655ae31e1166b8c30d51ae31f017ab8c78c41641b5718bffb55c615be9571d238b95c62e9ea571c7d8b15c62f8a85718b96be5c62ffeb971f338b65c72ce299718632ba5c6174aa971cd30b25c61afe8971e8b8bc5c63f92b1719fd587eb3a2e317ff48b8ed9c5c2e30be950b8c57a582e33b3940b8c7ea5fce308695f38c2e15bce30baf4f38c58bddce316235738cd66d9ce3165d4738c231dece30beb0f436d9c63c16d6719d3e8342b2ce3c1b16798799c62f8aa6718f96b19c61ac686718bffbe9c610baba71f838b69c61afe9a718619ba9c70e62aa7185d2b29c62cc68a718463bc9c6158eb27185f5b49c6183692718f63b89c6148ea2718401b09c612fa82718b89bf1c62ca6bc71e3d8b71c610029c718b96bb1c7bf62ac718fe4b31c62f928c718fd6bd1c61356b4718b59b51c6156694718f80b91c618d2e5b0d238c5f1588e30d634238c7b65f0e30b7d5c38c280db0e308474c38c2fadd0e31ec75438f3cc590e31fd34438c2f4c2e25f07184b1ac1c619bad0719b52a41c67c96e0718f99a81c611d6c07194a4a01c62d46ffb18f51afec63d863ba0efd8c258d3f630be977d8c81ad5f633b3967d8f68c42d558fb18be2bdec62ffeb7b1d0d8b5ec63db297b18ba7b9ec6ab72a7b1e4d8b0ec38f63172d43d8c258df7631e0b5dd8c242db76309334dd8c2ccdd7630cab55d8c7dad97630dab45d8c7eb5e763206b59d8c278da7631fc949d8c5b95c7630c4351d8c7ef41039c3b18fd8a0ec62f62fdb18400af6c610e2ddb18b96a76c63fa2edb185e8ab6c6719acdb18478a36c63f5af5b19035ad6c63c62d5b18fe4a56c6775a0be8f2d8c77a54b6315e962d8c81ad0b630cab7cd8c26ad736309336cd8c5acd33630a7374d8c2acc6c09a9b1922487c0393630cf344d8c5bcde363093358d8c7ccda3631e0b48d8c5aadc363206b16d2686c7aa62c1b18be2a06c61ac6feb18bffafac61866deb18fe9a7ac617a6eeb186bfabac62e26ceb18f63a3ac617d6f6b18423adac61406d6b185bea5ac734c2174ef358c33f58d61a6b19fd5881ab8d6350593e2c61ac62e5afab18bffaeac63c06dab18423a6ac617d6eab18ef5aaac63d0ecab18406a2ac7b162f2b1ac6facac61afed2b191a5a4ac61ae6e2b185b9a8ac62ee6c2b18fb9a0ac7c162fcb18499af2c61666dcb18f99a72c61966ecb18fd4ab2c63c66ccb18679a32c61956f4b18f59ad2c62c56d4b18455a52c63e96e4b18585a92c62cbac4b18fd6a12c6997ef8b18b11ae2c6a37e0baeec58c300531631f157458c250551630d416458c8d2d116308017858c35cd6163e0b16858c24cd21631e33244c782c62e5aa0b186b9b02c63ee680b18499bfcc61966bf318655b7cc616169f318fd6bbcc63bd2af318ef6857a39e6317ff4798c5a55ee63d5315b98f0cc5ae63873142c865cc67f56e73185daa9cc61b22c731bc54895ab0e6317c57d98c5ffd7663f1316d98c5ffd366379cb7598c25f5566309036598c291d16630c1b7998c2b1d666316636998c588d26630baf7198f58c5466317f5100770cc62ffe8331867cbf4c62ff2bd31857cb74c613f29d3186bfbb4c6175ead318b17b34c6f3968d319acdbd4c612fab531f54882b1baa63a1314a98c25f5ca6354e50481694c613a6c53184e185a8b0a6317ff7c98c772572630bc96c98c26642e9d99318be2ba4c61b0aa9318b52b24c6134a5252c498c81ac3bd1f1318f02ac4c6140ad1318b17a44c6175ee131eb188f9f342630d636098c5ffd026374e57f18c57f57c6317136f18c7b1d3c6369753db27b8c63f62ae318bd8b38c63ba28e318be8bd8c61262b631859888e03ac630d734b18c7dcdcc6309335318c32cd8c630cab4318c2c2df463206b50006e8c616fa3904ed18c7ccd34630c457518c23ac13c5aa3186b1b28c61af68a318bbdbc8c617d6b231860db48c63d8e923185238c6c3c4630bf55118c5c35846316374118c2fe5f86368df04d86f0c617ea234aee18ff3841a3d9c31d218bb0c63c06ac318423b30c6148e8c3185f5bd0c61836b4318ef5b50c62db694319ce0b90c6f0161f6ed218c20058863172d4218c7cb5f0630cfd5c18c77f5b063179d4c18c2e75d0630d915418e0f4590631f6f4418c2ed5e0633fab5818c7eb5a063cfd14818c336dc0630beb5018c34ed80630d794018c32bdffa3f7d15fe8c2315bfa309294fe8d513ddfa30d6957e8cf46c3e01cfd1840ca3f463b92f7d18400adf4610e2d7d184b1a5f465936e7d184a8a9f4614e6c7d18b39a1f461266fbd18599aef463c66dbd18679a6f461796ebd18be5aaf463d66cbd18545a2f46b8c6f3d18f1aacf46126ad3d18b0aa4f463e02e3d18f08a8f4613cac3d1d2a882b0307a308517ee8f47457ba339c16ee8c28653ba3081976e8f66455ba31deb66e8c206d1ba30beb7ae8c306d6ba31f1b6ae8c5a6d2ba3095b72e8c58ed4ba30dbb62e8c7bed0ba31e477ce8c231d73a30afb6ce8c224533a317a974e8cbdc553a308d564e8fc74513a316631ab07c746145ab1d18f2a87753a3a3085148e8c336dc3a30beb50e8c77ad83a3091b40e8c326dfda30d9b5f68c34edbda325a14f68c7e45dda30d795768e8b454ea1ced18f96a3b4610a2f6d18bd0adb461ac2d6d18fb7a5b474ea2e6d18674a9b463e2ac6d1850ca1b4619b6fad18b6daeb4617d6dad1860da6b461236ead1864daab461b36cad1869da2b46148ef2d18f01acb463bfad2d185cea4b463f22e2d186bca8b4615620ba0e168c200505a308717e68c214579a3a7516e68c308539a30ce97668c7c5559a30a196668c336d19a316db7a68c2fad69a30c1b6a68c246d29a30c9b7268c366d49a316076268c291d09a3162d7c68c780d71a30bf56c68c5c3531a30cfd7468c77f551a3087f6468c7e4511a3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd498fb9a35261266f5498659ad5263c66d5498585a55263e02e5498af4a95263b92c5498414b91230a930c017ca4fcfc4b769b94984d4b65262e229949858eba5279be2a9498feab252612860b4cc4a4c5cb5e2930d5d58a4e0525a2931de948a4c2fa5c2930a9d50a4c25a5829345195f24605263c16fe49b377b89237c9308016f24c77253c930b1d7724c7a0d5c930aa36724c79ad1c9309337b24c78cd6c931f016b24c7d043f6196498be2b99263e5aa6498bffb19263da686498619be9276fe2ba4986bfb69263d8e9a498ae3ba9261abaaa4985f5b292618368a498643bc9262e0eb2498576b49263bca92499892b892612c6a2498bffb09263c1682498585bf1261266bc498659b71263ed69c4985b5bb1262d46ac498f51b31262d868c498f41bd12613c6b449858eb5126170694498f54858bbc8930b1d5224c2d0c2c5dc4498534a11277092f849e824857a370931e0b6c24c342d309309337424c7ccd50931e8b6424cd21510931e917824c5b1560931efd0bac741262e5a90498be4b81264696a04986b9b01265a968049aa33bfe261266bf898f8eb7e263d229f898b6289a0bdf1317c557c4c5ffd9f13b3f147c4c2b7def138a895bc4c3195af131ed94bc4c5d3dcf136fe153c4c35fd8f130d3d43c4fa625f713db895dc4de34c3ce5db89d9c4a6e2618d2eb899c95aae261002cb898f19a2e263e02f3898f088d4136713172d69c4c7cb52713c58971c4c24cd47131e8b61c4c32ad07131fad7ec4c5bb57b131fc96ec4c2bb53b1315e976c4c341d5b130d0b66c4c2fad1b131f337ac4c211d6b1334856ac4c200d2b131e9172c4c5b154b130cfd0bac7162617fe85898f05be6262f56b9898af4b66263bd299898fe482b73d3131f2d54c4c358d931317bd44c4c59f5e313097d58c4c2bb5a313170748c4c306dc31315c750c4c5c4d8313165340c4ce4adfd13172d5f44c258dbd131e334f44c32addd131f6b5744c7eb59d1309e34744c7f25ed130c455b44fea25ad13e0b14b44c57a5cd1317b15344c342d8d131f334344c34c46909fa898400aea2618d2da898f80a6a263c22ea898b4caaa261516ca89bdec88d2b15131f2d7944c358d651317ff6944f6c25251317bd7144c2df54513167d6144c25f50513174f7e44c2bb579130d076e44c5c1d39130beb7644c306d591308476644c571d1913b7f17a44c5c4d691316536a44e1c2529131e037244c33f549130d916244c5cb5091309637c44e822571130a516c44c29cd311316737444c24cd51130b336444c32ad11131f6b7844c2a2d61131fad6844c278d21131fc97044c31142d31a0898400b022610e280898f08bfc261222bf099495b7c2612669f098f19bbc2619e6af098f45b3c263e028f098478bdc2618d2b7098b6285d63ae1308014b84cb695ce131de95384c26ad8e130c6954d861c262ffefb09869eaec267a4a0d7eed84c5ffd3613a9097584c5d3d561308016584c5f151613172d7984c7cb566130bff6984c5ffd26136fe17184c35fd46130c336184c34f5061309037e84c211d7a130beb6e84c341d3a130aed7684c5bb55a131fad6684c32ad1a1309ab7a84c24cd6a1316b36a84c29cd2a131e0b7284c5ead4a130ab36284c2b750a131de97c84c2fa5721335056c84c31a532130b410f807a426154ac190d484c2c659213e4094484ff825e213b7f15884c7b1da21315c74884c2fadc2130c1b5084c211d821317074084c99041405fe098b96af8263e5ade098b01a7826108eee098623ab826148ece0985f5a38263fd6f609860dad8263bd6d6098bcda58262bb6e609867da98262bf6c6098683a18263d8efa098fedae82613f6da098bbda682615daea099320aa8262ddaca098ef2a28263f5af2098655ac8261266d2098539a48261802e2098638a88262f8ac20986b1a08261a32fc099a82af0261422dc0985cca702617aaec09a6fbab0261a8acc0984a2a302611aaf40984a0ad0262e26d4098484a50263b9afc10f204c5cb548130cfd6204f202508131dc97c04ef7c5701398096c04df84520119809c8f8ba02753e2a80993208240b9013172d4404c7cb5e013e0095804c2bb5a01316ed4804e5fc43f59e0098bffa80261a0ec0098b83a002617d6fff1860daffc6108edff18ae3a7fc76fe2eff193ccabfc63cbacff1869ea3fc617d2f7f1cc78835fb6fe317c56bf8f21c41ac597f18655b9fc61556a7f18b55b1fc6135687f18499befc61666bbf18f99b6fc62d669bf18539bafc61316abf18b79b2fc611168bf185599a163e7e30ca10baa6cfc62f8ad3f18bffa4fc743e2e3f18ba7a8fc63db2c3f185bea0fc703e2fdf18ee4ad7c37be317c56ef8c358d3be30da576f8c7f4d5be30bd37cf8737c62f8a8df184a2bd7c63e221798daf8cfeadabe3172d4af8c7cb5cbe31fad52f8c5bb58be37e1142f8ea7c415d9f9f18b89ae7c63d8ed9f18ee3a67c617d6e9f1850d8d34b53e30d0764f8c5c1d13e30beb78f8c306d63e317db68f8c776c7ea591f18423b87c671a60c46d0f8c5cb583e3f17140f8ed9c5fde3a6b105f46fbc63e5adef18bffa7bc62e3aeef1f078abbc63cbacef18aeea3bc63bbaf6f184ceadbc61afed6f1856fa5bc734c2e6f18be2a9bc62ffec6f18ba7a1bc63db2faf185beaebc62f8adaf186b1a6bc719e2eaf18f69aabc61b4acaf18fe9a2bc617a6f2f18b89acbc63d8ed2f18ee3a4bc617d6e2f1850da8bc62fb6c2f185eda0bc61a32fcf184ccaf3c63b92dcf185f4a73c61616ecf19625ab3c61966ccf185b589ccb19e316037a78c211d69e30c476a78c2fad29e31feb7278c576d49e31fdb6278c346509e398f17c78c2fa571e31dc96c78d2a44133198f18f05ba3c61616a8f19625b23c6126688f18659bc3c613a6b0f18655b43c63ed690f185b59eb3bc1e317c55078c358d81e317ff4078f9ac5fee3b5715fb8eddc5bee3174f4fb8c7b65dee30b7d57b8e1ac59ee30a0347b8c7f4deee30bd32d906ddc61002d77191a5a5dc61ae6e7718bb9a9dc7c162c7718499a1dc63e66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc16950b4c36d55151c16985fca05a62ffefe69841aaf9a6176ade699fd5a79a64d36ee69850aab9a64ad6ce69846aa39a62f2af6698f99ad9a615cad6698f39a59a62de6e66986a8a99a67c5ac6698508a19a62e9efa6985be82f5374d30bf96d34c5cb534d317ff7534c2ed554d33fab6534c95ad14d31fad7934c7ccd64d31e736934c5bcd24d3331b7134c354544d33e2d6134c78cd04d30a117e34c5d3d78d309336e34c2df538d31e0b7634c2fa558d31dc96634df8442f318c698be2bd1a62ffeb4698f6cb51a75192174eca34c7a45c8d30a911378691a61002c469842aa11a618aaf8698b10ae1a62e821f00ec34c5f1530d317ff7434e18a550d30cf96434c349510d308257834c589560d3ae296834c27a520d309d97034f84a540d30adf6034ec2a500d30db57fd4cd9f57f533fab6fd4c9a6d3f53d8a977d4f9ca55f530db967d4c30051f530c717bd4c5f156f53172d6bd4c7cb52f530d6373d4c5ffd4f5315f963d4c58bd0f5382a97dd4c2bb57753171d6dd4c588d3753993175d4c23a557531fad65d4e06a51753a5a979d4cd66d6753391b69d4feaa5275308c771d4c331d4753d99161d4cb5dd075315fd7ed4c2fad7b531feb6ed4c5c4d3b531deb76d4c5e6d5b530d3b66d4c7f1d1b530d437ad4c294d6b530d4d6ad4c25052b53090972d4c27150cc1a5a98b96b16a617ea85a9fe64be6a62c2ab9a98b72b66a618aa99a98f76ba6a61b22a9a984a8b26a614e689a98b39bc6a61266b1a98599b46a63c6691a98505b86a61516a1a98bb4b06a7655227e0c0d4c2005fd53172d5f54c5ffdbd530b7d4f54c7ff5dd53174f5754e73259d53331b4754c7ccded5309b35b54feaa5ad530bf54b54e38a5cd53fcc95354c26558d531ded4354c5854ad9dfaa98600aeaa66b36daa99c8da6aa6118eeaa9ecc8aaaa617d6caa98ef5a2aa63d0ef2a9e8c882503655308016954c5cb5255345297154e38a5455316156154c77b461bd82a98683bf2a617d6bca98463b72a66b369ca985fabb2a61b22aca984a8b32a614e68ca98499bd2a61416b4a985e5b52a62f9694a9ae31b92a78952a4a98f7e936e38953544f4254c78d5f1530a155c54c58542ed1d8a98b96a62a62ddae8a98fd6aa2a6142ac8a986c8a22a63dfaf0a9ca648254361531f2d6854c5ffd21532ff17054cfa254153d7296054c21b50153167d7f94dfbdd7e5309036f94c291d3e530c1b7794c2b1d5e5316f96794c2ebd1e5315f97b94c58bd6e531f0d1acd75ca62ffe9729d394b9ca62df20baed394c30058e5317ff4394eb4a5f653171d5d94c588db65399314d94c23a5d653a2c95594c20659653d9914594c2865e65309035994c2505a65308474994c291dc6531f215194c2fad86530c1b4194c57e5fa530d3b5e94c2b1dba53162f4e94c5de5da53173906316b4a61802cd298f96a34a615daf529a753ad4a61a0ed5298583a54a617d6e5298ff5a94a6108ec529859da14a62f0ef9298481ae4a63c06d929f464a64a79d22e929867eaa4a62ffac92985daa24a61446f129aa27ac4a70cc2d1298fd4a44a7b3220940f094c5ffd42530c756094cbfc502533e897f14c96857c5316f96f14c57e53c530baf7714cabc42c5dae298bffb38a617f20c8ec714c2005ec5308555b14c3155ac5316151e4d658a61002e6298f19a98a63d16c6299c9487c030c530c017d14c5f1574531f2d6d14c358d345317ff7514f2b2554530adf6514c31d51453e3c97914c2e95645308a56914c5a9524530a057114c7815445309056114c2ebd0453162f7e14c323d78530ad96e14e2f25385309037614c211d58530c476614c291d18530beb7a14c7fad68530c1b6a14c77ad285315db7214c33ed48530d076214c7b1d08530d5b7c14c7f6d705309fb6c14c2a1d3053177b7414e3f255053086d6414c77951053b9c97814c2fd560535bb56814e1525205317557014c2505405309c16014c5b0500530b1d7fe4c2f557f930da36fe4c250d3f9308d577e4c5cd55f93171367e4c2ff474218fc98f96bdf262ffeb7c98576b5f262e3a97c9df78b9f270d62a7c98bceb1f2617ea87c984aabef261a32bbc985f2b6f2610d29bc9c298baf261752abc9d5b8b2f2723e2174ec5e4c5ffde7930b7d59e4c5d3da7930bc949e4c21a556e1e3c98bffa8f27b392c3c98647a0f2615b2fdc9c2e4be7237b930c016ee4c21453b931e6376e4c331d5b9316c766e4c7fad1b930a1b7ae4c2a1d6b93171b6ae4c7ded2b930b1d72e4c5d554b93854962e4c270411c185c98406afbc3f393080d5ce4e3d25df11d9c98be2a67263e5ae9c98bffaa72613b2c9c997f8a27267d12f1c9ef48ac726bd52d1c99ce0a472615dae1c98fd4a87261a0ec1c9f790a072617d6fec985faafb26108edec991a5a7b264f32eec98f01abb261ae6cec985b9a3b262ee6f6c98ba7adb2619fad6c98499a5b261666e6c98f99a9b2619b2c6c98f19a1b2619e6fac98f45aeb263ed6dac98af9a6b261516eac986c8aab266d921758e564c236579918ac99f3ebcb263ee6b2c9eb18b4b26196692c985aeb8b263cd2394ad164c5ef585930b7d4164c25f5b2a1fcc9a09485cb379930bb56e64cd9f5e9919cc98f19bb3262e66acc98499b33263e668cc9853991443e993090d38e76d3264ca2d4c98b48a532614e6e4c98499a93261796c4c98be5a1326b8c61e34fc64c21c5719309636c64c2ffd31931fff48647a32651120d62d464ed9c59193d7094464c5f2417d1f0c9d358a5cc361932ff16864cfa24bd5190c98be4b83263c22a0c98528b03263d2280c98478bfd26108abf498b4cb7d263e329f49843ebbd261926af49842c85c939e9315d1047863d261002f7498600add262f8ad7498f96a5d262ffee749e224a9d262e9ec7498f6ca1d2616fafb49cb24aed261206db498423a6d26188eeb4985f5aad263fd6cb498ef5a2d261a0ef3498fedacd2613f6d3498bfda4d26150ee3498576a8d263bcac349c4a4a0d261afefd49dca4af5261282dd498610a75264696ed498534ab5261ae6) (ReplayFast.packedGroup 6 0x174f5d2cc2315b4b30a614d2cc7e85d4b32799552cc7c0594b30847452cc311de4b31e33592cc5ccda4b30beb492cc7fadc4b30933512cc7ccd84b3179b412cc576df8b31fdb5e2cc2d2db8b316f34e2cc23add8b30d19562cee8c598b32949462cc2425e8b394210b926d1662f8ad459d68ca516617a6e459dbf8a91663d8ec45984e3a11662b8ef85985f5ae1663fd6d859860da616619b6e85986bdaa1662f0ec8598b83b2a6310b30801782cc5f1560b317ff682cc581520b30c05702cc58bd40b30baf602cc2e1500b308c57fccc29857f331fa16fccc7c053f331e3377ccc5ccd5f33093367ccc7ccd1f330b4b51cc7de662ffeb799cbccb5e6618eaaa98cbccc5f15cf3317ff53ccfba658f33f11943cccbfc5f7333e895dccc5a95b73316054dccc3015d733162f55ccc2ebd973308c545ccf6665e733174f59ccc2e15a733c39949ccc7ccdc7331f4b51ccc23ac5979c3998400a0e662e66fd998bb9af6662c96dd9986a5a7667ab32ed998fd8ab6663d62cd998451a36661662f599849cad6662c521f00eaccc20052b331dd172ccc5f454b331f0162ccfd8c50b330d697cccc5ec573331f23053c766663e5a99998bffba66616faa99993ccb266723e289998423bc666148eb1998454b466617d69199860db86661a0ea1998bbdb066617f681998576bfa673d32be99856fb7a66111a2e42cf4cc2c354ac1ee998be2aba662ffece998fd2a3a6617a6f699dbf8ada663d8ed69984e3a5a662b8ee69985f5a9a663fd6c699860da1a6619b6fa9986bdaea662f0eda99840da6a662e0eea99e54caaa6641f60adee54cc300515331f2d794cc9685653339c1694cc58652533bc99714cec4254533167d614cc2bb505330ce97e4cc29756aa1bc998600b72663e5a9c998fcebb26615daac998bfeb32663bca8c998b54bd2661aaab4998b8a82503a93308014a4cc3005c9330871524cc31c58933172d424cc7cb5f13317ff5c4cf7465b13316ed4c4cc59f5d133cb19544cc5d3d9133bdf1444cee8c5e1330b99584cc7725a1330d1d484cc26a5c1331ea9504cc242581330a11404ccaf15fe330be95f8ccfeadbe3309414f8cc58bdde331789578cc782d9e33090b478cc342dee331fad5b8cc3085ae3308f14b8cc24cdce330b33538cc7ccd8e33e249438cc78cdf6331eb35d8cc79cdb6331f014d8cc3545d6330c31558cc36541581cb19e464a2c666d4af3199252acc663c16d3198f99a4c661266e3198f39a8c662d16c3198fa5a0c6614d6fd198475af4661956c518ee8cc7cb53a330aed768cc2c357de1ad198be2b34662ffe8d19f88cbd4663eb2b51984ecb54663db295198647b94662e9ea51984b09bf838a33172d428cc258df233f8c95c8cc7eb5b233f2194c8cc29a5d2331fc5548cc311592339629448cc5bf413c5f1198f96ac4662ffed119846ca44673032e1198436a84662ddac1198b3ea0467c832fe198647af8662ff2de19f674a7866188eee198ff5ab866150ece19ca0ca38676c32f619f27482b7b6c3317c56b0cc7cb52c3317ff730cc2d854c33499f630cc2c350c331fb17d0ce69857433b3f16d0cc5d3d34338949750cc3475543391f1650cc2915143308310b177c8661002b219e464b48666d4a92199252b88663c16a2198f99b0866126682198f39bf0662d16bc198fa5b706614d69c198475bb067f192ac198f19b306652928c198f80bd0662e4ab4198548b50662d8a69f6ca0cc5ffde9d1e4198bffa90677032c419ee74a106618eaf8199f44b7a43703317ff6c0cef3a45fe198198bffba067cfd2a819d7f4b206760328819ee74bc06618eab0c8d80cc5ffda0330c8f480cc5fe5c033ffe9500cc2d8580330adf400cc31d498c9ffe98bffaffa7e192dfe9856fa7fa618eaefe98686afbc35fd31f2d67f4c5ffd1fd30aed7bf4c341d6fd30beb6bf4c211d2fd3bce9048179fa61002a7e98f96b1fa61ac687e98bffbefa62f7abbe985beb6fa612fa9be98ba7bafa7f9d2abe99f44b2fa731d28be9856fbcfa63ff2b3e9c0f4b4fa67a4a93e98647b8fa65fe2a3e99627b0fa6738283e9af54bf7a6489ebde98576b77a771d29de98b89bb7a61a0eade98583b37a63e0e8de9f790bd7a617d6b5e98ff5b57a6143695e985fab97a6108ea5e98fadb17a6167685e9851dbe7a63c06b9e985a9b67a6424a99e98f99ba7a62e66a9e98bb9b27a62f6289e98fd8bc7a62c62b1e9ab57b47a6180291e984a0b87a63dd2a1e98654b07a617b20b78c0f4dd195fdd31f2d5f74c5ffdbdd30aed4f74c341dddd308875774c2fad9dd31e1b4774c211dedd3161b5b74c780dadd30cfd4b74c3645cdd380e95374c20058dd32c4f4374ce705f5d31dc95d74c7ea5b5d30a614d74c7e85d5d31f015574c78cd95d30d334574c24cde5d30b335974c322da5d3098b4974c5d65c5d31fc55174c5b1585d316994174c24444701fce98bffaf3a618eadce9cc7482b7b39d31e0d38a17b3a62ffeace98b76b33a62cfa8ce98481bd3a618eab4e9856fb53a616c294e9866eb13a3c9d3160d5274c25857391c4e98b96a13a67f56f8e9d74887eb371d317c56c74c7c95d21198e986b089cbbd1d317c55474c30cd91d3b5694474c5e85e1d308d95874c5ffda1d335f74874c5ffdc1d30c755074c34f581d3ff694074c2584191dff698400afda62f8adf698f96a7da61ac6ef698bffabda613b2cf698482a3da65fe2f7699f44adda7bd22d769850ca5da6bd52e7698fd4a9da6489ec7698576a1da61a0efb6985f5aeda6108edb698f23a6da6118eeb698481aada63c06cb698530a2da63f42f36984beacda619fad3698f80a4da62e26e3698699a8da616a6c36986c8a0da61666fd698631af5a61316dd698661a75a62eb2ed699578ab5a6118a0baee6b4c20051ad31e617ab4c31843e01b5698bffb55a7b0d295698f2eb95a61a7aa56992d9b15a6167a8569856fbe5a61a0eb9698b83b65a6191e996985f5ba5a61836a969856cb25a62fb689698f7dbc5a615f6b169c8b4b45a617f28c68c8b4ee9a5c2d3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb479eeb0b51e6120694798bd28df03c8f30801523cc21c588f31ff9423cf62e5f0f39d395c3cc5ec5b0f31fb14c3cc7f45d0f30bd1543cc7c0590f30921443cc78c5e0f308f1583cc33cda0f36e4f483cc24cdc0f30975503cc5b2c3f29c0798ffc8af2b00f317c57fdcc358d7f73a5b96fdcc27653f732ff177dccfa255f73d55967dcd9a8d1f73dd617bdcdb5fd6f730cf96bdcc22952f73169573dcc96854f7308d963dce08050f734ea77ddcef6e577730beb6ddcc211d3773090375dcc780d5773167d65dcc25f51773ef3979dcc5c4d67730b0769dcc234d277371f771dcc7fad47736fa761dcc7b5507731e5b7edcc79ecd659bdb98638b76e62f369db98b2dbb6e62cf6adb9867db36e61a0e8db9846abd6e7de72b5b9c720b56e63bca95b98f26b96e6105a7aeed2dce5ae58b730b0f42dcc7fe5f373234b5cdcc35cdb37317734cdcc24cdd3731f3354dcc7dad9373294944dcc2365e3730d6358dcedae5a3733e8948dcd9a8dc37385c150dcf67858373084740dcd3a9dfd730beb5f5cc33edbd730d074f5cc2355dd73ef39575ce39059d7316ed475cc5935ed733f712d776dae62f8ad6b98f6cbe7032d731695735cc2ed54d73f861635cc7d650d73269b7d5ccfeacc6edbab9b9ffb6ae759729ab98be2baae611b2aab9c95cb2ae6f90e8ab993ccbcae613b2b2b98407b4ae63ff264d2c95cc7975c5731f2d515cff2e585730b6d415ce63a45681fcb99320af2e65102dcb98587a72e63ff2ecb985868af2b59730847665cd4af441018cb98f7dbd2e613f6b4b985f5b52e63fd694b98bcdb92e6140ea4b9b80e8cc0389739d39425cecce5f1731de95c5ce02e5b1731e334c5cc5ccdd1730ab3545cc24cd91731f33445cc5acde1731e6b585cc23ada17309ab4a9c642e61802e0b98aeaa82e62faac0b98be087f93017308017f9cc7ec57e7317b16f9cc7f453e731e210f807bce63e5aaf398576b3ce70402d400c79cc5ffdee730c7f5b9cc79fdae730ae74b9cc2b5dce730b77539cc7bbd8e73099f439cc367df6730b3f5d9cfa3a5b6730d7f4d9cf94e5d6731ff9559cc3435967308d9459cf04e5e6731e5d15e56cce63c16d3398585a4ce61266e3398659a8ce61956c3398fb5a0ce616d69538fe9cc21c57a7350c56e9cc34c59e919d3986b9bb4e611e6ad398499b34e62d668d398655bd4e63ed6b5398bb5a54e3aa7321c94a9cca524f59de5398ffca94e70a72c539846cb04e30a7317ff7c9ce03a5727317ff6c9cc5cf532730adf749cf35a552731e33649cc5ccd12730ab3789cc24cd62731f33689cc5acd22731e6b709cc23ad427309ab4e74704e7e6b28139ebecbf8e70472be39e8acb78e61ac29e398bffbb8e615beae39c71cb38e77cb280e8c71cc5ffdec7380e95b1cc2005ac7317c54b1cc258dcc7317ff531cc27a58c731605431cc3015f473162f5d1cc2ebdb4730d0d4d1cc2985d4731fa1551cc7c0594731e33451cc5ccde4730933591cc7ccda4731e6b491cc23adc473a531511cc278d84730b833141608e61002fc398be2af0e62e5adc3984b1a70e617feec398bffab0e66c92cc39856fa30e618eaf439fbecad0e6191ed439df2ca50e62c0ae4398602a90e62c5ec43985d7a10e61a1af8398530ae0e63f42d8398f80a60e63c66e8398699aa0e62e66c8398499a20e61666f0398f99ac0e61696d0398bd5a40e61296e0398475a80e65292c039b141a00e63f06ffd985c1aff662e46dfd98f6ea7f6613c6efd9864eabf66158acfd98fdca3f6610721724fbecca4a56fb33449150275f662ffe97d9ce6cb9f6779d2a7d98bffb1f6783b287d9f5ecbef6615bebbd98686b6f67cbb2eb58cdecc5b0417a9ebd98f06aaf662ffecbd9f2eca2f66191ef3d9df78acf6767e2d3d9f1eca4f6614d22510f1ecc5f1547b317ff61ecc782d07b30b0b7eecc24cd7bb30cb36eecc32ad3bb31f6b76ecc2dad5bb3294966ecc7a8d1bb316a37aecc2f0d6bb376436aecc2ebd2bb308050b17797662f8aa5d984b1b17662ffe85d98b02be766180ab9d98b17b6766175e99d9c9acba767dc62a9d98512b2766158a89d986b9bc76611e6b1d98499b47662d6691d98fb5b87662ed6a1d99cd58278b83b317c540ecc5ffdfdb3e6d95f6cc3375bdb321c94f6cc323dddb30cab576cc58159db30c05476cc24cdedb3162f5b6cc2ebdadb30d734b6cc2c35dc61e6d98be2a9b662e5ac6d98bffa1b6615befad98686aeb67d6b2dad98b02a6b66180aead98b17aab66175ecad9f718a2b661ae6f2d98479acb661266d2d98b59a4b661956e2d98fb5a8b662ed6c2d994a4a0b67b9b2fcd98fd6af366113a3e50ee6cc5f0ca03d9cd98be2bb3675a32acd98f69b33661b4a8cd9dbf8bd3663d8eb4d98ae3b53663b8e94d985e3b936617d6a4d9860db1366143684d98f0dbe3662fb6b8d98643b6366103698d98b83ba36617b6a8d9842db236781b288d9d06cbc367a1b2b0d98686aed63a1b317ff486cc3375c1b391590647683662ffed798e06cc5cb501b317ff7facc34357eb3e7596facc36d53eb30c7577acc2b7d5eb33fab67acc9a6d1eb337cb7bacd71556eb30c556bacc7a8d2eb30bed0fd679d662ffea759ddacb1d6752b287598647bed661a32d498ddacc5ffdb6b30adf4dacef965d6b317ff55acc323d96b3bef145ace3d251511f3598be2acd6618cad35985d2ab46326b3096371acfb8c546b30d7361acc5dcd06b308f37eacc24cd7ab31f336eacc5acd3ab31f6b76acc7d2d5ab3176b66acca5251ab3a5317aacc5c956ab31f8504f1755663e5a955986bdb95662ef6a55985f5b1566183685598683be566148eb9598481b65662cfa995984beba56754620aecd4acc5ffd92b3bce944acc5ffde2b3be596e746c56655e217d8e8acc5ffc5bed91598bffb8567ef32a1599b24b056615be8159863abf967dcb2be59d68cb796768b29e5997cdadfc3dcb30801572cc21c59cb30c71472cc5f15ecb317ff5b2cc7e95acb316a54b2cc5815ccb30c05532ce21658cb3162f432cc2ebdf4b3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7858482b1e162c0a87858effbee162e5ebb858421b6e161a1a6282cdc2c5f15d70b1f2d55c2c358d970b1f6d45c2c7af5e70b0bbd59c2c31b5a70b168f49c2c2765c70b173d51c2f7015870b284941c2cee25fb0b0c475ec2c291dbb0b16474ec2eb485db0b0beb56c2c7fad9b0b0c1b46c2c286deb0b16a55ac2c5815ab0b1deb4ac2c356dcb0b1fdb52c2c5ded8b0b1e0742c2c95fdf30b17555cc2c2cb5b30b0c194cc2c2f95d30b09d554c2c2e642f51c9858be2a26163e5af185c742ac616e7fed1859edca4616174ae185860da86161036c1858bbda0617350afe858493afa1616dade8595a09164b3d0b17c57742c7b855d0b1f276742c276534098e858600bda163e5ab685b9ffb5a167b729685860db9a161036a6858b6db1a162ef68685cd42bea162d92ba8585b6b6a1656823eb0cd42c7cb5d50b26414a026aa161802ca858638a2a162f8af28585ffaca163ffed2858520a4a162c82e2858404a8a161812c2858513a0a1616aefc85846baf2163baedc858beba7216186eec85851bab216112ecc8584eca32162e7af48594249b78b690b0c716a42c5f15290b0bff7242c7ffd490b0a656242c2a95090b17a57c42c2195710b0d496c42f8215310b08097442c3025510b0a276442c2d5d110b1dd77842c5f5d610b0a376842c225d210b173d22c9782163e5aa08585ffb02163ffe8085f582bfc163fbebf05851fb7c162c7e9f05849fbbc1616ceaf05853bb3c1619de8f05844fbdc162e1eb7059049b5c165d6697058fcdb9c165342a705bdb9b1c1684c68705860dbec16a7c6bb058baab6c162c329b058b83a5183d60b0bff5582e8c15960b0b6f4582c7a7de60b085f5982c297da60b0d5f4982c343dc60b173d265168c1617fec305dc82a0c17ba0afd0585f3af4163d7efe04ee82c31c53a0bcd057682c7b855a0b16094d027341618e28d0586b1bd4170a0ab50585c6b54162f1a950586bbb9416111ea5058b16b14162e7a8300c282e9815f20b092745026e41618e2d9058f96a64161ac6e90585ffaa4163d0ac9058fd3a24161b6ef1058bf7ac416103ed1058f0fa44163c1ee1058b9ea84175a42c105f790a04179da25994ff02c7cb57c0b0bff6f02e98153c0b1eff7702c5f9d5c0b1ef76702c5dfd1c0b1e8f7b02dc0756c0b73ff6b02fcc052c0b093d7302c7f7415d9a605cd02b1817140a8605857bbe81617eeba05869bb68162e7a6372cd02c779dd40b0a175502c7c9d940b173d27b162816e03af2058bcdac8163f36d20585f5a48161836e2058423a88162e0ec205ee02a0817980afc0586c7af0162e7af300ee02c7cb5380b0d637602c7af5580b09bd0b01730164c8266a2c602c5f15e80b0bff5a02c28cda80b163304ff650162eaae405a4f0b1003480b17dd6202c58f415d984058bbdbe01610ca23b8dc02c2ffdb00b1fff4c02c59d5d00b08750b1f6a01618e2c8058b29a20163d86f0058b7aac0163e9ad005f3fca40175ff2e0058496a8016180ec0058503a001617d6fff98ff5affe62cb6dff9862da7fe61292eff985c4824235ff30c7167fcc358d1ff3164d7bfcc79356ff317136bfcc24252ff32f9104e379fe61ac6a7f9842db1fe6496287f98f0dbefe62c9abbf985e385c4bb7f3807104b166fe61002ebf98438aafe612c6cbf98f87a2fe6131ef3f98407acfe6171ed3f98530a4fe63f42e3f98ffca8fe63e02c3f98f19a0fe61a66fdf98b99af7e61266ddf98599a77e63e66edf984f9ab7e61696cdf98bf9a37e62de6f5f98475ad7e769f2d5f994a4a57e62e4ae5f98b62a97e63d8ac5f98478a17e613c6f9f98488ae7e617a2d9f986268322333f30cab74fcc5aad53f3093364fcc7ccd13f30d7378fcc5bcd63f317b168fcff4e43f6191f9e7a487c03c3f316cb50fcf1a442b95c1f98438a07e7bdf2fef98f99afbe62ee67758ef7cc21c53df30bff777cc7ffd5df31df3677cc7fcd1df3168b7b7cc7d2d6df30a6b6b7cc23ad2df3b4f9737ce4be54df308f1637cc24450df30bd17d7cc7ec575f30c896d7cc2dcd35f30c4d757cc2ccd55f3087d657cc58ad15f3166b797cc5a6565f31f75697cc2f243c8592f984b1b8be63d22a2f98b62b0be61a6282f98b92bf3e62f62bcf98624b73e616e69cf98566bb3e61666acf984f1b33e62c568cf98449bd3e615260d74da7cc21c5a9f309634a7cc7f15c9f30845527cc311589f308f1427cc278df1f31e915c7cc34c5b1f30acd0624663e61ac26e2cf47cc25843e2da8f984b0824db91f30d610fdb623e61ac216def87cc200561f3172d687ce03e521f30dad707cc7b9d41f31e2f607cd740c2f5d80f98438bfde6c4a6bf7985b8b7de62ee29f798ff3bbde62c2eaf798f53b3de6154e8f798be1bdde63e62b7798421b5de610629779a385836c3cef3080153bcc5cb58ef31f4943bcc2325f6f30ac95dbcc5fddb6f31f374dbcc32ddd6f3084355bcc20c596f317c345bcc7cc5e6f31e3959bcca72418f1d3798438a4de6126ee379856c9c36346f370d9043870de611867902c1bccdd25faf316c55ebcc31645bc1dd7986aeac9e33af3172d76bcc258d5af30b0366bcc5c0d1af30ce37abcc57fd6af30aa36abccf484469595798438b95e6183ea5798b38b15e612e285798427be5e65a96b979e464b65e62f6299798fd8ba5e6ee1e1e0ad4bcc258d92f31ee3673c625e722f2f179e8bcac5e63e66fe78e8bcf05e410e19179ff3cb85e62d8aa1798f489dec382f316f340bccec6d3cf1fe798400af9e62e66de7986859cb3b3cf30871773cc5bcd5cf3168b1282739e63f7e8e798bfca1003ecf315c75b3cd3a9dacf30c1b4b3cc5c1c4b65e679f9648c03b4cf32d4b11a5719e63dc286798b13be9e63c2eba798f93b69e6167acc78cd3cc585dd4f31637663c6a9e62e5aca798ef6a29e63ddac850f93cc787414a5b27986e1b49e671e292798539b89e63ce6a2798499b09e63e6682798fb5bf1e61ad6214ade3cc5cb5b8f309634e3cc360dd8f31783563ccef2413c5cc79b1299b5fb18f383410b017d1e62f8a) (ReplayFast.packedGroup 6 0x17c559d2ff695a74b088f49d2c783dc74b172751d2d164d874b1f5941d2c7b6537f1fda58be2af69613b2dda5e6d2a7696124eeda586dbab6961aee4592e6d2c31c51b4b17c57ad2c7cb56b4b0d636ad2f9a952b4bc2a572d2c2a354b4b0b8d62d2c5e350b4b1f8d7cd2c7d9d734b0bbf6cd2c27c5334b17f174d2c5f8d534b087f64d2e3905134b1ff978d2d4a0d634b0a2f68d2c5815234bb6a570d2c2695434bd6a560d2c2bb5034b85617f52c341d7d4b1f076f52c221d3d4b0beb7752c286d5d4b1e1b6752c336d1d4b0a3b7b52c586d62b1b6a5bbcab5a962e3a96a5846cb0b43cd4b0c715352c5f158d4b0d634352c2a15f54b16855d52c7a15b54b0ba74d52c5bbdd54b161f5552c7bc5954b0bf14552c7f8de54b0d1f5952c7fe5a54b52834952c773dc54b16055152f3b450ac1c2a58be2a0a969ec6fca5b351af2967d12dca597f8a72962c2eeca58ffcab297c402cca58b02a3296180a80f8fa52c2005694b17c56a52c2ffd294b16ff7252c7bfd494b0be76252c5f9d094b1ef77c52c207d714b0a5f6c52c5afd314b1ebf7452c5dfd514b1e8f6452c27fd114b0a617852c7e85614b1ff96852c7c05214b1e337052c34cd414b17336052c22cd014b0ab37f92f62e57e4b09336f92c2ccd3e4b1f337792c32cd5e4b16b36792c79751e4b09f37b92c2d2d6e4b1e6b6b92c2bad2e4b17f37392c252d4e4b16f36392c23ad0e4b084b7d92c26ad764b29496d92f3715364bbd257592d4a0d564b0d2f6592c5815164bb5257992c3525664b701d6992c30b5264b179b7192cfd45464b21616192cd985064b0beb7e92c35ed3b89bd258438b74962f8a9d2584b1bb49617fead258facb34962db28d258667bd49769f295f8da92c5cb5aa4b1f2d4a92c2ffdca4bd1255292f68958a4b0d7b4292c5dedf24b08fb5c92c2fadb24b0c1b4c92c786dd24b179b5492c341d924b1ec74492c2eede24b16075892c276d6c49d1258b96a44963e5ae12585ffa84963bd6c125840da04962c36fe2585f5af8961836de258f0da789619b6ee2586ddab896180ece258fcda38962b8ef6258443ad8962c32d625ebe2a58963f5ae6258b8ea98961b86c6258576a18961946fa258554ae89610860d2eed12c5cb5344b0bff7512ed095544b0d076512c5c1d144b0beb7912c306d644b0cdb6912c36ed244b0c077112c7e6d444b15c76112ce705044bd7c57e12c7ea5784b1fad6e12c370d384b0ca37612c210d584b0d2f6612cabc5184b086f7a12c7cc472a1b4258b96b50963e5a942584b1b90961ac6a42585ffb10973b8a8425866dbe09615b6b8258b6db609617d698258ff5ba0961836a8258bcdb20963d8e88258543bc0961776b0258b03b4097af8a90258fd6b80962e3aa02586e1b009615da80258651bff163bcabfc58f41b7f1610869fc586c1bbf161a5eafc584f1b3f1615528fc58b29bdf16163ab7c58bbe85c4baf8b0c714be2c5f15cf8b172d53e2c258d8f8b0d6343e2c2ffdf78b17835de2d407db78b1eed4de2d8a0dd78b17c355e2c7b0d978b0d2f45e2c21bde78b09e359e2c7c4da78b171349e2c5715c78b166551e2c3615878b164541e2c264dfb8b09095ee2c2135bb8b15cd0496677162e5aedc58f96ab71617fef1c4e6e2c5f151b8b172d7ae2c7cb56b8b0d636ae2c2ffd2b8b1fa572e2c31954b8b083362e2c5f4d0b8b17137ce2c7b1d738b15c76ce2c2fad338b0c1b74e2c336d538b0d7b64e2c206d138b170778e2ce705638b161968e2ffb15238b0aed70e2c5c75438b08e960e2c7eb5038bdcd904377fb161802bec58ef2b7b162d529ec5ade683553dd8b17c55762c7cb59d8b0d634762c2ffded8b1fff5b62ed215ad8becc54b62c7e95cd8b0c655362c58cd8d8b08334362c5f4df58b1eff5d62c5f9db58b17d74d62c7bddd58b081f5562c297d958b1ebf4562c5dfde58b163f5962c7a3da58b17134962c7b1dc58b15c75162c2fad858b0c1b4162c336df98b0d7b5e62c206db98b17074e62e5814fc41ecc58f96ab31617feccc58fffa3317550af4c5d862ad3163dfed4c58bf3a53163deee4c5840fa931614bec4c58f5fa13162efef8c58b1fae3163d1ed8c5b9ffa63167b72e8c5860daa3161036c8c58bbda23172c0af0c5ca0287cb3618b17c56862c7ffd218bfa457062f2d15418b17df6062c28fd018b1e3f7fa2c24fd7e8b0d676fa2c2d9d3e8b0a7777a2c33bd5e8b089f67a2c5c3d1e8b09d97ba2c5cf56e8b7b736ba2d098d2e8b46f573a2cf6a54e8b2d5963a2cb90d0e8b0cf97da2c5a95768b0c1b6da2c25ed368b170775a2c7d1d568b0ac7124172d1610028b458638bcd162f8ab34586b1b4d17388a93458b42b8d16174ea3458fd3b0d161b6e834585b7bf5162ddebd458bf7b75162c3e9d458f0fbb51617e2ad458f07b351613b28d458b9ebd51611b2b545dc82b551677129545867cb9516120aa5458b02b1516180a854585f5be5161a3eb9458ee7b65163bd699458683ba51614c2a9458fd0b2517350a89458f80bc5162ef6b1458f19b45162e6691458459b85161836a1458499b05163e6681458659bf916148ebe458625b791616969e458bd5bb9163cd6ae458575b39162de68e458475bd9161096b6458481b59164f32964594a4b99162f7aa6458627b1916170a86458686937f3f48b0c715d22c5f15b48b1f2d4d22c358dd48b0b8d5522c35dd948b1e9f4522c2afde48b17bf5922c223da48b0b2d4922c2765c48b173d5122c581d848b37214122dde55f88b0c1b5e22c5e75b88b177b05aa671163e5aec45cf42ab117288acc45842fa31161abef44586b6ad1169946d445b9ff8ad03288b0c717222c5f15488b1f2d6222c358d088b9b857c22f2615708b0ced6c22c340d308b08177422c36fd508b096d6422c204d108b0d8f7822c2765608b173d6822ca125208b3b897022c2fad408b1deb6022c5e6d008b97857fc2df8857f0b83016fc2cc3fd3f0b177b77c2c34b55f0b0b2d67c2c306d1f0b1e4d7bc2c2eed6f0b09096bc2c79242cc997858be2b9e1619f2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc99590e4a26561956f1958b55ac6561356d1958499a46563e66e1958b59a86561ae6c1958b79a06561566fe958fd8afa562f62de958400a7a5610e2ee9585e8aba563fa2e660e74ac206d1d2b177b7b4ac9685e189b69585ffb5a562ffe96958fffb9a562f42a695c48ab1a5614fe86958b3fbea5612feba958b73b6a562dae9a958bbbbaa5613deaa9586cfb2a562e7e8a95f29c820fbe52b1f7d47d06ca563df6d29598a4a32e3252b1ea3714ac2a75452b4cbf0fd670a5641de1646c14ac5ec5f92b1fb15e4ac7885b92b1f410f80672561aa2ec95d23482543592b1ea3664ac5a8d192b0dc35e3c7d2563c1a7aceda4af3c55a92b7c874a4adcffdc92b25b305c769256ac4a08c6e24aff9e5092bc8c97c4ac7ccd712b1e0b6c4ac79cd312b082b744ac24cd512b1e51644ac58d5112b1e11784ac58545801b0958b96b42562dda90958b3eb82563f5aa095fc64b0256100680958534bfc5619fa9628df8ac2ed5be2b269b13cd67c57562a16def78ac5fd4a0cdaf15ae2a9b1e39e2b0897478ac363dee2b0d0f5b8ac783dae2b1f274b8ac7c3d7571e71594a4b6fe34e2b17c5638ac7b650e2bcd0113cc7ec56b8aa59b8dd8ac783552f1db1585daa6c564d36eb159fd595ddb562b0bf5354472c562f8a8b1585ffbcc563ffeb3158bd0b4c57122a93158f9eb8c562bcea3158aebb0c5619ee831585f7bf4563f3ebd15865fb745616fe9d158fbfbb456187ead158b19b345614ea8d158be2bd45711f2b51584b0b5456151e951584ecb94562e7aa5159f44b14565fe28515b351be4568e46b915f100b645617ea99158b86ba45619f2a9158b02b2456180af0f8c48ac5f15e22b0961588ae3f95a22bcfe5488aee855c22b3aa1508af5855822b262f408afd855fc2b98f95f0aeb855bc2b16334f0af7055dc2bf815670a6b85617fe2460e70ac5f151c2b09d95b0a7d8563ffe2fdcdb0ac29d48b25d61586b08799b2c2b179b730ac7e6d4c2b0beb630ac306d0c2b0cdb7d0ac206c55e1ba158f2eb685731f29a1585ffba85648c2aa158be2b28563ffe8a158b19bc85617bab215851eb4856167a9215d10ab885614ea2fdcd10ad0fd5f829c21584bea08562c9a15d4fe0af7055782b262f4e0a770561ac21edece0aeb055d82b0d6104b36b0563ffecc1597eea3056dbbaf4158f96ad05615dad4159d50a5057f02ae415b9ffa905617eac41586b0a10563cceb814fc0ac35843eddb8158400b60561ac298158aefba05611bea815f5d282f7b902b097d440ac5935e02b90b9580ac580da02b092d480ac22d411a9e01584b1a80561ac6c0158f41a00561b06ffe5b0aeaff9612fadfe58b26a7f972172efe58529abf96831208d4e7f2c358412ad8fe58638bdf962f8ab7e585ffb5f963ffe97e58b4ab9f97700aa7e5f762b1f9617ea87e58b86bef97c7cabbe58404b6f9618129be58513baf9616aeabe58eebb2f962fae8be5851bbcf968526b3e58b19b4f974f4a93e584ec9164bc7cb080151f2c31c587cb17c541f2c7cb5fbcb0d635ef2c2ffdbbcb1fff4ef2f2395dbcb17df56f2c7f7d9bcb0a3f46f2c58fdebcb1e3f5af2c24fdabcb0d674af2c2d9dcbcb0a7752f2c33bd8bcb089f42f2c5c3df3cb0d3f5cf2c58cdb3cba7a54cf2c2765d3cb0a6154f2c7e8593cb1ff944f2c7c05e3cb528358f2c78cda3cb0d3348f2c5ccdc3cb08b350f2c2acd83cbd8b940f2c20bdfdcb09335f72c2ccdbdcb1f334f72c32cdddcb16b35772c58159dcb1e6b4772c252dedcb08eb5b72c212dadcb09ab4b72ca525cdcb15d95372e49958dcb09af4372f9395f5cb2af15d72c336db5cb0adb4d72c5b6dd5cb0beb5572c7fad95cb0c1b4572c5e6de5cb1ffb5972c341da5cb1ec74972c5fedc5cb0bbb5172c581d85cb0a474172c824df9cb1e035e72c240db9cb358b4e72c578dd9cb08535672c29f599cb1f934672c5995e9cb0aed5a72c24b5a9cb1e494a72c77f43f99e4e58f96a93963bd6c4e58b0da139617d6f8e58f0dae39619b6d8e58443a63961432e8e58b0caa39611d22670e472c5f1511cbf4a57872c58cd61cba7a56872ede9521cb09d97072e7d9541cbcf656072c319d01cb0b6f7fb2c7a7d7ecb085f6fb2c357c8b259f658638bbd961412af658b04a7a139ecb080147b2c21c5eecb1f2d5bb2c358daecbac654bb2fce95cecb0ced53b2c340d8ecb0c8343b2c2a0df6cb16835db2c205db6cb0dbf4db2c77fdd6cb0a6155b2c7e8596cb1ff945b2e5e15e6cb1f0159b2d4a0da6cb1e3349b2c34cdc6cb173351b2c22cd86cb0ab341b2f62e5facb172f5eb2c24cdbacb0b334eb2c7ccddacb0cb356b2c5acd9acb0d7346b2c322deacb0b4b5ab2c79adaacb17f34ab2c252dcacb16f352b2c23ad8acb084b42b2c26adf2cb29495cb2c5765b2cb92654cb2c29bdd2cbbe6554b2c77ad92cb0beb44b2c336de2cb084758b2c5865a2cb279948b2c240dc2cb1dc950b2c236582cb16cf40b2c5ef5fccbb4f919b46f9961802de658be2a799778caee65866dab99615b6ce6585f5a39963fd6f665869dad9963c76d665f532a59963ed2e66584a0a99961952c665865ca19962d72fa658f92ae99613a2da6585bca69962c620db0f532c5f1554cb17796532c35e514cb16317932c7c9564cb0db16932c2744157192658b96b89962f86a2658f98b0996a03e8265863cbf196193a1facde32c2865b8cb2af14e32c7ea5d8cbf7a505376b1961002cc658be2a31963e5af4658fb6ad19613ced465845fa519611fee465ee02a919615fec4658423a1196148ef8658530ae1963f42d8658ffca619617d6e865860daa1963e02c865a941a21963bd6f0658b6dac1963c66d0658699a41961166e0658497a81961266c0658599a01961966ffa58b02afe963cd6dfa584a5a7e961096efa5850cabe9655e2cfa58fd4a3e963f5ef7a58be1bd0936f4b0d8f6bd2c5a3d2f4b0d0f73d2c7c9de749a7a58400b1e963cba87a58b9ebee963e1ebba584c7b6e962e4e9ba585c7bae9614c2aba58fd0b2e963ff28ba5ec5c87c03e74b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeab585daaaad62ca2cab58539a2ad63ce6f2b58499acad63e66d2b58655a4ad63ed6e2b586b5b54e3456b2949615ae4a543bd182b5ee5abf2d62e4ebcb58b9ebb2d3b96b0ad94e5af75e4edb1ecb58be2ab2d613b2ccb597f8a32d67d12f4b5b351ad2d64b42d4b5f100a52d62c0ae4b58602a92d6154ec4b5a78587a9b096b0bff7c5ac5ffd716b1fff6c5aeda55316b0835745af02d5516b0a7f645ac59fd116b097f785ac5b9d616b16d7685ac5ddd216b09ef705ac5cfd416b8f39041f702d62f8a80b586b1bfcd617febf358fffb7cd7466a9f358f69bbcd62c66af358be9b3cd610668f358f7fbdcd62fceb7358bebb5cd63dee9735840fb9cd614bea7358f5fb1cd62efe87358b1fbecd62e26bb358ae3b6cd618369b35840dbacd62e0eab35c59ab2cd611b2e534c59ac2ffde66bb805599ad637da66b1e8f499af4e5528a9e335c2a4bc303466b0bff619ac7ffd066be3d57e9ac7bfd7a6b17e76e9ac5f5d3a6b1ef7769ac207d5a6b0a5f669ac7afd1a6b177f7a9ac58fd6a6bb1356a9ac7a3d2a6b0ad9629a794d617fea535f3ea8277b8a6b68df429ac5ec5f26b1fb15c9af12e5b26b29294c9ac5aadd26b09ab549ac7ccd926b16b3449ac5bcde26b0ab36f4a6c4d62f8ad13585ffa44d76faae135fbeaa84d613bec135dc02a04d64696fe3586b9af8d616e6de358bb9a78d611e6ee35ce9cab8d61266ce358599a38d63e66f6358b59ad8d63cbad6358679a58d617e6e6358bc5a98d63c96c6358655a18d63ed6fa358f75ae8d62be6da358525a68d63ce6ea358fa5aa8d62ed6ca35f82aa28d65292f235de92ac8d7b2aad2358697a48d62bb2e235c932a88d610dec235f61aa08d61a92fc35b80eaf0d6185adc35cb0aa70d642c225a0f61ac2ffd586b8c35661ae9b54199d8c358be2bd0d62e5ab43584b1b50d62e5294358522b90d611b2a43586c8b10d674ca84358528be0d613c6b8358508b60d63e26983586c1ba0d61946a83586e1b20d63f5a88358b76bc0d7bfaab03585f5b40d619b690358b1db80d61b76a0358f23b00d610328035bbafbff563e86bfd58b3c832e3bfab1deb4feac576ddfab25a157eac34659fab161947eac896c3d31f7d5846cb9f536fab0bff6beae9f552fabfbd504ef79f5641f6e478d3eaee0158fab73ff43eaf4e551729fbd5846ca63a377ab0cab6deac5aad37ab09ab75eac24cd57ab1f3365eac5acd17ab0d7379eac5bcd67ab0ab369eac5ec527abf5d50fd878f563ffea3d5ee6ab0f56147e83d5849fbf75616cebdd585abb775614ee9dd58677bb756113eadd595e5b37563cba8dd5e4cab9753ebab08015aeac21c5abab09314aeac2cc523f1e5d58be2a97563ffec5d58fafa1757700af9d5ac6fae7564696d9d58b87a67561ae6e9d585b9aa7562ee6c9d58479a275613b2f1d58499ac7561666d1d58f99a47562d66e1d58679a87563e16c1d58f45a07562f16fed58655afb563ed6ded58f75a7b561496eed58b75abb562ed6ced594a4a3b57b2aaf6d58417adb562c0ad6d58fffa5b578daae6d584a7a9b5619b22124e36ac21c50dab17c57d6ac258d75ab0b196d6ac5ca535ab0a45756ac246555ab9809656ac236515ab3a65796ac364565ab17bd696ac79f525ab09e3716af250545ab0d83616ac780d05ab0cfd7e6ac2d6579ab1fc522347735614ea9cd5e03cbb3561ac6acd58f2eb335789aa8cd58b09bd357c9aab4d586c7b535615b294d5866ead903c9abc995526af7e543bbdc4d58be2a135734aaf8d584f4ae35613b2d8d5e46aa63563bcee8d58eebaa3575f2afce0e46ac5f1511abc655786ac5a5561abc155686af035521ab1fa7706ac7e5d41abc0556e18703562f8a80d5a635bfd573eaabf558b33b7d562caedc54cfaaf2d55deab08d957aac8d2d9eab0d7347aac2dcdeeab17735baac23cdaeab09334baac2ccdceab1f3353aac5acd8eab178b43aac32adf6ab1f6b5daac292db6ab176b4daaca525d6abd95555aac8494b9e1cb558600a2d5722aaf3558520acd5611b2d35591a5a4d561ae6e35585b9a8d562ee6c3558479a0d561266fd558599af5563e66dd558b59a75562f16ed558655ab5563ed6cd558525a35562ed6f55594a4ad557b2aad5558b4ba55562f8ae5559092a9556152ec55585bea15564f32f9558522ae5562e5291f0ecaac5cb532ab4f0b74aac210d52ab083164aac776512ab0ca378aac78e562ab0dc368aac77b43f5991558be2b8557f9c2a155c62aa01e382ab0c7140aac5f15fcab0d635f2ac2e35bcab178d4f2ac339ddcab0cd7572ae55459cabf479472ac5815ecab0c055b2ac5ef5acab0b7d4b2ac28bdccab0b4f532ac3365db01c655dd2aa1956dafefa55bc608337b74ab1f6f6d2ac236441f59a55cea0ba95794aaaa55de2a8223b94abf255452aef1541a1df255e92aac95778aa1e0ee92ae895524abc255712aef1543e4da255de2a834db84abbc55412af3c55f8ab089752dc6f157132a2928ee2aec04538ab1605762ac301558ab17cf662ad3c2c2d5d8c558b02bd156180ab455845bb51569e160ab6ca2acaf2dc8ab99f9522ac2ffd88ab21c9422ac277df0ab25a15c2af55e59b89d8558b51a61563d86ac94f42ac254550ab0d51642ac200510ab946904387c1562f8ab05585ffb41562c0a90558602b81561a5ea055a785821bb80ab1605402ac3015ff2b1dcf5fcad3c2c195ddf958b4aa7e562e7aef95846cad9035f2b17c567cac5cb51f2b58df7bcac8d2d6f2b168f6bcac35cd2f2b08f373cac58154f2b0c0563cac24cd0f2b16b37dcadd87d772b1faf6dcac5e2d372b1e4b75cac5dad572b0dc365cac3275e8498b95e74abce561836b3958fcd9828ba72b96050f9664e5618e2e3958423a8e562c8ec395e6caa0e5617d6fd95850daf656139add958bcda76563c0eed958484ab656e03a24e8e6cac211d1b2b16477acac2fad6b2b0a1b6acac5e6d2b2b1e0772cadc0741a59a5958683b16562e0e859585f5be6561836b9958423b66562b8e9995dbf88580bd32b231954caf4d058529) (ReplayFast.packedGroup 6 0x17ff7646c7ffd591b89756646c7995191b09657a46c3595691b0b656a46c5d95291b08677246c299d491b08576246c295d091b17b77c46c35bd711b1f1f6c46c2a7d311b099f7446c5e7d511b0c5f6446c797d111b16017846c7805611b16ad6846c58cd211b0a757046f87d5411b0bf56046e7c35011b57f97f86c27657e1b62536f86c5cf4af259f0d8be2bbc37cfeaaf0d858fb3c363ff28f0da7ecbdc36cfdeb70de686b5c36155e970d8402b9c37761aa70d8f2eb1c362e7a870d8487bec3615b2f80cdd86c21c5b61b17c54d86f9185d61b1f595586c2195961b09d94586c7b65e61b090f5986c293da61b21254986c7ccdc61b17735186c7ec5861b17b14186c2f45fa1b0d315e86c23c5ba1b1ef34e86c5acdda1b0ceb5686ca5256a19cd0d9007a34363e62f50d8be19953b6a1b08716a86c31c52a1b17c57286c258d4a1b0d636286c32950a1b1ea57c86c2e95721b1ed96c86c293d321b0d917486c8495521b1f336486c5dcd121b0d0b7886c78ad621b0d6b6886c7ec5221b17b17086c2745421b0bd16086c34c5021b2c017f06c23c57c1b09336f06c2bcd3c1b0a737706c2d2d5c1b35056706c2ccd1c1b0a117b06c7f2d6c1b09eb6b06ce9952c1b09e37306c7c4d4c1b0d836306c31150c1b0ca37d06c35d5741b17256d06c2b0d341b0af57506c2135541b0b356506c33f5141b0a597906c57a5641b1dc96906f5035241b0beb7106c5e6d441b1ec76106ce845041b17137e06c5735781b09096e06c2e25381b0c5b7606c296d581b1feb6606c306d181b0c477a06c24ed681b0d475206750362c76940d8423b90363c8ea40d84dcb10361006840d8b3e87d0bf01bbff55c06c7ccdb01b08eb4c06ca525d01bdbf95406c25ad901b0b6b4406c5dade01b0b335806c32cda01b16b34806c302dc01b0b0b5006c23cd801b0be94006c5ec5ffeb868905946ffd610e2dff58bb9a7fd61ad6eff58fd8abfd62f62cff585e8a3fd61a62f7f58478adfd63de6d7f58b59a5fd619d6e714f3fac5f154feb169563fac7fe50feb8bf57dfadb5fd77eb1f596dfac276537eb1ed975fac243d57eb0a4f65fac33753de98bf58f2ebcfd63f2ab3f58b65b4fd63d9693f58ae5b8fd63b96a3f58499b0fd6166683f58659bf7d62d66bdf58fb5b77d618169df58fb9bb7d616d6adf58b85b37d652928df58fd8bd7d63d46b5f5e2fab57d6121e95f5856cb97d617d2a5f5cf7aae3d38beb288142fac28f5f3eb0d075cfac5c1db3eb0beb4cfac306dd3eb087b54fac7bed93eb0c0744fac5f1de3eb1f9b58fac2beda3eb15c748fadc075c029e1f5b9ffa87d75972c1f5ccbaa07d7f2eafef58487afbd615b2def58bfca6bd33deb1f95777ac5b2d5deb09cb677ac772d1debe1f97b7ac24cd6deb1f336b7ac5acd2deb0cf3737ac7a2d4deb1f6b637ac79cd0deb1f4b7d7ac5c2d75eb29496d7ae0de44a219af5ec7ababd6161aaaf5866eb2bd63f2a8af58b65bcbd63d96b2f584e5b4bd62b9692f58ee5b8bd7c3f2a2f58499b0bd6166682f58f99bf3d61966bcf58b59b73d619e69cf58f45bb3d63ed6acf58605b33d63ce68cf58fa5bd3d63ee6b4f585b5b53d62e1694f594a4b93d63f62a4f59288b13d617d284f58f51be3d706f2b8f5861c82ca3b1eb17c54c7ac2c7dd1eb2641547adaffd91eb2799447ac2195e1eb0ca5587ac7a95a1eb0ba5487ac293dc1eb3db9507ac849581eb0c1b407ac7ccdfeeb081b5fbac236dbeeb093b4fbac5ceddeeb177b57bac5dcd9eeb0b2b47bac35adeeeb9a855bbaf55d5aeeb0d0d4bbac7ec5ceeb17b153bac27458eeb163143bac3005f6eb08715dbac258db6eb200f4dbac34c5d6eb67ef55bac2abd96eb0bd145bac7de5e6eb2c0159bac23c5a6eb0ac349bac24cdc6eb1ef351bac29cd86eb350541bac5acdfaeb0a115ebac33adbaeb29494ebac328ddaeb1e8356bac360d9aeb09b946bac278deaeb09c15abadfa455009d5758600a55d63e5ae5758450a95d62dd2c57584a0a15d614ba3718fcbac5f1572eb09d96cbaca20498d5997586b0ba5d612c2a975858fb25d74faa090ec4bac2005e2eb087158bac5f15a2eb0bff48bac5ffdc2eb1fff50baea6d582eb0b5140bac5d45fceb1f515f3ac2345bceb16274f3ac345ddceb0b97573ac315d9ceb0d57473ac7d5deceb0ad75b3ac275daceb0bd74b3ac20ddcceb1633533ac29d58cebd475433ac5e85f4eb9a755d3afa3e5b4eb0d617eda669d62f8aea7585faaa9d7d1f2ca7586b0a29d63ff2f27584ecac9d61b62d2758f2ba49d61ae6e2758479a89d62e7ac2758499a09d62d66fc75b351af1d67d12dc7597f8a71d7c402ec758f25ab1d61956cc758fb5a31d62ed6f4758602ad1d65292edb4ea3ae1ed528eb0ad9723ac5fe548ebdfb5623afe1d508ebe2314c3a7e1d6e7feb875d65cb61d71f6a98758f2bba1d619baa87585d8b21d62e5a887586b9bc1d63ee6b0758479b41d68a3290758499b81d61966a0758b59b01d6195680758fb5bfed61616bfb58bb5a8ad3bf6b0bf54fdadcffddf6bacb957dae3ed59f6b1e0d0f2b63ed64c82f7b593ccaded6192ed7b58f58a5ed61ae6e7b596a5a9ed61266c7b586558a4a30f6b17c57ddac7c5d776b09d96ddac7fe5376b1eb175dac35cd576b08f365dac24cd176b16b379dac792d676b0cab69dac7dad276b176b71daca525476bbdb561dac2fd5076b0b0d7edae9f543cadbdb58be2b76d79b6a9db58602bb6d63d2eadb5c932b61539b6bb5b546dac795deb6b173d7c906d6d64392f494eadadcffd2b6bacb972daca2054b6b66a362dac240d0b6b27997cdace25d736b5f956cdac5ef5336b171d74dae64c5b2a1a9b58ffcb46d3936b0c7144dac358de36b0b8d58dac5e342c59d1b58686a46d61002e1b58438a86d62f8ac1b585ffa06d62ffefeb58fffafad7096adeb58f70a7ad613c2eeb58af0abad6144eceb58493a3ad6174ef6b58633adad61aced6b58fb3a5ad615cee6b584f3a9ad617cec6b5840ba1ad7962afab58b19aead614eadab5c15aa6ad63cce))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3f7056c22fd415b16bf6056c26fd015b0dbf7f96c79c57e5b0d716f96c5f7d3e5bcb157796c58cd5e5b0a756796e5cb51e5b1f597b96c27656e5b1f0f6b96c343552f1972dd196b9cb617eaa72de596b1cb7f9c2872d867cbecb611b2bb2dcd96b6cb6bffe1f0ecd96c5f15d65b0c055596c5814d7ddcb2d846ca2cb7a65af32d8b9eaccb752f21f0ee996c237d265b0bb531e778cb6182a1634d196dcffd865b6bff4196fe5d5fa5b08df5e96c7c3dba5b0ad95d8a674b61002ed2d8be2ab4b62e5acd2d85ffa34b62ffef52d8fffad4b7cb9ad52d8ba4a54b63e92e52d8464a94b61992c52d8f13a14b61a4ef92d848bae4b6162ed92d8b5ba64b63d6ee92d85dbaa4b618eec92d8f3ba24b616eef12d8fbbac4b611eed12d8b7ba44b613eee12d8afba84b62c66c12d853aa04b7b05afe2db9ffaf8b75972de2de516a78b62f42ee2df316ab8b7ec5ace2db351a38b68e46c8f8fb16ca2056c5b26416b16c24dd2c5b0b610fdb798b62f8aa62d8432b18b613b2862d9edcbe8b6126eba2d860db68b616c29a2d840dba8b62ef6aa2dcd4287edb945b17c54516f50b5e45b27995916c2cdda45b08d94916ef0b5c45b09d95116c24dd845b17f94116c57a5f85b2d2506856f0b6cd46dc2deaaca70b61206ec2d8f01ab0b6712ecc2dafcaa30b6acf6f42d8fdbad0b6176a97ccea16ca205285b26417216c24dd485b1fb76216c2b65085b17f97c16c7835705b0bb55de6760b617ea982dc016ba0b7405aa82dc416b20b62e7ad378c416c7edde05b0bb55816c7fe5a05b08d94816eef35c05b30e1049b680b751f2c02d8b9eb23e3005bc3cd7fe6c7edd7f9b0bb56fe6c35853f9b08d977e6c5f155f9bd7cd67e6c27651f9b1ed97be6c24dd6f9b17f9303c75f365e1297cd8f01b9f3619fa343ad3e6c7cb58f9b164d43e6c25f5f79b4ce94b666ef362bd2dbcd866ea6f363c16ebcd8685aaf361616cbcd8499a2f363e66f3cd8659acf363ed6d3cd85b5a4f365292e3cd8f51a8f361b06262ae1e6c7fe5079b9dcd7ee6c24dd7b9ba8f96ee6c2b6546f19dcd8be2bb73613b2adcd97f8b37364b428dcdb351bd7367d12b5cdf100b5736180a95cd8b02b9de3cb9b17c552e6c5cb58b9b096342e6c2ffdf39b17ff5ce6c7ffdb39bd4cd4ce6c36b5d39b1f3d54e6c32f5939b16bd44e6c5b8de39b1ee758e6c579da39b1ed748e6c575dc39b0cf750e6c2fbd839b1f9f40e6c32fdfd9b0b7f5f66c7dfdbd9b0cad4f66c7ab5dd9b0c7f5766c30fd9d9bcb154766c58cded9b0a755b66c7fe5ad9b08d9536665b37cd1ae6cdf93cb08534d9b0d0d6366d8e250d9b17c57d66c2ffd759b0a8f6d66c2765359bf4cd7566d9a8d559b2ff16566cfa25159bbcc97966c5b7d659b25a16966c8d2d259be2017166c7dcd459b08f36166c3015059b16057e66c32cd799b16b36e66c5ebd399b1e2f7666c21ad599b176b6666c5f0d199b08432b567d3362e7ab4cdde6485b7ba99b17c54a66c5cb5c99b09635266c2ffd899b17ff4266c7ffdf19ba64d5c66c5eb5b19b0d034c66c2c0dd19b17035466c7c0d919b08834466c338de19b1fe75866c305da19b1fd74866c30ddc19b1df75066c587d819b095f4066c2efdfe9b08ff5fa6c2ab5be9b0b634fa6c5bfdde9b1e7f57a6c78fd9e9bcb1547a6c58cdee9b0a755ba6c2365ae9b1ff94ba6c5f15ce9b8d4d53a6c27658e9b1ed943a6c263df69b0acf5da6c3435b69beb4d4da6c33755e29eb4d8438aad361b22cb4dd1a6a2d361266f34d8679acd37ba9ad34d8b62a4d3611e2e34d94f0b1983469b0d7361a6c332d069b0a2b7ea6c7cad7a9b4d3f0fd87753646969d4d913abb5361ae6ad4d8666b35361a627798c6a6fe535ea9b0bf55aa6c8d2daa9b08f34aa6c5acdca9b176b52a6c328d8a9b0a2542a6c24955c99f94d8400ae536e7fed94db5ffa6536f90ee94dfcbaaa5362bbec94d8f2ea2536131ef14d8586ac5361546d14d8f35a453616d6e14d8bb5a85361266c14d8659a05362d66fe4d8f19af9361616de4d8479a79364a22ee4dc14a82fa35c9b17c56726c2fd51c9b7eef7b26e75e56c9b44b96b26c79752c9b0b2f7326c2015f9c1a64d8438b19362f8a864d84b1be93617feba4d8bffb69363ffe9a4dc146ba936160aaa4d8b82b29363e0a8a4d8442bc936190ab24d86d3b49362f4e924d86cbb89362f2ea24d84dbb09363cde824d84b7bf13611debc4d8577b71363dde9c4d8ef7bb1363fdeac4d850fb31362ce28c4d84b8bd1362ec6b44d8b19b513614ea944dd946b9137ef1aa44dec26b113611b2844de826be136f90eb84d85faa2133b09b17c54c26c33e5d09b17f95426ec045909b09d90b07621362f8af04de826ac137751ab010e826c2005209b17c57026c2765409b1ed96026c583d009b084f7fc6c36457f1b36a56fc6c7ccd3f1b168b77c6c362d5f1b0a6b67c6c79651f1b4f3919207de362f8ab78d86b1b5e363cba978dd546b9e372b1aa78d8bb7b1e362e7a878d9320bee362c1ebb8d8683b6e362e0e9b8db9ffbae3615b2ab8d8bfcb2e3617d68b8d860dbce36106ab38d8b2ab4e361b76938d8f7db8e363f36a38d857db0e362b8e838db80ebf63611aabd8da25cb7636993e9d8de10abb6362b9ead8d8457b36362e268d8d8ae2bd637ab1ab58d8f6ca55e3ab1b775f4abc656362f8ae58d85daa96376d1ac58d84eca16365102f98d846cae637ed1ad98d8bdea663616fae98d8427aa6361002c98d86c8a263612a2f18d8539ac6362ce6d18d8f39a46361266e18d8599a86363e66c18d8f45a06361516fe8d84e5afa379dc2de8d8f2ca7a361132ee8d862aaba3610aace8d8f7ea3a361a42b000fb46d943d4b29b68d8b07b5a3615b2968d8bfc9a3e3cd1b164d485c69a361802c68d8428a1a362dc2fa8d844082b83751b44b96d46d327d351b15cf7546c2014115daa8d85fab2a36e7fe8a8d9320bca363c1a176ed946c5e85a51be28d4946f38549d79e28d86b0a8a362edec28d8b9e93af3051b08017e46c5f15791b172d6e46c2ffd391b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171d438ec7ee5f63b26c162c46ec762d2adb1df58ea6c76121af51cf58ec7b85563b0a27658ec2e9d163b0c67798ec7d9d663b1ee7698ec7f9d263b38f1718eeb2e5463b73ff618ec29cd063b1e737e8ec2fe57a3b25b36e8ec24cd3a3b1f33768ec9e655a3b0cab668ec342d1a3be1b104537d47610e2b51d8be2b547612c6951dce56b94779edaa51d8582b14763e0a851d8442be476190ab91d8bd3b64762f2e991d84b7ba47615dea91d8af7b24775972891db9ffbc4764b66b11db6bfb447610ca911d85d2b84761b22a11d9edcb04761836811d8563bf8763cc6be1d8b31b787748029e1d8561bb876780aae1d9acdb3876115e8e1d857cbd87610d2b61d8fdcb58763cb2961dabd88352bcc3bc8c9530ef26c58c3b1e0b430ecceb5bd29fa1dce56ae87617eada1dd10ea68763eceea1d8fabaa87615deca1d854fa2876197ef21d85dfac87610fed21d8447a48762e1ae21db1b38337b443b0801610ec21c5043b9cad7e0ee9075783b17016e0ec5d45383b1ed7760ec7f5d583b1637660ec7c5d183b170d7a0ec795d683b0bf96a0ec2ed5283b0c15720ed29e43f61a41d8b96b107612c6841dce56be077103ab81d86d6b60762dc6981d8f73ba07619fea81d8547b20762e1a9f14c40ee72b5e03bdfed580ec7b85a03b17a7480ec299dc03b0c17500ec785d803b1f27400ec5c35ffdb0bf95ff6d0d9c12cddfedce56a7fb7cfdaefed8f32abfb618cecfed84b7a3fb612bef7ed8bafadfb61a1ed7ed8b86a5fb6c6ce171ef3f6e72b54fdbf3ed63f6c2e3d0fdb098f7df6c5c9d77db090f6df6c583d37db170d75f6c2c3d57db0bb565f6c305517dbc8a926dc7cfb7395ab3edeef6b4fb6144e93ed8bcbb8fb614aea3ed861bb0fb63c6e83ed8b86bf7b617f2bdeda1b38255bbbdb08014ef6e72b5dbdbf76d56f6fa7b59bdb0d0146f6c7f9debdb16175af6ce3c5abdb170d4af6c29cdcbdb1e7352f6c799d8bdb093342f6c7ccdf3db0bb55cf6c3055b3db0cab4cf6c272cbda1e9edce56aa7b719dac9edecb6a27b617f2f1ede0f6ac7b616bed1ed8b8682c7b23db9cad70f6c347d43db170d0fb7707b7395a81edde76bfbb62e1abeed868fb7bb62bfe9eed91a5bbbb61ae6aeed8bb9b3bb612668eed8f99bdbb63c66b6ed8679b5bb63e1696ed8f45b9bb61956a6ed8f39b1bb785da86edb351bebb7b3c2baed8b96b6bb63e5a9aedce56babb690b2aaed858cb2bb64f328aed848cbcbb6108eb2eda2c4b4bb617d692ed8f7eb8bb61a0ea2ed9b2887eb385db17c54176e72b5f9db1ed9242c6f3b62f8adcedce56a73b63edeeced85efab3b6dafecced8f6cbe5b319db08717a76c258d69db16956a76fa3b529db1e6f7276c307d49db16716276c25c509db1f637c76c2fe571dba86d6c76c2ed531db08dd30477a3b61002a8ed8be2b23b62e5a88edce56bc3b79edab0ed84b2b43b61aca90ed8bb2b83b61adea0ed8b2fb03b62d5a80edb6bfbfdb63db2bf6d85dab7db6149e9f6d85fcbbdb6172aaf6d994db07e39edb0bf95e6463db617f29b6cfbb6e72b56edb1e5d6bb6fadb52edb0b0573b6c2e9d4edb0d6f63b6c587d0edb0d1f7db6c5c3576db0bf96db6c7dbd36db7d675e187adb7395aab6dc1b6b2db62c2e8b6d9c78bcdb62e1ab36d8f39b4db63cce936d8f99b8db6176aa36d860ab0db613960854c1b6fc5b5fadbdd6d5eb6c2fe5ead9dd6d84b1a75b7395aed6d8671ab5b62bfecd6d8b86a35b77e2a15defab6c5f156adb9cad6ab6f29b52adb1ed972b6ea5b54adbd96d62b6fe5b50adba6790f677e5b62e1ab96da82c8793bb2db9cad4cb6c247dd2db170d0bb76a5b612c6c96da1b3a25b63ec6a86cf8b6c200562db172d68b6e72b522db096570b6c359542db1e6f60b6c580502db16ad7f36c2d7d7cdb170d6f36c2c7d3cdb0bf97736c7e555cdb16cb6736c7b2d1cdb09cb7b36c572d6cdb1dcb6b36c24cd2cdb0b337336c7ccd4cdb0cb36336c5acd0cdb0cf37d36c302d74db1e736d36c7dcd34db170b7536cf8b554db3e7d1895729b7395a8a6dc936bc9b61a7ab26d848fb49b617f221aac936e72b5c4db826d5136c247d84dbdb1505ef609b61ac6fc6d92d9af1b6107adc6d8aeea71b61a0eec6d8b83ab1b7ecf2cc6d85f5a31b61836f46d843dad1b63df6d46d8603a51b6108ee46d8fcda91b615f6c46db80ea11b7902af86d8b89ae1b62ca6d86d85fca61b750dae86d8bb7886ab50db0bb56436c84ad10db1f337836c7d2d60db15eb6836fec5520db08717036c258d40db0bff6036c5ffd00db9cad7fd6c5c157f5b1f056fd6c5d8d3f5b1dd30b927beb610e2afad84b1b3eb63ffe8fadce56bdeb6151ab7ad8f46b5eb61b1a97ad8f71b9eb62ecea7ad8473b1eb62eae87ad846bbeeb612eebbad8b77b6eb6193e9bad8b4fbaeb63e7eabad845fb2eb6137e8bad86dfbceb63ce2b3ad86b8b4eb62fbe93ad8fdfb8eb63e1ea3ad853ab0eb615b283adc8d6bf6b617eabdad8b86b76b611be9dad85fcbb6b6176aadad860ab36b7535a8dadfc30bd6b63cbab5ad842ab56b62d9695ad8ae5b96b63b96a5ad8499b16b6196685ad8b59be6b63c66b9ad8655b66b63ee699ad8b85ba6b701728930d4d6c5f15935b1ed944d6c353de35b608f58d6c3645a35b08dd624a646b62f8ae1ad8f96a86b61ac6c1adce56a06b6e7fefeadd65cafab64b66deadbe43a7ab610caeead85d2abab67b72cead860da3ab62ef6f6ad8563adab63cc6d6ad8b31a5ab74802e6ad8561a9ab6780ac6ad8feca1ab66b36faad85a1aeab61b5edaad8576a6ab615f2eaad8434aaab6118acaad8611a2ab67d8af2ad8b89acab63e66d2ad8f63a4ab61056e2ad85f5a8ab6180ec2ad8596a0ab678cafcad846faf2b61b22dcad85dab8cb3395b08717656c5f15595b09636656c2ffd195b17ff7a56c7ffd695b0b236a56e74b5295b0a8d7256c5a35495b1e8d6256c2635095b0d8d7c56c7b8d715b17676c56c239d315b17577456c235d515b16776456c25dd115b16ef7856c327d615b169f6856c2cfd215b) (ReplayFast.packedGroup 6 0xe33d93cca8cf610cac33d85d2a0cf6149efd3d9edcaf4f61b22dd3d860da74f6158eed3d8b31ab4f63cc6cd3d8561a34f74802f53d9e02ad4f63fb2d53d85a1a54f66b36e53d8576a94f6155ec53d8611a14f6118af93d857cae4f610d2d93d8b89a64f67d8ae93d928caa4f63e663304e49ec5f15127b1f2d789ec358d627b9cad689ee88f5227b0a8f709ec2e3d427b098f609ec223d027b08977f1ec5c9d7c7b0d0f6f1ec783d3c7b1f27771ec583d5c7bb495671edcffd1c7bacb97b1ec21956c7b0ba56b1ec7b652c7b25b3731ecf6e54c7b080f631ec306d0c7b0d917d1ec2b1d747b16636d1ec798d347ba401751ecf015547b0b43651ecd66d147b0aed791ec283d647b0c23691ec5c4d247b2519711ec2034895da23dce56b08f7707a823d848fbf0f610febc3d8b0bb70f62ebe9c3d8f0bbb0f63c6eac3d868fb30f6e7fe8c3dd65cbd0f617f2b43df21eb50f64c82943dde6482f7bc87b2799421e690f63f62c43df30e85ec3087b9cad7c1ec203490b1b83d8be2b60f7763a983de01eba0f618cea83d8b33b20f62cae883d85b7bc0f63d3eb03d8fcfb40f62e3e903d869eb80f6bcf6a03dc2029f21b807b0801401ec21c5ffbb172d5feec2ffdbfbb9cad4feeff775dfbb1ee157eec57859fbb1de147eec289defbb0ba75beec7d9dafbb1ee74beec7f9dcfbb38f153eec799d8fbbacb943eec29cdf7bb1e735deec2fe5b7bb0d3d4deec9e65d7bb093355eec7ccd97bb08a745eec7a2de7bb0cab59eec342da7bb1fab49eecb695c7bbaa7951eec2b7587bb1f1d41eec29a41ab1fddd8b96af77612c6dddd85ffa7777395aedddd8eeab776117acddd865ea37762d7af5dd8b71ad7762bced5dd8aeba577617dee5dd865fa9776195ac5dd8f56a17762dbef9ddd65cae77617f2d9dd869ea67764f32e9dd8fa7aa77712f2c9dd856ea27762f56f1ddaec487eab63bb0c7168eec358d23bbc59d70eec782543bb0b0560eec2a1503bb16857f6ec7a157dbb1fa76f6ec7e5d3dbb161f776ec7bc55dbb0bf1676ec7f8d1dbb0a137b6ec7dbd6dbb0bf96b6ec34f52dbbad5d736ee1b754dbb171d636ec203518b986ddc06ebeb77b4babadd8b3eb6b763bca9adddee4bab763d06aadd85a1b2b763b9e8add8418bcb77a9bab2dd8423b4b76148e92dd85f5b8b761836a2dd8ef5b0b761b3682dd8badbf3761a76bcdd85a3b73762ef69cdd8563bb3762eaaacddc2a4b33762cc68cdd8658bd3761a46b4ddeaba825e3a9bb27994a6ec313dc9bb0bc9526ec2e1589bb0939426ec312df1bb0a4b5c6ec592db1bb09334c6ec2ccdd1bb1f33546ec78cd91bb0cf3446ec32ade1bb1f6b586ec59cda1bb174b486ec77cdc1bb168b506ec29ad81bb36c9584a603762f8aff5d85d2afd762f4adf5d8502a7d7726baef5d8600abd762cfacf5d8ef2a3d761206f75d8423add76188ed75d8523a5d762c8ee75d85f5a9d763fd6c75d860da1d761436fb5d8ef5aed761a0edb5d84fda6d762ef6eb5d8f03aad77e18acb5dc2a4a2d76b76af35d8696acd761282d35d8b9aa6f6326bb1f2d71aec2bb546bb0d0761aec2c1d06bb0beb7eaec7fad7abb1e476eaec231d3abb174776aec348c8775ad5d8be2b3576101a8d5de62ebd577e2bab55d85d2b55763c0a955d8502b9577073aa55d8ee7b1576195e855d93ccbe5761062b95d8627b65773f3a995d8fd8ba5761792a95d8f34b25763ee6895d9d65857a3e2bb17c558aef6975a2bb167d48aec7795c2bbbdc950aec7a0d82bb0b4340aec773dfcbb08315f2ec7ec5bcbb0d734f2ec2dcddcbb1f73572ec24cd9cbb0b33472ec32cdecbb178b5b2ec292dacbb0b0b4b2ee1975ccbb839d532ec21958cbbba5d1ecc619764f32fa5d8627ae976170a39c4ed2ec300534bb1f2d752ec2bb554bb0d07652ec2fad14bb169b792ec256d64bb163b692ec35ed24bb0847712ec791d44bb08c7612ec9e6504bb1e637e2ec330d78bba39d6e2ec2f9538bb1755762ec270558bb1ec1045c731762e3a8c5d8b96bd1773f3ab45d91a5b51761ae6945d85b9b91762ee6a45d8fb9b1177c162845d8499be1761666b85d8f99b61761966985d8fd4ba1763c66a85d8679b21761956885d8f59bc1762c56b05d8455b41763e96905d8585b81763f5aa05da65fb0176a37e805d8657bfe762c46bf9d8b31b7e77492a0d78cfcec5f15df3b172d57cec78159f3b0a0547cec773def3b0caf5bcec20c5af3bbbd54bcec7ec5cf3b1fad53cec35cd8f3b0b7343cec5dcdf73b1f735dcec590db73b09334dcec2ccdd73b1f3355cec32cd973b1e3345cec33cde73b1eb359cec58ada73b08ab49cec7d2dc73b0b0b28df68e761462c39d86d4822e3073b0c017ecec7cb57b3b08476ecec291d3b3b0beb76cec306d5b3b1deb66cec33ed1b3b0d077acec5ded6b3b08d56acec2bb52b3bf0c572cecc6954b3b1de5719a71677633a859d8577be677936ab99d866fb66763c0e999d85fcba6761a7aa99d850db26762c8e899d93ccbc677bd3a0b4ed8cec5f15a33bc49d48cefba75c33b095750cec34f5833b0bf940cedf21dfd3b1ed95f4ec2a5dbd3b0d914f4ec2034c0b1ee9d8406aba776d3ace9d869ea3a764b66f69d84b39cffb6d3b17c56b4ec7cb52d3b0d63734ee72b54d3b7c87634ec21950d3b1ea57d4ec2e95753b1ed96d4ecd6e5353ba49d754edcffd553b3db9654ec306d153b177b794ec2b1d653b1e63694ec598d253ba401714ecf015453b359b614ec2d0d053b0aed7e4ec308d793b17136e4ec7b1d393b2519764ec2fad593b1789664ec301d193b0b2d7a4ecf195693b1e4f6a4ec7abd293b0d91724ec2be444e9a49db82c8ba63893b0871424ec5f15f13b1f2d5c4ec258db13b9cad4c4ec7c15d13b0885544ec5e9d913b1797444ec5dbde13b73ff584eeb2e5a13b6bff484ec34f5c13b0865504ec2e95813b1ed9404ecf6e5fe3b084f5f8ec306dbe3b0ac74f8ec798dde3b1663578ee90059e3b0ac3478ec2fe5ee3b3c055b8ecd66dae3b0b434b8ec22bdce3b0aed538ec21a58e3b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5038623a940e1966c5038ff5a140e176af903860aae40e2b96d90384fda640ecf1a0b94f481c31c552079cad6481e840d12070a097881c579d62071de76881c285d22071e177081c5c358cf1a103ce56b040f6c0681038f9ebf80e13cebe0384ebb780e3bde9e038bcfbb80e117eae03847fb380e15fe8e038b86bd80fb4061ededb01f880dac070b054b01c2e9dcc070b975301c35bd8c0716ef4301c2fbdf407161f5d01e47b5b40708d955f66680e3e5aea0393ccaa80e108eca038623a280e17d6f2038ff5ac80e1a0ed2038feda480fe52a0aecf101e72b54407ac036101c2d4504070a277e01c575d78070a376e01c78dd38070b3d7601c5c35f0c1ac038400b300e10e28c038b96bd00f395ab403dffeb500e2e0294038ba8b900e3ea2a4038668b100e3dae84038febbe00e2c6eb8038b86b600e3cae980385daba00e182aa80384d8b200e1ae688038fb9bc00e1266b0038659b400e125690038655b800e2b96a0038afab000ff9928003842abfff6113a1facdffec2005bffb08714ffec5cb5dffb9cad57fec23659ffb93fd47fec3405effb15e15bfec2f85affb1ee74bfec7f9dcffb161753fec5c358ffb1e6743fec2ed5f7fb0c155dfece3c5b7fb0a734dfec79cdd7fb452955fec24cd97fb1f3345fec5f2de7fb09cb59fec78d5a7fb1f1d042a64ff62f8ae3fdce56a8ff739fac3fdfb7ea0ff616befdfd848faf7f63f7eddfd8bafa77f63bfeedfd8affab7f63feecdfde0fea37f62e7af5fdfc90ad7f6cd46d5fd9f44a57f619f2e5fd8602a97f62c0ac5fdc100a17f6ebdef9fd8f96ae7f7395ad9fd8f67a67f6b1dee9fd85beaa7f64f32c9fd8423a27f6188ef1fd85f5ac7f63fd6d1fd8683a47f6150ee1fd84a3a87f786f20aece0fec5cb503fb9cad7f7ec2f7d7dfb9a796f7ec2ed53dfb269b777ecfead5dfb1e5d677ed71551dfb2b91062a7dbf62f8ab6fd8f96b5bf61ac696fd8482b9bf6167aa6fd8b86b1bf731fa86fde63cbebf61906bafd8541b6bf6143e9afd8f2fbabf61b7eaafd8eefb2bf618c68afd8563bcbf61836b2fd8523b4bf63c0692fd867eb8bf61002a2fdce64b0bf6176a82fd926bbf3f6182abcfdda64b73f63dca1f00ce7ec5cb5d9fb0963567ec2ffd99fb9cad467ec36b5e9fb0ae35a7ec5b8da9fb0cad4a7ec7ab5c9fb0cff527ec5c3589fb16df427ec2ed5f1fb269b5c7ec3055b1fb7617042a663f62f8ae8fd8f96aa3f61ac6c8fd8482a23f6167af0fdfc30ac3f61906d0fd8541a43f62d9ee0fd8631a83f67f6a2798e07ec7ffd01fb9cad7fbefbeb57efbbd7d6fbec7d653efb0ad977bec34955efb1f1767bec2a3d1efb0b8f7bbec263d6efb168f6bbec223d2efb089773bec363d4efb170f63bec34dd0efb17277dbec343d76fb1e0f6dbec7c9d36fb090f75bec583d56fb0a7565beed25516fb0bf579bec5c3566fb0b0f69bef31e526fb1e5d71bec8d2d46fb0bb561bec305506fb1f737ebecf4c410a9bd7d8f96b75f61ac69d7d8fffbb5f7395aad7dca3eb35f62eda8d7d8fb6bd5f63e7ab57d8f5eb55f6137a957d8689b95f61626a57d84f3b15f63bce857d84ebbe5f63baeb97d8ef7b65f62f3e997d847fba5f618daa97d8f36b25f617c6897d8609bc5f6147eb17d857fb45f62d1e917d853ab85f7bcfaa17ddf3eb05f617ea817d8b86bf9f6c6ce1ededf3eef1f55cf9de7d8be2a79f610caee7dc63c9c0735cfb17c5673ec2fe51cfbfc7d7b3ec7b7d6cfb0d3d6b3ec8c652cfbe995733ec211d4cfb0c47633ec291d0cfb0beb7d3ec7fad74fb0c1b6d3ec7fed34fb0b47753ec251d54fb0ac7653ec7f3514fb1789793ec203564fb234b693ec5dcd24fb1f33713ef09f544fb0a0576ae709f74e2a827d9a428233bf8fb0bb52a086f1f62f8adc7dc9caa71f64632ec7dee02ab1f63cbacc7d869ea31f63db2f47d8f6fad1f6119ed47d85fcacef328fb0c01723ec5f1548fb1f2d623ec7ffd08fb08517c3ee72b570fbc3bd6c3ec790530fb0927743ec2c9d50fb0d17643ec5c5d10fb09b7783ec36dd60fb17b7683ec29dd20fb0d77703ec33dd40fb1df7603ec2fdd00fb16817fdec2e057f7b0b6d6fdec7fdd3f7b0d3777dec29d55f7b0bf967dee4ef51f7bacb97bdee2ef56f7b27996bdedf21d2f7b173773dec21954f7b3db963dec306d0f7b0b1b7ddec25ed777b177b6ddec2385377b083575deda5d5577b087765dec2a5416a98bbd869ebcef779920876d9dec2435a77b7d67521e64ef617eae3bd8b86a8ef686ce0876e1dec7cb5077b0d637edec7ffd7b7b9cad6edef06f53b7b0d0376dec320d5b7b0a8366dec205d1b7b08377adec287d6b7b1e5f6adec7dfd2b7b093f72dec77fd4b7b0d8f62dec29d50b7b0bf97cdefa6f5737b0bf56cdec5c35337b43670eef7a6f7137aa9bd869eb26f779921ddec4deed905e37b086358dec2b1da37b0c1b48dec291dc37b279950deda5d42d9dc1bd8fffa06f7cd7afebd8fefafaf6187edebd8f1fa7af61aceeebd85b3abaf61aaecebd85aba3af611def6bd8677adaf63e3ed6bd844fa5af65b36170ef35ec20054d7b0871635ec7cb50d7b9cad7d5ec29d5757bfa1d6d5efdcf5357b1701755ec2d45557b1f51655ec2345157b1627795ec2e5d657b0c57695ec7d5d257b1ed7715ec7f5d457b1637615ec7c5d057b73ff7e5eeb2e5797b25b36e5ec9e65397b0c97765ee02f5597b3db9665ec306d197b0d477a5ec2b1d697bff3d6a5ec598d297b1e63725ec2b0d497ba401625ecf015097b0b437c5ecd66d717b0aed6c5ec7a5d317b171d745ec2315517b0af9645ec21a5117b0879785ec792d617b094b685ec24cd217b0b33705ec782d417bc589605ec2aad126180bdc90085f13fe7b17c55f9ec7cb5be7b0ba54f9ec7815de7b5f95579ed9d459e7b3897479ec21b4b7b5f73d8be2adcf63e5ad73d86b1a5cf7395ae73de49ea9cf63ccac73d8433a1cf614cefb3d852baecf63cdedb3d86b7a6cf6153eeb3d85cfaacf62cbecb3d85afa2cf6121ef33db9ffaccf75972d33d92d9a4cf6f90e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1238b16a048e2bcaa422ff11c30057c471f2d6f11c2ffd3c471fff7711c21455c473db96711c306d1c47081b7b11c2c6d6c47177b6b11fc3152c470bf97311c20354c47234b6311c35cd0c470b737d11c5dcd74471f736d11c24cd34470b337511c7ccd54470cb36511c78cd14470cf37911c32ad64471eb36911c2b2d2447162b7111c22ad44471f4b6111c2c2d0447c4237e11c2bb5784716ed6e11c2d0d38471e1d7611c3075584785496611c34bd184708e17a11c20c568470d416a11c5b05284715e57211c7f554847084d047a7108e2e5a842385ffbe08e2e3ab8238b11b608e3f5a9823a8df821bbd047090d7d8a6a08e17fec823f3e1a208f4faaf02384efac08e176aa022e811c231d204748a305637808e1b6aa023860ab008e141a8023efe1bff0e4696bfc38692a2fb3bf870d734fe1c7dcddf87093357e1c32cd9f871e3347e1c2f2def8717cb5be1c32adaf8715cb4be1d718df785e7c385ffa9f0e17eac7c38b86a1f0fb40609defde1c20057787172d6de1c2ed537870c1575e1c2e555787085565e1ff32517871ee579e1efc0c3f59b3c38400b4f0e2f8a93c38b96b8f0e17fea3c38fffb0f0f395a83c3e07ebf70e13d2bdc384ecb770fd6869dc386dabb70f700aadc3853ab370e3f6a8dc38befbd70e3fbeb5c3861fb570e147e95c38f1fb970e127ea5c386b3b170e16ce85c386abbe70e16aeb9c3853bb670e11de99c38677ba70e3e3ea9c3844fb270e1a7e89c38fafbc70e120ab1c3859eb470f5d8691c385fab870e182aa1c3f761b070e1a4a81c391a5bfb0e1ae6bec38fb9b7b0e12669ec38659b220bdd87c8a932426bb0e2e5acec3d361a3b0e2e3af6c3846cadb0e4d36d6c39fd5a5b0e3f5ae6c3848693b234d8717c56361c7cb50d870d637d61f330d758708476d61c291d358716477561c2fad55870c1b6561c286d1587179b7961c341d65871ec76961c2b1d258717bb7161dc07545870aed6161c798d058716637e61c250d798717136e61c7d4d3987f9017661c599559871e2528067330e3e5a8cc386b1bd30e11b2b4c39fd5b530fd18694c3ec54b930e15daa4c3f861b130e1a0e84c38601be30e17d6b8c38463b630e794e98c386c98798bd187172d5461e7d0d91870c034461e62a5e1871f2d5861c358da1870aed4861c9565c1870d075061c306d81870beb4061c7e1dfe8708c75fa1c598dbe870b530bfe67d0e3e5aef4386b1abd0e1afacf438f3ea3d0e15daf7438683add0e2e0ed74385f5a5d0e1836e74386dda9d0e118ec7438fcda1d0e2b8efb438b31aed0ee03adb438b89a6d0e3ea6f900f5a1c31c556871fff65a1e72b51687ea8379a1e750d6687854369a1c7b8526870a0971a1c58254687162761a1c2d9d068715e77ea1c779d7a870a176ea1ea60c3c2d9d438638bb50e3ffead43ce56b350e16a28d438404bd50e1812b5438513b550e16ae95438aebb950e3baea543851bb150f53061e36c2a1c7ffdf2879cad5ca1e450db287ba434ca1c319dd2870c5754a1c2dbd9287089f44a1c7a7de2871f9f58a1c357da287a9830baf6450e2f8ae1438f96a850e1ac6c1438fffa050f395afe438fb6af90e3e7ade438f5ea790e137aee438689ab90e1626ce4384f3a390e13aef6438bcfad90e3cdad643851fa590e15fee643ee02a990fbcfac6438482a190e167afa43846cb340374870c716d21c5f1534870d637521e72b55487f6836521ebe0d14871e097921c2c1564870a856921c5a1524871e857121c261544870ba76121c2e5d04870db77e21c35bd788716ef6e21c2fbd3887161f7621c787d58871ef16621c2fc518871fe37a21c347d688709056a21c2cf5288708d97221e110d48871f6f6221c2435208584438f96be10fde42b843d690b610e120698438f01ba10e4f32a8438bdeb210e2cfa88438627bc10e15dab0438b8eb410e3f3a9c30c821c5cb5c087269b5021c2ed580870c154021d36e5ff0708555fc1c5c75bf071f1d4fc1e680ddf07e2fd06276be0e2f8acf838f96a3e0e1ac6f783ce56ade0f3b06d7838676a5e0e1a06e7838f09a9e0e102ec783841ba1e0e143efb838f2faee0e1b7edb838fbfa6e0e3bfeeb838482aae0e167acb83938ca2e0e118ef3838b63ace0e17d6d383850da4e0e3bd6e3838f6da8e0e3ef6c383bf10a0e0f31fafd838eefaf60e19b2dd838486a4c0b3b0717c576c1e72b55b07d58366c1fe60d1b070d177ac1c7d5d6b0785830b1b7560e2f8a9583ce56b960e124ea5838fb3b160e2c2e85838482b56d3f3079cad5cc1f260db3070d774cc1c33ddd3071ff754c1c2cf498d5c983ce56a260f2306f183859eac60e5102d183843f9cffb230717c570c1e72b543079e8360c1c21fd0307c9b57f41c24157d0716076f41c91e43c0d9e838be2bba0f395aae83b145b3a0fab6a8e838482833fbed071fff5b41c5f7dad071fdf4b41c30fdcd071e3f5341c24fd8d070d674341c355df5070a775d41c23bdb5070cef4d41c7c7c4d15ea838400aaa0e2e5aca8385ffa2a0e3ffef283ce56aca0e17ead283c781a4a0e2fbee2838fefa8a0e187ec283851fa0a0e3c7efc83849faf20e1acedc8385b3a720e1aaeec8385abab20e14eecc838477a320e19def4838f8fad20e113ed483869fa520e167ae4839595a920fde06c4838692a120e4696f88386b9ae20e3ee6d8838499a620e1966e88385daaa20e182ac8838f19a220e1796f0838be5ac20e2b96d0838435a420e10aae083fe64a820e172ac083ae31a020e2dbaff038f72afc0e3e3adf038f80a7c0e2d221e34f781d92155e070bb56781c305591518f038638bdc0e1ac6b703ce56b5c0fd20697038546b9c0e171aa7038fc6b1c0e3ece87038fabbec0e15debb03854fb6c0e197e9b0385dfbac0e10feab03859eb2c0e2e1a8b03866fbcc0f5a06b303c181b4c0e169e93038b96b8c0e9b72a303ae2ab0c0e3e3ae2fcc181c2df5fa0727995e81c311dba071feb4e81c935dda0709fb33c66b40e19b2cd038692a340e169ef50391a5ad40e16fad50393cca540e3ee6) (ReplayFast.packedGroup 6 0x9a13ce56ba84e2c6eaa138b86b284e1ac21e56c509f004de4279cad5909ef04da427cb154909c2c15c4270da75109c57bd8427091f4109d3af5f8270b3d49466f04e2f8adc13ce56a704e10ceec1386b7ab04e173ecc1385afa304eaff2f4138b86ad04e167ad41384ecb31e328271fff7209c30fd48270d576209c31dd082708ef7c09c7c7d1229b81385ffb604e106e98138afbba04e143ea8138f2fb204e3dfe8813e58aacf0be027afe35809c5e85a027ffe34809e758dc0271f575009c79dd80270aef4009c2a7d9629ffe38f9eaff8e13aedfe3847ba7f8e3bdeefe38bcfa24535fc70bff67f1edf8d1fc708f77bf1ecf0c2efdb7e38400b5f8e2f8a97e38b96b9f8e17fea7e3ce56b1f8fbbc687e38ba4bef8e1192bbe38664b6f8e1a4e9be3858bbaf8e3d6eabe385dbb2f8e3cee8be38b7bbcf8e2feeb3e3eeb1b4f8e14ea93e3b9ffb8f8f5972a3e3e811b0f8e4b6683e38f31bf78e174abde3846caf0b3bbc70bff4ef1ecf0ddbc7bda356f1c5bfd9bc70be746f1c5f9debc70bd75af1c5f5dabc71ef74af1c7fbdcbc7081f52f1c317d8bc70a5f42f1c5afdf3c71ebf5cf1c2dfdb3c7dd634cf1f278dd3c7b80554f1f808c13bdc9e385ffa278ee7fef1e3e811ac78f41c6d1e3f0f1a478e15b2bea2f0f1c5f1543c70bff60f1e538d03c709df7f71e9f557dc7aaa36f71c7a3d3dc79ea37771c218d5dc71e636771cf6e51dc70cf97b71c78156dc70a056b71c306d2dc70d2f7371c21bd4dc7097b6371c5ded0dc7172d7d71c7cc575c708316d71c203535c709b17571eef5555c70d736571c2dcd15c717737971c7dcd65c709336971c2ccd25c71f337171c32cd45c71e336171c33cd05c71eb37e71c58ad79c708ab6e71c7d2d39c70b0b7671e338d59c7171d6671e8a5588458ce38f96bd38e15dab4e3addab538e3bca90a2ca71c7cb5c9c716955271e238d89c71e634271c298df1c70d9d5c71c2bb5b1c71e3d4c71f438dd1c7701d5471e9a3591c7e5510bcd6238e2f8af0e38bd2ac38e120ad0e39edca438f4d1ae0e3860d82c6b41c717c56071c2ffd01c7cb637fb1c33e57ec717a56fb1c24153ec71e0577b1c28155ec73db967b1c7a3d1ec70d2f7bb1c21bd6ec70c1b6bb1c2b652ec7081b73b1c5ded4ec70bff63b1f6d8d0ec708637db1eaa8d76c78ac904ef76d8e17fe9b6385d1bad8fe18aab63f33c8277b96c71f2d45b1c2ffde6c71e6359b1c298da6c71e5d49b1eaa8dc6c70d9d51b1c277d86c70aed41b1c78f5fac71e8f5eb1c2b65d045dd638f41ab18b3ac70bff76b1ed58d5ac70bd766b1c5bdd1ac71fef7ab1c317d9629b563853ab558f34c69563f731b958f7cc6a563d8b1b158f32c68563e4b1be58e160ab96385cbb658e1adecb14ccb1c2d45d2c7179754b1c295d9629c963b9ffa258f5972f163e811b858b62c71e6568b1c315d22c7096f658a7858f395aa163ccbab058f1cc681638b1bbf98e123ecb14df31c589dbcc717a74f31c299d9629ee63868bab98e136ece638bdbb2c531cc717c57b31c96cd6cc780bd6b31cf6e52cc70c1b7331c206d4cc7177b6331c351d0cc79a857d31ffcf574c730796d31c276531f19a63ce56ba98e2e92aa638693b298e162e8a638f5bbc98e176eb2638bfbb498ee7fe9263e811b898e4b66a263f316b098f017a82639c4bbf18ebf2abc6396acb718ef3969c63860dbb18e1a8eff3cd631c200598c717c54631c5cb5e8c70bff5a31c5ffda8c79cad4a31e1e8dc8c717495231c7d2588c708c94231c3325f0c70ac95c31c349db0c70b174c31c7addd0c70bb75431c2ddd90c716f74431c5fdde0c70a755831f408da0c773ff4831eb2e5c0c725b35031e02f580c708d94031cf6e5ff47bc2d5fd1c306dbf470ba54fd1c2765df47166357d1e90059f47093747d1c2b0def473c055bd1cd66daf470cb74bd1c2be5cf4708c553d1c57a58f472a910fdc61e8e2ffefba3ded1aee8f4746dba3d9e1a6e8e18feeba38f3faae8e15cecba38b73a2e8e15aef3a38b6bace8e2eeed3a38f77a4e8e13dee3a384cfae68b47470bff61d1c5bfd07470c5f7ed1c2dfd9b45bda385ffb768e2ffe9da3ce56bb68e13feada3d9e1835fb9b470bff46d1c5ffdeb4799a35ad1c59fdab470ae74ad1c5b9dcb470ad752d1c5b5d8b47177742d1c7bbdf34709ef5cd1c367db3470b3f74746668e17fee9a3d9e1aa68e17cec9a38bf3a268e17aef1a38bebac68e3deed1a38ff7a468e103ee1a3852fa868e2d7ec1a3f751a068e17fefea3ef51afa8f50461e8eef51c2b65de299ea3fd5185f13dd4717c55751c2ffd9d4709df4751ee015ed47a7d55b51f408dad4773ff4b51eca55cd471e8f5351c2b658d47aaa34351eea8df54717a570516ea8e7b72daa3860da6a8e12f6eaa38bbdb2a8b5547a4050f9672a8e17f28aa3d951bca8ffc461662d951c5f15a5470bff4951c7815c5470a055151c34bd8547086f4151c20c5f947172d5e51c7cb5b9471f314e51c2035d9471eb15651eef5599470d734651c2dcde94717735a51c7dcda94709334a51c2ccdc9471f335251c32cd89471e334251c33cdf1471eb35c51c58adb14708ab4c51c7d2dd1470b0b5451d46fd91471fad4451c5c75e1470aed5851d6ed5a1471e1d4851e1524f355e0a385ffa828f5046c0a38f47a028e15b2ff23f78aafc8e13bedf23dc02a7c8e2e1aef23e811abc8ee7fecf23d94aa3c8e3cc6f7238b31adc8e3d06d723ff11a5c8ee03ae7238bcda9c8e3f36c723842da1c8e17f2fb2385f5aec8e1836db238f0da6c8e1a36eb2386bdaac8e180ecb23840da2c8e178ef323f862acc8e3e5ad32386b1a4c8e17fee3238fffa8c8e10a2c3238406a0c8e4696fd2386b9af48e16e6dd238bb9a748e3ee6ed238499ab48e1666cd238f99a348e1966f5238f19ad48e19e6d5238655a548e3d66e5238565a948e2c56c5238455a148e3e96f9238585ae48f8846d9238576a648e2ddae92385a1aa48e1286c9238f0ea248f0a92f1238697ac48e2e26d1238470a448e1062e1238ba9a848e1a82))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf29384efaca4e11b2d293c7b6a4a4e3d1ee2938482a8a4fc146c2938f2ea0a4e176afc93fc49af24fe926dc938b65a724e1396ec938499ab24e3e66cc938f19a324e3ce6e854fa49c20056927172d6a49c215529270c557249c7855492709156249c5b9509271ee51e247e24e19e6b8938b79b624e126698938f99ba24e14e6a8938b65b224e2e669c94c449c2005e12717c55849c5cb5a1270bff4849c7ffdc1279cad5049c5d2581271f494049c2325fe270cc95f89c789dbe270d274f89c245dde270b175789c5add9e271eb74789c2eddee270c775b89c59ddae271e774b89c23ddce2716f75389c28058e2717f74389c29d5f627170d5d89c20d5b6271fb74d89c2ed5d62785135589f144d962709374589c2415e6270b3d5989c2765a627e3134989c23652f99e3138be2a8c4e3e5ac3138423a0c4e188efd1385f5af44e3fd6dd13867da744e1a0eed13863dab44e13f6cd138fe3a344e11aaf513d3e6ad44e90bad51386c2a544e3e4ae513a4caa944e4a424616e289c2b65522585138be2be44e10cab91386a4b644ecd4699138616ba44e6cc225b2d489c7ffd92270bf94489c57a5e22760795889c242da2270d0b4889c2c2dc2270b195089c2ccd82271f334089c32cdfc2708735f09c79cdbc271f734f09c3545dc271fb15709c2f441a21ce13ce56a384e2f42f613fff1ad84f2826d613f809a584e17eae613cd09a984ff426c6138bfba184e2e1ac8f8fd09c2ffd74278d636d09c29d51425) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9ef49c9e204c103de39385ffa8e4e2ffec3938faba0e4e3ceefd938577af64e153edd938b9fa764f10261ebef6c9c2ffd5b2717ff66c9c7ffd1b279cad7ac9f464d6b270c7f6ac9c29fd2b27167f72c9c79fd4b27097f62c9c2b9d0b2716e77cc9c2b5d732716d76cc9c2ddd3327177774c9c7bbd5327099f64c9c367d13270b3f78c9c20fd6327e8e906bf7464e17fe9193dc09b864f9c26a193f749b064f6786819385f3bfa4e2fcebe9385ebb7a4e2fae9e938bbfbda4bdd271fff5749c31dd9d27afe34749c2fd51125f6938be2ada4e17fed6938fffa5a4f6786e693ded1a9a4e2dfec6938f7ba1a4e3fdefa93862faea4e14beda938b5fa6a4e16feea938b1faaa4f5fc6ca9385faa2a4e2e1a) (ReplayFast.packedGroup 2 0x905385ffb814e2ffea0538fffb014f395a8053edc9bfe4f180abf93863fb7e4e14fe9f938b3fbbe4e3cfeaf9384bfb3e4e15ce8f938b73bde4e15aeb7938b6bb5e4e16ee97938bbbb9e4e3ddea79384f7b1e4e133e879386cfbee4e167ebb938b9fbc64bb7270bff4dc9c5ffdd727e39355c9fb64d97270b0545c9c2e5de7271eb759c9c35bda727)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 65, 79, 85, 87, 152, 174, 212, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 212 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h47, h65, h79, h85, h87, h152, h174, h212, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b32 b39 b42 b43 b76 b87 b106 b107
