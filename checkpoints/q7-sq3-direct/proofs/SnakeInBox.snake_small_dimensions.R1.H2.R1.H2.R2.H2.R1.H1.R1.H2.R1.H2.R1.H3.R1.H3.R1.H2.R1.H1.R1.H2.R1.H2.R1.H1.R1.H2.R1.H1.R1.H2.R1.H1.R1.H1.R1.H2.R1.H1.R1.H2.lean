import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122109330011296305306026116))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (.fork (leaf 31337759285257) (leaf 48930482233353))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))))) (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910169)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 64325524299827)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 1499191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 40136939708425) (.fork (leaf 48933166964745) (leaf 57729259986953)))) (.fork (.fork (leaf 57729259970569) (leaf 57730333810761)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 43435743043599) (.fork (leaf 52232104534031) (leaf 61028197523471))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 46734814781461) (leaf 64327672078421)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653068499))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 103972048137830297584074776))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699579551) (.fork (leaf 144474900589715786290544798) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 62129454243913))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 62129856946225) (.fork (leaf 70926084202601) (leaf 62129856913489)))) (.fork (.fork (leaf 62129856716849) (leaf 70926084186217)) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4227341)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4342047) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4596271)) (.fork (leaf 4440453) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4571543) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4506065) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4587991) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff2f33225b80f1a0790079701e611e6d6052080084864294a3ff91ffe5e484205022b8122e073c075d01d980ed20edf03b8a3b9c1ddc583e44f30279c09e80760475f37148096c0ed767ff216280b5805a8b80d04864294a19251ffc8fff2f0321448144e051503a303a3c1d9c0f1e03e481f280fa007d147d303e9c0fac0fae2f0481f310ce25e2b44f30279c1eb4bfd10f450ffe6f0522ffc180c134542880359d0d688d6e4673019d00cf0067e068b81a4419de04b625eb213e0168e05a902d803e791df691ce07b7a11883ca088db1c5d8487c1eb4b6dd0f453f5997ad056105af01441e8f56e91168e5e02473f5b358200a24390a528ffe47ff97751104e0439024b03a581d4e8756075701d64a3f28b5e03a6b6be80c020bff09a2a359d0d6886b546b7216c00b520ce6033a019d80cf00e7b43a8219e40cfc0689069f035580cf40d0f068b81ab81a0c0cef21362474edd4c1005121c8fff2edda20b8124e0494073b81da80ee4877403ba83bbc0ef00b5e03b6216c00b520eb7476f2d26d0a52d87f49a2a297e136414a51ffe5dab43a883eec1fdc8fef03fc01fe4b10a8532052f83de9bb580b5e0fd14280a44f052947ff9765d0a80074a07dfa1f881f8c07e503f3160f914be0b5e03ed2db6d268a85b002d483bfd84d83eea0a5285ce47ff23ffcb7c45d8642eb018b01f5e07fc6c1f2279813ce04f403dab714816bc3f5e1ffe5c6707fb03fe81d4c07d207df03ffc09ac5cd803f4a144058940fff05ab018240b5c05b107f323c1d0a528ffe47ff97378b9d889cf04f3955a9bac2866c298c81f1584f00f7b451f0236c99f949ee0a528fff2e840d3e40a528fff2e97214b00a5c11d344af0899c0d028682468321a1119cc0674033b019e00d2a0d76036281a641b1e069403620fa311b3606d90372974bcba7c15112aec8f7b8487217390c928fff046d933cc990a5d281e30a19390bca065814d506cb07a981fba0a6afad2a4e25d2a428c0f9d2947c3ffca6bd746e090c8ffe430e018f0199c85c10246a1a091a0c8674033b01a640d287baa121c8fff03e2ad1557ec00d9b053fa1b641b9e06f2037a01ca00a483d4f0270024b90f50d58742229be18200214a51ffc8fff052d029780a620a6723b624bed188c06c1436123619a5b00ce6033a019d80d2a0691033a81a50ac801511040bae0e4106c09fa1ef70fff07b32e6691b3606d9037281c080e682c2e03d42e830696c8a4e1ee68a7f8294a3ff91ffe095b29b9b09e8ea2414a51ffc8fff02b08144009f0467307b32279caad4860105ff84d151ace86b4435aa35b919cc0674033b019e00cf2067e0344834f81aac067a06878345c0d2206ae06830347819de0fff2e5903f9916af72920a528ffe44df1729923a64c5908e7133656d0ec24d052b0311eb5843ffcb9423c1e1e0e91d308e7424e8294a3ff91ffe467307b32279caad4860105ff8b1411ace86b4435aa12d019cc0674033b034f81aee06c5068b81a441a9c0d8f068f035181b0c12fb07ff81ea1354409be07ff971b50b085c7347bda14a50c92b8500327248740a44146d494713a5826743ffc732807ee44470114908935f2a1ffe22e403f7251600a9045cb731d052947ff371751f2c07e42c1f2279813ce07ae6df18f478294a3ff9b8a28e8e03ac160f913cc09e7027a03a1945de8561857b05296e22a1f500fb0583e42990297c0b60077e6e2302d787cd50a003dc414a51ffc85b02e07215840ce205a92e1b03c380f08583e6d7d0279813ce05109751052942e7219251ffc84d602881709d182c0c17030683fec0ba005d22bbea279ebda414a51ffcdc1a2e0e15b8da48089e604f384d158ce6426c0f6307f661364c5a8294a2e790c948a5f0298160f9aad48c5f0318018c40fec9368747f5c0b2c1f22d783f6414a51ffc89e604f382d7adf34522c74c438300200a2e79b7e8b4a004c30261ca00eae22020c22f1d1b36055e038281c280aac2b6a08028b9e5a501401d1b3606ee070781c2809b884d1026802f1d08308aa62add07ec07afa1e95096cdb7e173c864a47ff818280c1c0c1e0308032b80eaa07e103ff03fdd0b60052947ff21e15b79089e604f381ed10f54d3f942b08d26d17fc0510b69f052947ff355a9b74adafa030082ffc268ad92506b3a1ad10d6a8d6e42d4833980ce80676033c01fd10cf2067e0344834f81aac067a06878345c0d5c0d060677909b198b211ce052b0143ab5dc2d787eb42e790c948fff2d6396d09177e05e0030501838183c0610032b032b81d5c077503f081ff81feeda9e03c2a12d4b71a53401fad04004243214a50c928ffe6d7d014400ce204f80be2a16100b120fdf6da6955a998a2428b05ff02ffc268a8d67435a21ad50d6c8d6e4673019d00cec0cee033c035581aee0d1703488363c1a0c0d1e0355033bcb6a28c3a0315226f8184e064e4291051b513ac928e02260205d099c848d420c823189d2c0b1703fa32b913a6284720f6887aa530da366dd06c14a51ffc89e703da21ea94c368d9b06cd01bb8741ada50b4830fff2d9b23cbc1f760fee43fc96215b53c09e60783212d8143f40eeb666879103cf59808200a24391ffe5b20441702498124e076a03b923bbc0ef05a9e075ba12d4b1a6851003389610513cd2e921ffe5af803fe03fe81d4e07d207df03efcb53c0f07425a0144409f04b0b2d84a14e014ec4b111ed82121509088d9b0d66ce8a8200a243939569cf50dfa0366c090a8484436c8ffd0b5f684a8046f907ad2ee539d4487414a5b53a3ffa0802890e425b16bbd082a087a043d81d6809f1478a09ac04f82d7523e5c0fcb47120a528ffe6c7896b751f2c0fc703f2160f913ce07ae47a3a14407efb2f5a121c864a681281440173c864a6d68a18b018be06301d1716acc787414a51ffcd83e44f3814c814be5ac843dab09ec7ebc19c6531410010a528ffe47ff8102008720e77073f03a380e940751075321d540eb0583e44f30279c1d0cd8f122e7074c8294a3ff91ffe5a9e42a003a580ed4079107cb03eec1f7c87e103f215f1d13cc09e703d723d1d096c05101fbecbda82885a9b827a0301aab5414a51ffc8fff2ce22279813ce04f42d4621d000ebc0f1f079781e650f380f3eb3dd0b9e432523ffcb4488bbf030501838183c0610032b032b81d5c077507fba1ed10f54a61b425b0366c1b3406ee1d06a2ff8b4be0fd642c505734298e8daf436c236580d980dc7037b0379cb4c88538053b0277909b41392b4a016024278228dc2042460e121c85611b3ea16980ce207f46d28168d9b4820d960ae682e692c048dc702e22ac38487214d40a4c34d32d15a36581b5e0de6275b01391125c84da0372261390d9837ba121cda3646cb0371c0dec04f044ef21144113e04da1561c3ae8200a36bc1bcc0700053fb68b809cacebe136d040144c30271930e424391b8e06f6049726139088a04da875d0fff2d1023fb9096d40ee1ffe59ce2d0a83fe81d4e077203e903efc1eccd01642b0c27b8200a2439b3f4882e045b81170124e077803b0b634d0ac206712d0382d39b3ec2ff8268ad25e06b3a1ad51adc87644673019d80cf0067e0683033bec54c1005121cd9f1420a821e810f6075a025b019c52ee567b51f2e07e60338cbb38487219290ce259e6428b028b80fb13432173c864a425b12f69176c065103db23d5d3036b979072f2397d0e60d00546cb01b301b3606ca03948379c1c9e06d91cab93af5b98c3ffc0eac077403ea01f881ff60ff647b3ae96484f61faa0b9c864947ff96600b36c59b8430503058182e060d03ab01dd2cb3d55a917fd66d60ff162160802890e47ff966ad105c0926049381dc90eea0778b1a90fff2cd3a3fdd0ce365fe0c948ffe47ff965fd0cd8053e03388337c0cdc0ffa075381f481f7e0caf473321cd11b2c0d9b06ed036680e48501642b084d150c020c0606b3a1ad10d6a8ce6033a019d88ce60d360348834181a3c0f6648e9b9f8879bcbd58200a24391ffe593342c2165c5105c09260493812500ee4877403ba81de2c6ac17390c928fff2c9d16214b2c28c16060b818340eac07d403f103fec0ba005d22bda0ff6848723ff91ffe556a45ff03138b2ae84950753a1d6a7f743ff91ffe593c07fd01f481f7e58a142b084d150c020c0602b30359d0d6886b546b7233980ce80676033c019f81a6c069106830347819de11d3b165583e4a2c588085cf219291ffc8bbf032b03ab80b0d4fe6173c864a47ff96411177e060a032b032b81d5c077507fbb55a917fc592048e9a34190cec06b509a2d3f9a93403f59268a8d67435aa35b919cc0676033c019f81a7c0d06067784738b21a852942c483f7d6825288e096c04f813418323da0364a3903fa2321cb1523e3a173c864a47ff96214b1bc85e1032a81d680ef00ffb07fd2606daad48e5e46cb0371c20e258e32c78215867ff41fb1268a8d6746b7233980cf0067e069f033bc72f211ce03f8b40b6511c474d1a0c8676035a84d16c4041005121c8fff2c69220b8124c092703b921dd0aad4d87f27ff076c87ff23ffcb13e0ff6075381f481f7e556a45ff162850ac213454300830181ace86b4435aa35b919cc0674033b019e00cfc0d360348834181a3c0d8606778474c25f611ce07ff813e08ce60f665a7d928e41fccd8a803e2a2d3a62ccdd6c190e0c8f472f21cc51b2c0d9e73f50fff27ff07e98200a2439b07c8415024a81d58a3f2d1d94294a4d151ace86b546b733fb919cc0676033c016240cfc0d3e0683033bc1d3c91d308e712e7e511c3ffc0ea4077007f721feac1f54c543f6414a51ffc8561030082ffc180c134546b3a1ad10d6a86b646b7219c40a200ce6033a019d819dc0678033c819f80d120d3e06ab019e81a1e0d170357034180d540cef2c20a473823a6585745a3816a498b2424d2b5e8edeac2a21610096d613a096c584e5e89816241dbcc6101db705295a1c01001090cca39058b83b7979de0b9b42da02d38614c3d295bcd0eb7425a816c25c6c24390c94d81642d902d980ea20edf079703eec0fbc0fef03fc955a9a8ac934546b3a1ad51adc86710288033980cec0678033f0341819de581a0783212d40b600b97471f21c811b2c0d9b07234acb88e70474c169c424d1ef5581343c814c5aa65417390c92d7ef42eb0316818b6062e064b83abc0eec0faf03f282e98afe00fd7433895ff80f0c84b502d8014465c7414400a5284b6027c12b4d168e05a91bbca1fd5afe6375c61b111ce456381592554c2d7a670c1001090cd7c74204021d810ee043c074701d280ea804042ab535f84a9421d320a528ffe42b082ffc268a8c06035a219c40ce80510068b81a441a9c04b625d9a13e00b524a3e474fb5f29188e155648f884ea87ff230e8155e160a0b9c86496bbe21750182c0c17030683b980fa807e202e801748af680784425a819c40b6005111c73ca1aabd881fa916bd33c21ffc85610338816181ffc84d625eb35df5168e05a907f3b5e4c239c579d0315235dd5d308ce6068b01a41b43c14a514b4053105338bce43c28867e467304e65152ee63a0a5286724673a19d519cc0674033b019f81aee0d1703488341826cab68708e982968593e84e969bda236c11fe84620f7d4cd79475090e432535d5d0a2c0a2e03b303e581f2e556a45ff15d69aeb6934546b3a1ad51adc85100338833980cec0678033f0341819de11d308e7012d8997284f805a3829fd98ae3f600f8551a31f35077e425a819c58edc3ff9acb485612b4115c50ae2e556a49a2a301817fe0d67435a21ad51adc85100673019d00cec0678069f035dc1a2e069106a70363c1a3c0d4606c3033bc25f657376b8b0eff833885160a784572225eb213e00b5205b0233981e091dee8aaf020023ff9159e8548054b8e650102e8c3a044b8582825b12f5909f005a902d8119cc0f048ef74beea16248b961e061dfc867102d84bd68200214a50b9cd6e342a0015040a840a860543955f517fc0671028815be4ade68566025b013e0adf40fb66ab6a299c23a6ab994340a407156441625842c2d1c0aca05a627f121f7195e2f44e97ac85a903ee212191ffc85860567a34f91a7e8ce6033a01a041ab62b1c46ab8c1fd58fc14a51ffcd56a49a2a30180c020bff06b3a1ad10d6a8d6e4673019d00cec0678033c819f80d120d3e06ab019e81a1e0d17034881ab81a0c0d1e06778474c239c56ba433892f59168e05a9262b909341f74c612452b0161ab58419c4ad6a0b4e02002478c243414a5142e0a56028701436b4c41001090cd6a20f2835a5c08c208bf04cd0205d091a8ab60567a216d163c4d520800847c046d04d05102e84c1054b81085159e859a582b0b4ead1f040042432794108c208bf040ba123508944bda97ac84f802d4919cc0f78d6875c5d8619c3d641001090c9e504230822fdfab41001090c840a04578116008b407692ab524d150ce20d67435a21ad519cc0674033b014400cfc0d56035703618acbccbd64324a2d1c0b521e5043b722b1c0ac8059142ce22cdd164c8664032d1060875b2c670096a1e6e95e1565843b4d1b9ab2b34c443ed5560117fc531503ec93439168e130c423d0144009ac04b60294b58f90a620a67097da16a41f9ec76c5c1503dd908c531b6080084295213067102d482d681f9ed1082b1283e1d11b605296b14214b00a5c11d34340a1a0919cc0674034a81a64990a3c6166430f768294a3dd9a6ad3a8a13fe559c2af603dd908c4560a427c0d1551b3606d9037281ba80de40def06fd81c081cac0734053fa1460abf0852947ff3059c1ebe8c3a02915608a66c8b4caaec424390c92cc6d263d819390cb055fd022b224f81476d34aa0170ffe42c2016240c548c271f9d0529429a234d91a6eb65c4673019d098da0d2606b3836380d2d56260a52852c02970474d0d028682468321a1119cc0674033b019e00d2a0d8f034a01ad40d88151107bb2118aac441001090c852942e72192508c455b24295014b03c28b87d033f233f919cc06740340834981ab60686034b0544473d63f9e427f2f1850c6805f102f901939148c06660246a2ce9166c88da02c70205d107612720a52d5ab1b2e04d4c0a6885181fb00a7f8294a14b823a686814341234190d088ce6033a019d80cf0069506c781a500d895626121c864a429a829b8148e052402928d1551b3606e506e781bc80de80734049721380195e8b7a2ac387a58a888976027f41005a69445b9022281061287884d29d41556a43eca2d7a66e41f650ce24bd645a3816a40b6007dc477f23ff9096c557007db22c38bfb414a50b122ac462910ffe47db22c3960b555910802890e4413812581cff49260802890e4294a3ff91ffe54ae43360336819b60531053384bed0d8286c246c321b1119cc0674033b019e00cfc0d770687835380d5c06c0033a81ad40d0855334417022b809280e77075d81dc90eea0778025b154e5168e0b5e1bbcd255aa9b93fd43b64dde509f0051005a74ba4aa78a158481ba377945a395439096c5526432521958195c07550773cc51aa9234f61cbe41929aa3c551b432a019541ddd31460ed20f9703ef4c37aa8c21d981dbf2dda121c864a6a89130dd0b640b66a8bf090e432521458145d32e61ffe0ff707fd03a980ee207d207df83fb8a9ea8a6f029d014f014f634ec425a0d4301b8e86e54783a36581b3605a6072f01c9046f43f9a1ffe512c0783a144689143ff91ffe54cf07fb83fe81d4c077103cc01f481f7e0fee03f4b498908f44ffe45a382d5809ac0fe6428814b6009f0060903e2b4de8a296bf601a2aa366c0db206e52947829fd7a9eb29e096c54c943c803cb81e6c53250f2554c1474701d280ea2075503ac01d3116bce1ce173cd4bc45df83b9ca2dc3f5aa96e54b945af5255a8b4a1f9a92b41d980ed20edf077703b5d16bc51b529be13f8dc3b410011ffe549d4204822b80ecc0769076f81dc51dce0eee2a4f83b5d0b140b5e9fdd056129bf37798200a24391ffe548944170249c09280ebb03b921dd40ef004b628bf2158469368b47033882d381d6e8511971b0b9e432523ffca8de8bbf032b032b80eaa0f3607fba12d8a7f285611a4da2d1c0a200b4e2a3b013e0be2c16100b120fdf520390b90485004f8a209090e432523ffca8aa85b205b303cb80fbc0fee43fd012d8a8ac85611a4da2d1c0ce20b97471f21c811b2c0d9b072301bb80e60051074dd52640fd10fff2a1595029142e544a43c701e611e76531603c9212daa21d50d9096c5441474701d60676e074c433882d7a5d3550dca4aad30745a394720121c864a6812819c472e92dca0ac34c561ffe0ffa03e903efc95e685610294a3ffc9ffc85b11a7c8f0787ff8161072f853f8450b95038a83c0ffa03e903efc95e68588298f07ee825b016280b1254116983a2d1ca390541543ec51cb8338950480fe32ece09f140f21f9cc2e4121451c387ff81e61a62c058a0f25540743c703cda9f2550111f2e0fc6a7c9064a47ff94fe1a6208cae07fba12d8a7f284f8028802d38be2d49a07eb54f04a79653f344b7039fa990c24390c948fff29f221458145c078e07cb03e5c0fa487d82988212d80ce20b475c6d0fff29d4a12d8a7ba854003c801f9a9e254f5d1e7607e4298822d1dcba4c4347ff41739a79c8baf033892f59168e05b005af0c48c77f54c948b4e522699fb040047ff810240814076603b8a3bb8a620867105a3cbd6820023ffc0b08397c29dba10241d74076603b8a162a9c1d4ed512dd4c861ffe53ac43c703e581f2e07d243ec14c41168f472ea75484b6a7450fff07fd01e601f7c0fbf2579b4c410ac34c5e080085ce42c5016248b4e538b2988215000a820542054302a1c0fc807d94567219c41a7c84f802880d9fc19cc2c16490a8efe85a394e210fc933f6a3904cfd43f8a13e00a2140ea0800840a03b483bb8a432867105a3cb7682d44ffe9e8f840087ff8256ca6ec84b61ff50fff29b9a12d87f743ffc9ffc8b4729b7212d83e943ffca6d684b60ee30fff29b4212d83e8c14a51ffe04b6075303ef81e0ed35429a601f150a1a0f7b4294a3ffc16ac532447f333a8911b60a3e296c52d68294a3ffc0a6212fb45ab03f99a5b007c55a7625279d2742e790d948d9f46cb01b401bb40726026f226ed130e605a0c948fff299c94cd50cac0ff745afd197832523ffc194e53341ff5531ca237532f45af94ca4a65853269ffd0f0e073d83ade988c2439092c51b51cf70e97076b01f9a99041fea98e415868bed4990a5fa8b479feb079197ab4d0645af8effa172090a28b3c3ffc0ee051991fdd053e1e90ac2e85a3cffe82b0c0dd85cf22d78a62285e19ffd51bda3470fff297ea1584a5fe530a5a4d877287ff94c1d69361dc61ffe4bd51a4d83fdc1ff407d207df83fba579c3ffc69363a9a1ffe52f5473f01d280ea20ea643aa945f43a6413581ffe52ee475d01da41dbe51ba0ee30b9e432523ffc97aa5255697221784194e065428be8ffa8200a3ffca49052dd441701dc90eeb45f61ffe52d947dfa3f1a8ded49a296341b057054785a090c85294324a3ff908c43e7c447fa14680a32067e4327233980c78061c034083639ea8414a51ffe0609028813ff9a4c48b5e05ab01f481fcc84f829582256c0a5811d344af01a0519cc0d77292703d991fff4a0a1ffe52a907b3309e899be8d9b1eddd2928294a3ffca4e234ec294e2b0b90e688d9b07bdad1540f8a88db051f527b87ff94a380f8aba4e5fb00366c0db2528f053faf53c0fdc8ffe42c2d10a9f46cdbe8294a236c147c527b2942014a50a68be7c469b21185caa43ffca40a07a847ff23ffc35441a5103f7230e9cb9414a50c9284621f3e223fd0a34067e467301b041b1d484a1ffe0dc74372a36581b360dda0392053296cba26ee0c948fff0657146b87fbc3ffca3463fba1ffe4ffe688e02d78783c97390df48df646cb01b301cbc0e470733b751a6834d1687ff81fa50fb40fd603f401db00fd948ba99be8d9b07ff8f6ec5d6c1fba1d5d47e61ffe077003ef03fb90ff007fa29202dde68d1c14a51ffcb49b03ed03f581f3407e8079301d30a45c89e604f383d7d0f4a84b61c7c348990b12a4de9a1cd22642c2016241f9cc2e4121451b882d80f0685a3948891f4c349b0f99052947ff3484513cc09e7290d0dde41f3548626ef21f6a6ef23b5e0ce204b61bbc8b8b81ebeb6de0f4b4e960c9d3779076b81fa80e98130c425b148240b523f3e0a52859903388de0583d414a50c9288bf051b023fd0cfc8ce6069301a600d8204f91c6c10dd8200a24391ffe0414020a810e410f4087b024a81cf01d1e0ea743ab01d640eb451e545a3947990ac2d26e16bc1d36a3c089e6025b019c40a2097721ffcd1db42c2016189fd01d36a3ae51d81d3d4ffe0e9b05899fdd05712172090a0a370856114cba19c4096c0b4e073da144409f09772121c864a6669ccfd874b83b581f2e07de03f34cfda8de23a5c1dac0fc603f301f6916bd341aa3708edf0773945f476bc2439a3205180a3690b5f9ffd064a68d521958195c0eae07eb22d78096c0510027c50f5848734699092c517d0e9b51a243fd01fa116bd345aa0308b4705af016a426188fcf48e994648a211442a1e0c8b5f9a2d500f27ff21e15096a05107a5d0529450f51078294a29780a620a67097da1b050d848ce6033a019f81a1e0d4e035701b00121cd17c424a01dd40ed88b5e9ffd04004243345b80e9a516945a3816a42618b4fc07e7ab27d70543016181f8817848722d78a2d2849607574ffea80794046628c14a51ffe0ff707fd03a9c0ee2077203cc81f481f7e0fee288d219b00a620a67097da1b050d848ce6033a019f81a1e0d4e035701b00a254d12c42b081001090c890e47ff94059168e0b561a7e03f99593eb82a0288013e00c1207c55fb00d1551b3606d903728d3b09b7c0a7f4292024b9125e048d446b823fd106c3016102f0fff25c287e987ff83c1d0a2204b4288e01fa56db68b47027c06fd0394e4b0b1b360f6e853fc15840b633ffa1ffe4af342b0944501e0e85b1a04511d307ff94089168e0b5607f3214a51ffe34f928838bad9712aba626f0214a63c08368e0eff482d85cf21929a044d03c45df030780c20065606570176817740c9f0329143d01fac867197e1052942b08a65d0ce250dc680d81e150b1a05a403fa343a10a183dfa121c8f8e46438239c35f08484424701b81362c06cc064721cb031cd428923a611ce02d301fd15d6cc2c41dfc035dd0d788d7b4673019d019dc068e0348034980d2c06a4069d142f80f68d0c307c732e087bf4321c148e099f04ef253b46f7c12190a528ffe461d0e4701f1cbd1d064381235125e50b1431913bf07bf41005121cb9770647224b91cbc847602e2036580dd00706038b0f46d168c840c157f090e47ff21e1585162eb651708aef8858842e602c6835dd0d788d7a46bda33980ce806760677015200b480cfb0687034580d20069e035101ac80d740d8e034b01a900d7006c60346834e80fe8d05f461d141c41f1c8c8704738121135f086e0424701b30362c072c3aaf04004294a1925147c4dfa040bb41900c9c8f7e64d40119092d69b1c3e4b0ffe4613816d46f1e49bd0ad104004243219251ffc8fff03da340f81f1cd043456314121192c0c271c28016d46f1e08174427810a4343c048d45c30df18583c14a50c92864e4dcf81481cae415a10ab03d1747bf218d61b24321c148e6b32a07486714ce90b9e4325340610ac229976814340b00ce248d1462f818c0745c0b4e1e1d34080a5307d803388f44c0b483e7e121c864a680d21458145c07d899730fff07fb83fe80fa40fee2579a158680b4d048294ce5d00ce32bc29a2ccffe0fd90fff07fb83fe81fdc4ff50fd307f803fd4d1687ff81f490faa07d89a2d0401448721b640dca5c3e0db206e529030401472f21cc51b2c0d9e036503778b0d419291ffe4ff5432a81d680ef00ffa42c5012d9cba43ffc9d844fed428903b380fa287d602884cf187ff93fa10eb20eef267087fc87ff93f850eac077426770ff69c910eb683b54ba78294a3ff91ffe04f827b12279c9f9e0ea703b901f480f508f666767a366c0db206e51a760d280ddf41005121ccf8627d6221e810f6043e024a83a1d0e8488a75c90812d81b5e86d8436ca1b691b2c06cc06cd836780dec0e4603948379c0e141db643908e0c00adc8ade429b014e49f38ced517354f96025b0e12d0ec28ebf5c90814403b6c8d9b039001cd00c124ba949f003979331ce7ba173c89de426c8134409c88bda178f090e432523b3c123e04910328032981eb68f466767a12d81b364cd0436c8e0c158da531e096c4f741ea521d851d7e9a514447036bd0db086d946cb01b301b36070c072301c380ddc057066bf04014487221e810f6043e0743a1d0934a28daf436c21b651b2c06cc06cd81bd81c8c0de70377333e8200a24391ffe4f22443d021ec087c04950753a103408204f2d429e029e80a724f374453a2e791b5e86d8436ca1b691b2c06cc06cd836780e0c0e4606eb8379c0ddc070a03908e0c017368ade42b733c100aa0057802b0213980bfcf4be114e86d8436d21b301b3c0de7072781c8417369be10e854f29677fa366c0db2229e114e8daf436ca36581b360e46276f4ee587ff93b389e0e077103b901e600fa40fbe2767a366c0dca073402880b0b87b3086090dfa073d40ae24f0b0783a3ff90b0b397a73fa048542422e691cd4424399a2c89279df70b9e5e932366c0e1407247a7706ee038501c91eca41464a9c412d80ce2051005cf278f9280e0d9b039001cd021ea8b9a430484ab10adc8ade49f003979137684de46cb017f817beba8270600b9e438281c2829948ade45ef855685cf21bb80e1407241c18015b915bc89bb42a9383185cf219291ffc8c3f033502fdc30f4366a76243ffc1cee0e8e07532f52899c84ec51cbe22ffa629cb28c7ff41c280e4934521ffe05842759216283b94134114f419291ffc8c3f051b93ad942ba8cbb0c2d0401451b811144fd298721ffe4eaf42c50ea787ff93ab10b141f4a0b140fff07fb01ff01d4c077103cc01f441f7c05109d3d08db02d2ccb084dda50b46dbc3ffc0b1007ee673a139781e0e84b4027c4e95a6840ffe830492c2c960e4e86429c029d896223db04242a12111b360d9a037601bb80e48e67a0802890e4e7a86fd03956c5ae1cf0ae29c090a848446cd8323d734839ac036c8106111be41f5125d0529432523ff91ffe09e604f383d990f50b99a613d08ec43544060906cd8e8300e6838a716170323d46ac86691ee6ae368294a3ffc9af60609027c12c2c69d84e521a7c83ffc1ef6cd999c75052947ff8299c0a58052e08e9ac0159c8eac2e439a336b5f38c19291ffe1cf50e55a366c9b5a0f665c538323d9c7686691f5a2e3687ffce088487214a59bf0866c052d0297825f69ca70e7a872ad0d8286c246c32361d0d888d9b0673019d00cec0cee033c01b640de406f406ff81ca00d2a0d77034881a501a3e068426df0b8d59c1c89ff0292814902a22092e50eb019210c64350509fd0fff03e2b381c97080f6645270d2d83d4412191ffe07a844df13691094405260246a3d99117c121f5cf58265de30c225c132c275e7b44090e4e53873d439568d9b036c81bc80de80dff039401cd09b7c2e35428f137810a4a05240497287580c908c8f4efc2283ce90c14a51ffe07c566e010b90485042e6175b2aef81aee86bc46bda33980ce80cee068701a380d20069e035101b041b1c06a4035c01b181a74391c2149814d1203205190ea8c2a587ff936ec3d4414600a6a3f587c4f04864294a3ff91ffe4da44251014981ecc8c3a26d6812350a32053449cdbf178340a1a091a0e8ce6033a033b81aee0691068fbe94848722e790c948ffe461f824b942ba0445029421380193c50c6121c8fff06b3a1ad519cc0676069b035dc0d8a0d0606c30474c25f64d4607b32e6691b3606d9039a0b0b839ea38a71c6b819210f8a86321c66a1ea10a301f8c467d052965cf028783c084d6947ff829f814de053a053d8d3b16a1806e546cd92d900f8a8f7b5ebd4d0787ff9347c96c68bfe09b9a359d0d6a8ce6033b019f81a6c0d7706830361823a629ae26a1a14e0585c8e67439a21b301b360df6037c83ffc1ef689f61ebd01f157a600fe64643811888508142a0a52864966948ffea69ca36bd0db28d9606cd839181ccc07302690889e2685c14a50c928ffe47ff83ded7af407c543d4334851b3606e5037501c080e684d2307b3230e80c548c270327214888c3014d2148e374514ff0fff1ea91a5087ff84bed0d828d864673019d80d1806b509b9cb12a687333b03f44e0c098aa8ade453b8e251154c797e99faccf01f3504b65c6d483c03e232e703de418f1cffce9b62e6c1005173c8fff02a2015141f2e07de07dfa12d9c35c19c65eb414b823a686814341233980ce8069506bb01a64990c4c85180f0671974f4cec02884ced83ea4cdca66aba598487219290b640b66025b016289970ccdb172d053c053d8ab4666b43ebc0ff333721b3407241c183517825b3873871f26639c184b799117e4dc209ea3d9e14fcb27a121c864a428b028b8096d32e6998486ca46cbae8311b2c06cc053d01c641c7c0e3a05cd22e6d171eccc00b7d14c748a5cc5585cf21b291b3e8d96036801c200e4cb0660ce2b8da0b1404f81e96a38f90e408d9606cd81b2a62ac1001090c85294324a118811fe867e467f233fd19cc0674033b01a041a1c0d16034c0359c0d820686034b034ec1aae06c6034e04dcc71ba4c89429501480147e4c8603272123570a00b6e031a0e3990b28841e153f04864294b3208324c1189cf5c173917cc0c7a0a0d0534480c855790a32064e5d238e390246c35dd265604004243214a51aee86bc46bd233980ce80676069301a5819ff3182080084864294a1b051b0c86c44673019d80cf0067e034a81a500d0808ff4a88810a011ae38390a35048d89a2b49b88e9847380a52850d85b90401661d0b9e8200b30f45cf414a51ffc866c066d0336c0a6212fb4360a1b091b0c86c44673019d00cec067806bb81b000cea06b503424c378816a366c1b3406ee038501c91c2142e790c94cbe845df02efc0c1c0c1e030801768193e0510025b013e097e00fd649a28d26d97b007854be2a16100b12058d07efa16900fe8cc0f03da330210d948d9a46cb0366c1b7e0700038c838f80dca20874d344354a5c2031f81f1cc96b46438239c125e6be20f68cc0546cda6798200a1b840ddc0e5a03980b20d090a9a8d44730371d0830ba1a0eaba3658084404650423816781b5e1da00ee607aa8200a18240b14102646cd836680ddc070a72df0b9e432532f590bc20c5f0318012d897b60f0e4288013e05d3e4bd80fd905117ed504b609d84a9288e702d39688414425d9c1005173c8fff04bb025dc0e80075e078f83cbc0f32879c079f12ec517fc4bb903388144097802c4404dbae9165b2c2d1c16bc05b002d483c990ef4cb770f2d0a170294a19c4976685b025d9077a825b4b8682870f17a5d6019c40a2004b6027c4a6f85a382d7869363c9a277243d68ce63bde096c04f819e24a928200a2439116c08b712a38eb7828707448677a504d2144359d0d6886b546b7233980ce80676033c019f80d0a068c034c8341819df2dc2712d2bc20802890e65b9213e0116c08b71a1d0eb7827c4a9285a736db87ff230ea4b6c14a51ffcc28b175b30af11af68c3a051f0e5c919dc051929af426c268b08ae039e03b5d096c0510027c46f68200212190a52bd5b023f2235808d8048d440ba16d80a32e0ae20e32a4a0e492b8a1ffccb1b5802816145d6c9e0121620e4781aee86bc46bda33980ce80cee034701a400d8206a40363034e809f0051025a5229f83e02d3b2121c864a47ff92c600c124b0b259781f1572380f665ccd2366c0e682c2e0e7a8e29c0c908c8f4319018e8719a85180fc60b8d5125c8a4e04979d4d848723ff91ffe34555fb00366c0db20734161712b8071ae0f66461d0f47420ea892f04972149014fe85187c210fff03f721621ecc43ff91ffe05850f0090b1074da39241ef70dbf4370a36581b360e66038134fd837327c050da00735585d3455657d8366c090a8484436c81b940e681a8102380b0b8357c744e1b7e86e246cb036780d940e4606ef0e0c1c83c3ffc7b581fa60a78e9620b9c8649654921758175c0c5a062d818b8192e0eaf03bb02e9a569c15380b6c2c9e71429df834a10b9e432521b291b3e9a5c46cb01b40190c0641072f01c98178e9be5195f2aaf07ebb2b280fe085891bb1278b01b3606ee74fd0ffe45870135808008ffe633981ed5816a078645a7088997a2607f54557830e8955891d34340a1a091a0c8ce6033a019d81a7c06ae033a81671239c08da097e0acf82a412a85239c86724673a33980ce80d5603570167111ee2c9a159e8d3e4350a339819dc06720340834580d1c069006ad81a000b38a4a3230a04828200214a50b9c8ffe6539929bd0a80054102a102a18150e074903b401e440f9207e004038203894f889e703d73298c7a3c14a51ffcaaaf1fcf81f651f6c8b0e15ed2299dd32c25b80f1a07901557c5a78294a3ff9943489e7027a014c814be4a38253123c781eb487a25fcfa3efa5281294d0ac24a3e252d8fe7c8b9c1ec208028b9e44bb025dc0f28878a651fa1626420d29390b122e2e7f3f057125250e1e4555e07a5549b0f5f87ff21584161c4a3a251f129080ec04a2d94794673475d128b48b6e1dea1cfc45431d0d078a205a8ef7879bc61382d346128200a2e790a88054503a501da40f9407e207af2e1ad943916ea756e934546b3a35b919cc0678033f034f819de11ce020022d380a903a814240a2b3d08c28a5e169c42800f75040145cf23ff98c1c48d142a201514151c0bc603a501da40fc4081f041302edc17764a0342c20e27d1b36070a02c30b1703ed5251871f0c9fe45a7087b10dcc3bfd93f407da50f63868a4a9215c485c8242824a383d790800852947ff2627885880c3a24d092689147c496d46bba1af119cc0674034801a980d640d7f036081a9025f649cb02d2015201f74c9d245bf07519184e05b524dc815a10ab249bd102f090e459fa1c591b2c0dbf071f072b8dcc526e00800848642d201520936849b902b421564102ec9bd42db012350898e81615dc85744220015f9d02c2b1a4d643ff9184c0c270d2a1d9582e7219251ffe0664063da2e190bec044c71f90400424322c1d6f7d20ee1ffcb8500ecaa31dc34a8951b4145499f1f0d063a24cf314d6495412190a52864a47c3228f89254859903200152092c00caf432c0af6492d6890f02db125b51aee86bc4673019d019f60690034c01aa00d7406c1034b0355c1afc0b17097d8751992f0056842ac0f45d15f441460800852947ff2e614102e88361bc7a2c9d184c063642861f2582e72e0bc7ff41219091a9bae422604bed0d848d87433a033b80d220d1f731b090e47332399d0e6a8d96036601b401b7e0e3e039701b98090a84845ea59ab8848723edd0b12376257118366c234806e124a38121159201156139f16ea17fc49261c4fa4f801b3606ec038501cc015ae0c8f43ed24d151ace86b546b7233980cec0678033f0341819de492c45a70473823a6424d0f7517d16494816907dd4321c2fa2c2d63a97040047ff2162443d88fb745ff81804268a8c0606b3a1ad10d6a86b646b7233980ce806760677019e00cfc0d3e06ab035dc0d7c0d1703488363c1a0c0d1e06c301aa819de12fb02c68152091b00b1707dd30b8091e40eff48e70474c169c424d0567a1564102e8461185222c990b6a18da121c8529629a83e19888a48dc47af21318147c09bb46ed21bb91b2c0d9b03d22371c0dfc07160733053b10a5084a94979052947ff3111473123d7a0b480aaf0567a47388b960eff629f8f5e8200a2e79907e897604bb812f012f40e7e075d03cdc103c041202ee0177821d68584244d81e59917838f842d24846a42403ff90b12058a03ca23c990a900bff09a2a1690155e0d67435a21ad51adc8ce6033a019d80cf00d3e06bb8345c0d220d8f068f0361819de0acf497d847388b96077a62d0878a82cc8163491148b8703201211471f0c8731dfba1584136c8dda46cb01c180e220716055f9314a4390e3e190e6077a643c921ed0b8809b662a906e211bb48d96037f014a1139f16de90e8c876136d487444db2167808e21f020ddd395b136d0b4e908d090e432523ff9187e0bfe04dba37691bb686ee46ef236580d980d9b06cf0371c0dec06fe0394839981b6e0dce038101c800dc407310657a323d0c908cbf0643832f814fe9b3105cba24b90a50859e030f0b18508a204a1424208cf87ff230180b143c9a17fc0c8f4398a7f104dbce1f117fceade8dec483742c22eae9e98137382260205d091a85b66f1f2aaf03a603b5c0fd4482f423d102d5139f17320f0084d690510ffe462b2315d184c0c27452d2eae5fcf8f44c1f9c8fcf641081695c7c414a50b9c8ffe45ff11e59494a2a7b0e55a729c1b360f76436c81ba80de40def06ff838ec1cac07340737814388c6009bb426f213188f3c0f5f461d11ec81f0e88db051f11f246f2484a223f1b1fc48fe6062a461311f5978c286c242f8819d00d32557a1aee921678a304864294a3ff98e7408fb23eb018a91aee8d7b4673033b80d020d3a1c81048d82e723ff98f6cc73a23eb018a98e268d7742f30339878c2869802f8955e8324a19291ffc861106130309c78c287a54327217c0198c0caf5621a3128200214a514bc12fb5d3b21b050d848d86463d033980ce806761e30a1a540d2206751cf5a275d08c040fa0a52c7b045338e1f497dc100535791c0e0a5288db051f04e988f4c8ce6034081b0423a6365c71b70400433f079410902846008e9a205d112f16f20802b8a702680b0e40830b98844230227d2ee4b0ac0a5285ce47ff272ad3e021ca70e7a8366c0db206ea0379037bc1bfe0e36071d81c801cac073423b503d7d8ec60c3a23b611d201f0e850d046d828f85d30062a46130f18517cc05f1028321a610d328ce6033a019f80d04b2860a5285315a21090e5c9fae29c091c0c8f4eb2113c453fc12190a5285ce47ff23d7d187447201e30a2f980be2472323a403e1d0a1a0a3e046d8de492abc84a2034c21a6519cc0674033f01a0823a612c8091b090e601511c0d14feb79242470765c172eac1244ab831b808a486484c7815238294a1b050d848d874362233980ce80cee033c01a240d2a0d3606bb81a441a3e068408e9826f809d2946d0295029587d903dda0a528a5a085792fb8294a17391ffc85e40613017988e060f8742868236c8e268a6717f792fb87ff218a91aee86bc46bd235ed19cc0674033b033b80d0206c10363033fc1a7411d38df9064a60150436014fe8c8f4324232fc994c14a50a1a08db1c66a23fd0a30e2ca080084864294a19251ffc85610a2c1198c8dac843c1cbe230180c02134563398359d0d6886b54743233980ce8067606a381a441b0c3f9f03a7215205590064e490e81488aab51acd1ffcc6b7075b22d3871f09ea4060302ffc268a8d67435a21ad58ce63f9f11132f42c19cc0674033b01d811db4876e433f035dc1a2e069106c7834781b0c45cb8c55469562998d1857a261dba8d28c69147ff2301817fe134546b3a1ad10d6a8d6e4673019d00cec067806bb8345c0d220d8f068f0361819de12fb08e711a547f3e2226633981e058c22c5cb1def4673816b04d6233991a3471f0b688213caf44d11344d151ace86b546b7233980cec0678033f01a240d2a0d36069f035dc1a0c0d86067784bec816a3f9f11132f44c8ce4461143c0a16900a90e63a139f09ee39569f010e538366c0db20dcf037501bc81bde0dfb06ff838ec0e400e56039a46258294a17390c928c16060b818300ea80ee62325119200f08bc241fcf888991fbcbd1302a403f9d155e0acf43502bce50cec053106bd1365a32301e118c2689cf816b048648e7318c50ce48ce7433aa15907f3e22264673019d00cec0fde5e898351c1a9c0d0602ba23f9d3ada05b6091b427571f10dda46ef236581b3c0e460398a409820021219115e045821381e508294a474c8c2e0fda43de214388c3a41e80f63052947ff230e87e5e852a028ca1cc82d3109348c1e3dde137cda1e8b9c3d9e596ab79a7a261e0a0b4c0aaf2c2d04864324a2898144e051403a301d941e3c07ca07d30aabc0f98c5fa62fe03bed169c11ce49b3b8f88e7a86fd22f5451608bea8b4e0e882e66477dce3e1268abf9f11132359d1f36c5eb4673015201a7ce63a7a263e7a0a52b9991641a12153a20046907b7a22ec7fe838f843e0a2ff8268a850c06b3a1ad119cc0674034a81a6409fc89fa4503218c812f604c60324263c04db4135a15ed0b11c26516b03c0410010a52864947ff230e80c548c2704df0193928da852205bf810a4199c863c099d06825cc08d07a2db8eff84c30223d8e2c17398b5885d402ea83cdc0fc40ffb15e01150c3f5474a83c0ae6468b4c896e03c803cec578040dd0f2544e022d0a15000f223747579d458f42c20e27d6f1812ba0c3824a812e480d9b037081bb80e144591099885ae43bc429fe1ffc858671054589473f01d28578004d6213d874c8200a2e798aa0897604bb812f00bbc13315652a37691bb686ee46ef216280b120d9603660366c1b3c0f2643ca2371c0dd00de7038101c800dc407310242a12111176046902a41155c0f2c85a405578dde517fc134543242323d1ace86b44319018e819cc067406ab01aba1354243934962103449d0c7143c44239c190e6b068a84454547dba16242b32156b095d0b88c22d20456444715c295e00dfe509ad099e0ae2453f026b44e38200a2e790a880545054701da4103e082605db816362984239c328713921ffc8c0602d2387b84872135870d68561228bb148c1f74c51102d20dde517fc441a424744f58294b14688a3e1ede71e9052961aa236580e2c44e471e9441a4ec6a49461aa513f58a22c4e91c9fa366c1c5f139a121c864947dd216906ef29345620d2359d0d6a848e051d0128019cc067603dd26c690d8a0d86066304bee13e424398834848e227483ee90b48377945ff113bd1b360e3b1ed8229383b3a7af60dbc06e10377012111376899f08f3435446cb01c5889c844da1f0d08e72e612bc0213d88fbc3d2c2e790c9485e102f10317c0c60e8ba0a5285ce432523ff90b3242fb02a410c40888a441d62582336814b40a5e053304bed85881e010360a1b0919cc0674034a835dc0d3206c0220d30d511b2c0e660657a763416f407ba43d2211143aea88bb224110fad0c2244860c53441a4294a17390c92864a47ff224bc86a88d9606e381c581ccc0caf4ec68196016f407ba62322295c14b607a44222875d51176447d032721b050d848d864673019d00cec069506bb81a640d800675035a9120887d686110627a18680bb08c7b031abf6d8325218c80cbc09fe44bdc3ae87ff230dc88e48ce6034a835dc189e861121f5b0eb90c6484f60800848647ff21a040d4c28294246a11a40b841eee5bdf030980c6a29ab3765064961620780485c842e6214588b84577c38cf4dd726e7c0c9c8d77435e235e91af686650673019d00cec0cee067d834381a2c069e035101ae81b1c06b80346834e9cae41219121c85294324a19291ffc8bfe09a2a1ad50cec0d0606c304bec8834892f21aa212351b2c0a3f0733032bd3b1a06580327230dc0b842170439821cc50e648d9b06cf01b400db23db046ef037181376848544ed9a7c949ab0ce488321f29727f05294325224bc86a88d9606e381c581ccc0caf4ec68196016f407ba61e39101114cc189e21b2215a10c6a05587a2f04004294a3ff987c08ce6034a834f81a8e0d7702b42bad914b607a44222875d5117643eb43088313d15f6226842bb22c7c48de883b13fd1546473721ce10d980d9e036c01c040dea0452453fa276827341001090c85294324a3ff90ce406810360812350c9c8a3f061b8170886eca8294613018d408d20c4f541330d91112c0a5b040ba11921ba412190a528649432523ff90c64065e21b22299814ae0a5b03d2211143aea88bb21d181235875c897b04ff21a5519cc06c10327230de1ca46ee174c88d9b06f3a1bb80d9809b6436c01c0408a489db14ff05ce4340a341919cc0676067b81a541a7c0d4706bb81ad413fc8568536ba1300c47410010b9c8ffe42e110dd0189e8c2621bb233980d2a0d3e1c75a27f90ad0883b04bd81560509eba6442ec2366c1bce86b4437081b300ce82c83436c0343c08d29462505284693ddd040046bba1af11af48ce6033a019d80ce42829434b01a8008d209fe42b427bb909804b4e08008ffe616207804313c056842ac0f45d0ab20c26040baf020098012fb02f5274f1c67c24390c948daf06df837581bb40de60380038f81cae0e5e0242ab20d093c093b049d02e5d14fe845242cf0276813b60c8e4eaba26d90cbc04e6098b05294324a3ff914ce052c0297014c8851622e115df10b103c02189e217210b98719e9ed346bba1af11af48d7b54d3a33980ce8067606770309819f60d0e068b01a780d4406ba06c701ae00d8c068d069d0a6a80c9c9b9f41f50a4e032002e1c49569acf438b238b91c5e87184238836580d980d9b036881c001c7c1b9843788399c1bde0dbe2961064a5fb40fd987f0442ec105e832bd149c064005c3892ad14fe87164a5183658dcc4389d0e288d9603660371c0dc0e5ea0cfca2bf7a5106845c8f219e00d884bee0c8024ab4647a7ad838b41001090cba814240a235808d89282168e389f46cd81b700dbc0715071782d381dfe9870495025c90858c04794a61a227dc3bc92ac08e283161ace86b54673019d81aee0d86097daeb68288427b975b278047a502bbe06bba1af11af68ce6033a033b81a1c069e03510359c1b1c0686034501a580d7006c6069d10a4c85468529614186498243214a50c9285345c66a28fc0a40048d5e28a1939117c0b6f02800319c0938ba4913f5052942e723ff90c341b9f42ec2146818cee3360d828d864673019d81aee06b509a2b8cf8234847e829501468403c193a6ef2934546b72859962cce1403275099d7b2ce66a169ce5060a52850d02870f6e85a3909c908f4f0920f08b99974c70b4705a703ad97332743a750288bf42d10b3a42ca22df95db43ffc73348d9b036c81b941b9e06ea0379037bc1bf60dff03810387c1c760720072b01cd0585c41e807fb01ff01d4c0771210910930783c3ded847214a60a528fff2115b08e1168e377949a2a359d0d6a8d6e4673019d80cf0067e0683033bc23a611ce07bda1439302424391ffc8fff061f873d42902c22d04972227c08a4bdb10f510fff051b87a88487214a51ffe0a7f4523814980f8a892e4286824bc169c377949a2a359d0d6a8d6e4673019d80cf0067e0683033bc20ea91d308e7211b8487219250c948fff20f6829fd0a3c0a470527014980f8a8caf449721960125e41f545a382d5c6ef28fe649a2a1ad10d6a8674033b0363c1a0c0d86209010758200a243937e839990242a12113512893a380d0fff20f507a882111d1384872f6d9561d055d0a6a41e020f1216c06dba3bda7f3e36884953090e4325211e882de41cd44cf907408126375b0657a8e8c137e0a3b44ef212800cd42e5e168e377945ff416782002121983688458022c824581dcc0776020283b1d83788b471bbca4d15820c8d6748ff98f39fcf8e27d81263d0b20d521db917fc05a66ef341a41fcf8e27d8126058420d522ff86ef285a61e68a4a7a04aa7590191e8e5e46cb01b29c5542d1c0b5237796075817390c92c17460c92316818b6062e03faadcd511b60ac708e72167123b4339e121c85ce4324a192982e48c17030603f9d82ea0452444f824b914740caf5b760584d1fbc85840557905d408a4844902c121a991a9c8ce6033a034f819ce585a47c81ea60f8c0f8f09a2b0401117eea060a52850d028701d8882b8377945ff03db9133e09bb46ed236580d9406f811d18bd0d13ec089e044f931985a381698713e85841e6887bc84872192914fe851e0523829380a4c0caf44972196016f4092f20a222ff86ef28b471c4fa2e5d0b0903860a52c0e545a3816c00b5237796098b04590a1a074503e303e3c1d8e07c449a2a4d05117604a1422287a18243219258236319d03c123be90f08078609a2a1ad10d6a8674033b0363c1a0c0d860246a193925f6063c02e08479466743ad9633839990e8607348e8b41001090cc0ec422c01164122c0ee603bb010141d8ec1061b6da2d1c0b4c22265e85876e89a2a1ad10ce80d17034c84f58c8e42d1c0b52377949a2a359d0d6a8d6e5d40a85a019cc0676033c01f110cfc0d0606778118423a611ce09d70481a0752db743a0cdbb047a436eb03d490380172e9cf50eceae29ddcdcf44cecec2d1c4d98a1b46ef304004294a17391ffc8fff04b7025bc097004b9025d01cf81cfe075c075d81e380f200f2e03cc21e681e6c0f3a079d82018080c0ba703388ffc517fc0510205da279813ce07895fe80f0f8294a4d54096c409860598ffe10b603f9f8023399a46cd81b640dca06ea0379037bc1bf607020390039580e68409d604f01de50b603ff71fcf8323d81261d64812b2a7c0a530529453fafff8148e3fc10ef3408f44e78db74787ce4fd494aa32e121c864a451d01985cbec1e250a52c04745a3816c00b52077943cab018080fc078c451f0236c140c869a433b01a4890fc1219121c864a5fb00d1551b3606e506e781cd080c48535029281490195e892e432c024bc16f414d54a3a8123519cc08d7033f023fd117604a142228f0f853fa146202f414a50a5849421e2c848642310fe7913f48564034aa1a591a5e8ce6033a019e00d0206c10f6ca33f81a6e0d5a097d818d011fe85944a8718a79fcf900440ef2c02303c62dd6c7ec01f010e55a366c0db206ea0379037bc1bfe0e3b072b01cd08054402b43208323d1cbc873146cb036781c8c0dde720f14ec1e1f090e429281490125c9ebd50eb0ee6cecec12190a528a3e09fea487d24a00ce60348a1a491a6c0674033b01a080d84069a097d84fd029ba14d20802864a4e55a366c487c1f010e53873d41bfe0e3603900121509089a681ffa01061356888df064f3ad88294a16c039568d9b1ed82291dfc3ca9f03bcc39791b2c06ca714f04014f6aa11c8a4ec14a57fae3fcf452d014c425f686c2433a01a440a201355025b0ff857fb22a60090f878983bca16c03956b9990f808366c1c7607207f393f9f42c4bf858294a3ff913cc09e703c4a3c3d0a2004b66dbb04b6026b0144028b03fc045a3816c00b52077943caa5fdd0a528589153e31488286878c9fcea13e07f3e0f2745a70c30d3e021cab4e53873d41b3606ea039001cd07f6017f70f2b2a684200a14a51ffc8c3a0a9723c3d19cc06900275213a50892051e051f0dd313fd039580f190589444d04627f0936880ef3090e529e2763c487c092e4f6a81211090ab66c03c623c5908d208df1624822ec7b609a9e428c018e813f49cd333ab078c42860f1685a3b19282412b0a44fd439990e6a8d960368036fdfb4c14e014ec06700804239991cce87345c9a036580d980d9b06ed037981c9c0dee06cd348a82002e30c4e78205e09f0e8ba0dcce5ea0e00bf640e050e3e4390236581b360dc70370b97a838021c091b2c0d9b0365039180ddce41e168ed26e7d1a3f527d71048d440ba1700112c253e0800852942e723ff91ffe07a84d2883ded0fdc8c3a1f8ba33980d120695069b035dc7dee3f2f452d04bed0d848d8646c3a19d00cec0cee0348819d40d6a0d1f04df04a3809d2881745f33edf8294a17390c928ffe429a218a90a42052202f28309c0c9caacf46c321b1170fa88be033b019e00d2806840806254e174920b1f258f04864294a19251ffc8681034701a401a4c06c1097d8fbe90a420a3e0291012352a22064e445f0309c16de062a435e2776d0ce80440034501a5813f4b9eb09850529429a25351f4a414a50b9c8689034a834d81aee3ede451f014d125f686c246c32361d0ce80676067701a440d6a0d1f04df04a3809d293bf44cb81181d03414a50b9c8fff03e2ae9391b3614ec46630fb2114b412fb43612361d0ce80cee068b81a441a3e09be0947013a517cc133a0800852942e7219251ffc8534431521794184e2acf4327222f81b0c8676034a0556080643ffc1eccb99a46cdbdcf8294a3ffc14ce052c02980474d0d02868246832341d19cc0674033b033b80d2a0d7606bb81a440d320694035a8347c268a07e95f462366c0db206e51f468fa501eccbdcd0f5105ce47ff230e80c5485e51e30a2f9881fc1611f3c43ffc0ddc1cab5a2a826ed16ac07c5426303f9911b6191c4283213e518f404621cf58c078294a236c147c11cb11ff0ffe47ff8f9bd34a2b29e1ffe06d95f310366c73343d9a08028455422b2f9091b8e86e546cb0366c1bb40d9a0a65226ed108c5bae0a528b9e432523ffc1b5e86d8436ca36580d980d9b072301cb00ddc07300e55ad15429949aa945ab016b80f8a84c607f32143411b60a3e1f21a18e80c8c8cbf05ef06399cf40529848723ff91ffe0455422b224f80b0a092e43f7211387b14bd8e42220f6211b2c0d9745ab037581bb407080366013795e5c0e0e0262a15800aa02b6a1ffe3dd207b32e65c218211d303d42100535443e15026f226ed138c0452442f08edd1b3606e57c210dda4377236581b360dc7020021219121c852947ff23ffc187407a8451b853b134a2092e47bda33180fdc84a2028701235117c3ded452d04bed0d8286c246c3a33980ce80cee034281a441a3e09be09470205d0880aade1ffcb9424ecaa35dd0d788d7b461382dbc19cc067406770f02c3bb6868e0348034980d140696035201b181a74391c0870211002a2209fa463384c29ccd2366c0db206e50eae21005121c864a451b8147029d8ba0c04972dcc5199e066a061d8227c08a49fe802710106109a06d120b1055121ffe35c145a38e665ecd43ff9187e089f0fc6a1155111c2c5a0dca0702039a0e7f5a7ecdde5168e051007ff8f66509683da35ccca750d61743ffdecd4b0b91ccc873446cb0366c1bb4072407ffb65f82d20fe685a70f0787ff8f6203f74366c0dcad3b2173cb830056f215b91376855070630401448721155591e756e08aab0c83ab73d8116170144072d20fff03048b129ea2c39990e688d9606cd81c201b3407245cf9052947ff24dcd0c000d67435a21ad51adc8ce6033a019d80cf0067e0346034d80d320d0606c3033bc23a612fb0f020f56c08fc846c046b073bc20ea89ae428c8140829a41001090c8460045f0205d091a84c809fa213f04d74321c7a603f9a7a44333a121c8a6e029204774eadc1678322419c40c1205101cb4813e07a708708470b2385d1b2c0d9e0368039180e620ddf37d70ade42b721540e9ec10057a568ade42b7236580aa20dda1631041882d29dfe826284dc827c2ab185cb229f82e541b281c8cb08a23d812060cfcb98c19ff064a439001cd0726c43d60b8212360e688d9b749d0429099d3a590f9905294290a1c38487224b9618c05c4243105ce42ec2a69d27d61ad6080084865e68a1028115c091603b303b5d79de3cf747232391d0e488d9603660366c1b5e0700072f01ba41bdc0dfe039501b940de407341ccc8eda475b4419074ae04f81e74239991b2c0dda072f3a6e871f21c811b2c0d9b0723039980e608dea749a237a5ccc839791cbe87304398a36580d980d9b06cf036e80dfc0706038881c580e720da706fd01c680db2070206ef3c818200a243975008d9b036a036b80db206e5037501bc80de80def06fd837fc0e040e36039001ca01cac07340737839d877e48e5e4398a1cc91b2c0d9e036801b281b7406fa038301c440e2c0e4606ef0371878ba8bfe1e43222d8116e045c045d039dc1d9c076a03ba03bbc081c0411048f012400ed8890709a2a3add0d6a8d6e433b019e01a0c0cef08e98473809f005890294af21d4b9c076442868e9ec76341141e1e424390c94bc591ccc813e00b123a440bf8ae41c74863c7405cbaf1d5731085ba05bb028ecd9641631e3941710170eeb620c9485c91e36832bd0c80f05e0802890e43252327816f406610f5ea29fd0952095612ee22119e1e417390bb08c0755628d6784872192972f83c57428b028b971b414a51ffcbc471e19a279813cef126090c8d7746bd233980cec0681067f8f070246c419074845fc60802890e445b022dc0ed40774077781db1120e0eb745a7349b85cf25fc53552845242242261c178e864202ff05a282e72f0c10bace9ce080085ce5e12a15040a840a86054381f240fc0052942c4ba7a9e11b8f89d3787ea8d468f06d09f017f148320e90c169c3bda117c11fa09f017f148320e90c3d2c2439173c9db042c601238262c85a15d7122af817ee08ef42928cd787ff2359d31461ad60b9c8ffe4360a361919cc067606a3835bc1aee06b502ec230980c528afb1245a2c7c828ce501ca9c3ffc71f08b4f46afa8afcead414a50c948ffe426b0ea7c772c0f9a03a601f641fae07ea03e60e93446f4b99907232391d0e4a878046cb01b301b3c0dd606ed01c101c4e0dbb0707038b81c4c3b6602c60ee64195e865802c4813e01f9cbb9b45ff0303c0c0a37861d7803d7d13ce0c3a086084254600a3bac0647218c8197c0cbf171b26cc41eec851e1bc92eb6108c40a5e097da759d0d84897b033a026d90d22e2e6121c852946438eb610944048e02e2077c93b4005b6045f8b8d912ac0452443f8ebf50a323dda191ebab80c9106400647a1815d71410010b9c864a5db7a15040a840a86054381d240f920f9603f003f1c73320efe45a70edec195e864005c38323d191c8b9745ff018c80b6829ad159d052947ff219600b1204f807db2ad8825f62b9944f381eb9526e3d1e76dabb6772f93b5442890e6641df68b4e1c7c22ff9d5dc10050c94bb560657aab7118de05ba161cab0d5191c8c0f059d82cb9165e8aef02120554832006a2dd624eaed17fc10644607818141c8c8e474392a1c991b2c06cc06cf01b401bac0dda03820389c1b760e0e0717038981b3e3a77020021219121c8529432523ff90b1204f81bbca99e03a543ad602c60eb88195e865805a701e100f0285481d78013804a7c89e7061d0430457b2189e1d7c04368191cbad8477d218e80944048e02e2028f8091a9da002db029fd0952095602d021149155c0abf443f815a1109c0575534f220d80ef885191d7ea299c18ac9d464ecaa35dd15fc11f43dc10649424e2776c0d0a90592463090e432521978197e0cbe0d98824b942ece99e121ca3a31c9faeb71091c21b343228291c75ca08ef055f85a28200a103009a0e5c20802864005c382cfd0b428431157f0ffe461f88e8c47aae4fe121cba04125d090e432523ff9187e3ac40657ab10c55b885ba064721710586a8b3b0497230bd165cb4b602229d56832002e1c191c8b975cc42165435dc8b3f423a8abf8647a19210c800c87756d0b4e71f104014325213e04cf03a4d11bd232bd1c8c8cbf0637032f81b2c0a7f4d98837581bb4052844dda1379474609db0262a211822941005121c88b6045b8249c1cee0ece03b501dd01dde076c51bd239191b2c0dbf19ce03add169c3a8b45ff3a828294a323d190e0764428683b1908c43a8109a281625a284e9f46b741bb80e48073074dd067810b2ade685a72c59960b23ed914ceaf9a1f5ee9ca0a528a5a0e9012fb87ebae3e173320b4e0f0d0b4e0f0904f837d7068c467301b0425f6068c5cc6068d877b22d383d2c14b1606427bc4e74743c3f5439190e48872646cb0366c0da00daf03728367ca40c12d9bc3c41c51b8e86e54373236581b3606d0072f01c900e6a89e21b34e41a0d948d9f46cb01b41239410011076130a0800885627ad103d1bb51064714f38f7173d0b9e5c538e3dc79fc14a517fc134543232359d1adc9396472f233980cf0050d06cb019f819de07c8436501be9a03ce86d0ae22754433883239557a0e5e472fa1cc10e648d9603660366c0da006ca06e381c680e040dc64c0539790fe3040146f32379d0dea8d960366036780d940dc7037001c041c7e0e374743161c080306ca46cfa36580da00dda039339ee9cf585d89d018486829421b3834081a380d20398d091b0c3705bf8cce84872257c096424ba1c8c0dde0294a3ffc1376b907026301f151ef68a3e080c8487481fc2e793a7c152f09bd05ce45e7017984ff414190d3086994673019d01a6c06c227a90401448722e790c949cab4e5386fd03e020d9b0242212150de406f406fd837fc734804e01cdd868cc3a26aea343242233808ca0422042381090357c9831456da12a41b2c0bfa171aa3918178e8cbf02f61d9c8200a24390c9488df0239010c0125c89bb449d8377914fe8d9e029421cc40cd2ba8e119c04651c952bd34c18c100515bc856e421219798200a385d58fa86d004238377c26f4100573341aa9481c326b827aad3d9cc8a74a883243ffc0ff810c61ecd05ce4324a183056fc750c3a54203744f10aaf159f09be71c30ce6033b035e9c54c30e9c80c24390dca072072f10400444b810a423e6e3a60ce80cee03488347c8524931c5cbc1d501d5e8e5a341c243a0b12e5d224fc2e5e1b8e8d96072f0c8e827c019c591ec3ff90b0a88b6098a26da15bc856e44dda13790864042508310b9e43652367d34b88d96036801c200e4c1e05056f215b90aa00bfa178f09ff41f5048446ef23678371423b820c42e791ffc8c3f71eb0ce627e105ce575b235dd1af48ce6033b034581ace068d1c26026bd09b0b93304cf217610ab205490ad139001ffd05a40f05382023af090e437281bc81bde0702071b01c801cac1d9b125d0b9a45bb92b182c4958d8200217390be80bee02650625831080568421008178200a2e7908180424056da2fe82b04136171f426be0b4a1dba14f4100849869db68324ae3c87ff41001090c852942e723ff918740a3e029a226f8251c09d64274a205d089809970246a1761126e049a061302a785774862c26f41bb80e4814ca5c18218b828c8534851f103f862ba4164184c0c273a950ffe461d1a4d82002784c2e7419c5c3dc2618130e76420bf0187a1f0c850c0f750681434227c6c19cc067806bb81b10bf941a240d2a518a1ffc8c3a09d509ee0f530529451b11b98294a29180b82253e0a528ffe461d014844eb419253436e3620c9290191c45a18f0327413d439569ca71c538366c5d4686f2039a38c282e7255847ff412190a52864947ff214d1147e05200246a193916de767a3b941002133e0a470ab201904190c09bf10d9a10382002215c26741001080284c602690275d083088973f6d04864294a7c046f24ae354251014782478123609eae29e1ffcac8018ad0e5e4398a36581b3c0e4606ef34a4839201cc0f1ac1c080e4010f545cd224390c94aabe48c923358a58c27b87ab4c01981cc10051b3406ee038501c9045a404185c180ba844dd412190a528649429a240640a32064e4246a17050ad41005173c854402a2815b03ed4b2cc360c4f804dbcdde470ec8f2642c52e2e8b5404559c38a1da41dae858a0288377a8200a2e796f00385142a20151443d807da427c12bd8487215b1257a87084384a1c291c2c8a7704f7836580d980d9b06cf0371c1ccc0da7036c81c8021ea86e205cd21215093c4c120a20e0a60a528ffe461381468d7fc7e002e741005173c9a5246cd836680ddc070a03920e0c015bc856e5c1ea109417beb06a0802b837026e210c820c41001106e4efe173cb830056f215b909b88aa602ff0bc78dce8b9e8314a30980bb08997216b0440093908db5fdf052947ff2de18703489e604f38de1c1ebeb6dd0f4b0d7746bd233980cec0d67034693898294a3ff96f948cda066d8296814bc0a671c082de1c3e6419256f96064e4360a1b091b0c8d874362233980ce806760677019e00cfc068506a3835dc0d220d4e035a8347c0d0837e86fed0f5f47e7213d9ba3c13e0555e0f5f4e53872ad39ea1f0106cd81b640dd406f206f7839580e68de820800848647ff2de145d5c84f81b44072ad0b08058903c02366c1f9c8720061d018a5184c07a544df047f0251c09d6491d21130091ab79f4a7d2107015ccab666f0e1faa09f02aaf03e601fa9bddc14a50b9c8ffe430d06e7d0bb08c66051b0cba82002213c08542c1e090caeae5b4407c040b08058903c023f395d6cb0051214035dd0d788d7a4673019d00cec0681034301a901aae0d7e067f8de490944048d5bceb79f91d187a58241222f87bb410010a528ffe445f816d811fe8428040ba10706f1eb01a29f5090e4497224bd12f410010838041a15dd0d9a46cd8aaf923248a4e2971058a6ef5378442c51e408294ada200f00850e1eed07e507eba16286ef48536029cae36827c2ad282e7219251ffe05611b6da18b018b40c5e064b819301d5e075903bb03bbc0f3c0faf03f281fe40ffc05d103fe212d809f0dd860b12b1fa6e9c8a170294a19c46e9e850e1eff06ca46cd2367d1b2c0d9b0368039780e6807260832019213bf0323e6d101e1a6dc806716e51090e453fa528c125c85c412b5058916142c978200a24390c9494ec4ab2028dc6e62892e4335030ec113e1a74022922569110e0474083105b002d481e1961b01fd6121c86d9037281c08410e892e444f814983b9e114a09ac05101b3f81e196e2e91ce4433810d80ce48ce6034481a546dda052943daa54b914bc773a0a528ffe5b7681ed56ddc858402c481fc1187436f708eba296814bc0a671b82219c919cc0689034a9dce82002dba919cc0681034701a40137c128e04eb2205d0898054a097710678200235dd1af48ce6033b019c80d400ad6569b92fc98a4222684e7b6eb82c495449b6e8f568200219f81a7c0482456b2b4dc8eac14a51ffc89e703daa3d590ce2051011f7a16256dbc14a50b9c864947ff8d9f50c140c16060b819340ea80756077301dd01e6e07d403f103fbc1ff60ff6425b0dabd13cc053205330297c28b036bf5b5a36be9b418784820023ff9189e8d7746bd233980cec0672067f81a8114e43ff9239c86724673035dd69a43ff96d4ab6aa03c22daa48e7419c5b44c19c919cc0d7702c306298294ada79142e369f03c2214383df419c5b44410011ffc86711b4481e1128b0062946bba35e919cc0676033901a0419fe06a008e9a29c86bba35e919cc067603392e9d8288813e1b3fc14a514ac0a1e0286b6828288b6808274a4a38267419c40b6035254e750fff1a4d83fdc1ff40ea6075381dc40ee4079903e881f481f7e0fee1a7a813e06b8205106cd3090e42422763d717c3ffc09ac36555a762371d0dca8d9606cd837680e4817f14d54ad7bc3d4434d90d388ce6033b019c80d020cff4c090ffe5afba15c40b0c052947ff8d9016c840f66569ea366c0e0407340aa22b0b86a248a7f42868291c3e2c4254239cd0721ffc8fff0783ad8a90cd82c2e439a2366c5a7a0f664c4f0d07123ae8c3a06bba33980d440adf0c59a2abc1fcc8b573a8704004200a24390c948fff1a92a2d5c1fcc989e05578c311159c8a97134f221380852084f1aff03d995a7a8d9b036c81b941b9e0702039a029fd149c05260657a24b9088c0b7b02292128513b60465020c21b291b3e8d960368037680e4cbea20a528ffe461d0d66919b610b5490b951c87ff23ffc0fdcadc54587090a0239c35eb1e0f0b9e51dba261c134e2f1e0a528ffe47ff830fc313c35cc4336014e0585caeb65a81839990e68a9bd06bba36581b360f664673037681c3c07241a2a830e80d202fa8458b01f15098c0455451f1524848723ffc0a900ace455783f9916ae2e364f808763c632c7dc2121c8ffe47ff814e40a740a76029a8d6ac0fdcadc54587090a0239c0f0742a406278159c8aaf07f322d5c3e021bf4474b052942b88d5a90a62090e47ff23ffc09ac05860c4f0d6681eccb58a4447028dc476214983f1b0ffe47ff8d071212a0c3a08eba47381aee8f0746730d4950d440b57056f83f99155e62ce0800864a47ff8b4f51b3606f206f7838ec0e680e7604df8d3ec1e0eb52545ab83f9961888aaf056722a5c4d3c884e02148213c6a7012b0430c013c1410e889f051d02e38a5fc10011ffe3515423d0d4650b08189e1a408d49516ae0fe6586222abc159c8a96054b89a79109c042904278d4e00f50890e4294a3ff91ffe0c3f0447028dc476e9f8d46cd81b941cac0e760a76224b912ae089f066ba3d990c300c3e484a85951216a85f0052d035dd19cc4a36121c852947ff23ffc3ab8888e051b88edd3f1a8d9b0372853b1125c8641044f81f151ecc8c3a051f17d38200a243939ea1f010dfa0763c0908892e446f812a0083084444bb90fff117207a8837701c91a5243ffc1e0eafb8638f05ce47ff2161069f091ce4c4f324b873321cd51b2c06d0038001b9869d829fe1ffe04621ef70daf436d236581b3c0e6607030b0b853fcbab0294c14a51ffe050e1ef705840c4f09131a3ec14a51ffc8fff04f30279c14cc0f6643d421441a74c243912cc04b0125d090e54d90d2ed111c34df4fc6a2278476e8d9b039a2c2e8200a2439699e1f8d444f822780830898611dba366c0dca2ac337710401444f0276c29381062121c864a4365236691b2c0d9b06d7837980e0006e5039a01149113e092e451b829fd149c09da0657a185427343ff91ffe07ee56e2a2c39a59c1b640dca073446ad0ffe47ff830fc51940f07450f8d289162c8e1e470fa36581b3606ca072301bb969d426ed4d94137a69401aa2298f090e46cd250ad1b36048e293704b61a37216100b12239614cb8d1401f6e07f1076d01e500f9c0fdf07ed83e6c1d3c06716913269b54e105100294a3ff968e8348344f32cec8c4f0d201a384c9819ccc913068fa84f868ed040042e7215a915acb1b642ac020fd6f3c4739212ab3ae0a5284f8120e891b58ca41e0509f09076689c345018d10c6541f6e07f103ca01f381fbe0fdb07cd83a780a20d17e0b601d8f3bd1052947ff213e00ce2222642d80c6511eee850e167630c286cd01bb80e481aa94ef697f1873b8c65476dc1005121c852942b88ced9142e0a5f02988cedc686e84160417022d8116e077503bc013e00a5286711a1ca16c12a3c3add0a1c3b1a121cb41943a403c7c1f2e07d503ec0124408028671027c099e10e0087024703236581b360d9e036501b541c8c06ee036d0535808aa8450442f1aa987ff21618313cd0460c94b410432b03ab809f005294be2a14387bf462158fa414a50c94b3f7432a01d680ce233f90787214383e0410010802b3fe020c2213809a40817450b211850d64100108322fae040ba2368f28416c063cc606e0ce2090e4294a192967a085b205b301d481dbe0f2f03e801f78092405cc471f21c810e428d9606cd836780d9406d5037081b6867b80f0642870f7a87ff213e008aa94d602c3011410f64909519dc85950590685aa0fe5040159e5211e867908415027c273399e3839ec09f05f460a52850e027c33bd8200a243908280415043d021ec672c11520e8807ba078b88b903d041005085c115659683ffa1ffcacb40200a243966f23335420b020b8124e049403ba81de00ce233a744470ebf99c62ce9009f0ce6e0b600eb758c9227980ae0870c46cb036bc22b41444483c1440672c115a0a528ffe427a31ed86d7a1b650db48d9606cd836781c8c0e66039801c84ae2414a51ffc84f8022b236bd0db086d946cb01b301b360e46038701bb80e60337a59192279c66be1d860a206fae0802890e420a0105410f4087b021f021f8092a0496039e03a3c1d5c075a027c011511b5e86d846cb01b300dec0e4607330379c0e1c33560e850b9e48320bea10a2004de426882f1d17be1d8915ef0b9e432523ff966800caf599b82f1d0be0058619a483a1d149c04d109dd052947ff2279c313c10c618fa247381cf68a1f4e670b77030a857c85cf2ccdc178e84d102772b1850a6ca3460c28098709cb04014487214a5173c8ffe5946a279813ce0532052d8cb990a88054605e301da40f940f9703ef03f180fcc0bb707af2465008ac92ca46d7a16f01b2c0dc7037403998125c9e3c0804012880a4c089f04ad211a42fbab307421b0219c239c90a8594a067287ff2144065f2045446d7a1b691b2c0d9e06e3839980e422ce107dd24e597a8424391ffc889f02c30cbc11b2c0dc704972cba5711c1c341cae0af645bb816e40c72117b42d483ee95e724d4a65c28f1f079781e2964865512173c864a59480cb1d0c1c0c1e060f81840195c05da03da246140f54a61b46cd81c1408ac86d843660379c0e1c04e542be22bdd130c05b90aab32b819600b6dd1ddc0fae03388b5e4beec1005121c864a428b028b8145e0ca6194f8f5b85cf219290ce232a14318018c40caa0eee03db25f75239c95444288019c91b360ce606fb81cc00cfc2fad16c921f013bdc1f225b6ead331e8d0f464447011591b5e86d846cb01b300d9406f603948379d94943398117e781a4d30a693298907f803fd0b4cc7a7cca250ce23232027c2dc9993a214481e3c07ca07d383eb86500853e19399008993e03bed63460a1f3c75040158c90b0a058fc9e2c06cd81bb809f0c8e60ce2c9aa121c8e66439aa49751b2c06d006d781b996dd410c026ac24390c94b23159190c9790a2c0a2e078f83e5c0faab8de0b9cb2591ffd325547e301f985c4611a464af14185236324a827c0465022b417391ffcb2464773813e00b0c189e028805f15239ca44c0677a62590cf0061a26d3323f479f0b1f91b3606ee027c01440998cc8a509f0102646cd81cc00a20606e5b86b1c442de011102348041857d6045598c9319b991423ae80ecc0769077383bb86452b192633904f85cb531da423d0c78c0b6032211906a1e718d243ff91f8c07e61711846900a2205860c4f0c3100ad48fba42ac0539009f031f4022b255ac1ebc888e0acc95c287ff21618313c30c402b52156063e804f81901a1444be2c55ac204cb1a906cd82e6917368d9a039802ddc63f085113037064a564b832bd170e1ec60b9c8ffe461d043183182a4410a3212fb82e723ff90b0c189e1236015a94506623a0e608d9b03902c5b8487219290a2c0a2e078f83e5c0faa07d802d82e3698ec2c71c3bf4c6cc63aab192633f05ce47ff2c71925f686c146c3233980cec0d3e033a81ad40b0c056a5220988e96f031b6827c31c2851b89c7822b249d96e1c3ff90b0c189e02b52156031828afb057f891a40f0a0f0e03bd2e5a820021739635c3ffa080085ce47ff23bfd5bc005860c4f0bcc4489823f00ad50e3e4390a36581b3c06da61950f3e594b05b01df70ffe51cb22c383a74c3100b521e0a0b6039ea0b603ada0b600f06075b81df809f05f76149e24ba5fb23ffa1ffcafd90f0304864324a11e8629085120513814500a2a074603b283b380f1a0f1e03e481f280fa00fa607d381f581f5c07cc47ff216a41f3c858605578c59d239c8672433aa13e0595605100673019d81f368d3e06a30bbf5159c8adf022482a592374c30c0ad48f9b469f21a8119cc0676033901a400d300d7a027c0c53c1eb4851018a9a1318133e07c1446d8a06977ea8b90113e2f1f5f9904004294a3ff9187411d749470299d0b4c10010b9cb123440b025b8097004b9039f01d701d76078e03c803cb80f340f36079d03cec0f248ffe42c3016a40f2a97f7427c014400ae20ffe577ea8b900892308403c4a30e809d492b04348a479097dc17390c928ffe5888a1750182c0c1703aa03b980fd485a907f3a16180c528d77574c233980ce4473a1ffcb10c475788e590b0c1d320b9c86495861217580c580c5a062d818b80eec0eef03cf03ebc0fca07f903ff03f5d0b5207f5586c2219c086c11ce43392339d09f005100673019d01a7c0d56035703ff90b0c0aaf02ce22b39166c88d7047b8152016fc10a842c921fc1125e05b411720bbf50b98af1f071f23659863410015a6430cf040ba2368156c059c46adabcb035741184152e0b26508fa48586ab4115508ac84440223010052c60243a59703ffa0ae2b7160800848642d48c289081408ae04578116008b2045a075d01d980ed20edf077383bb8080a0488076ba7a900edc8ffe427c01618155e189e056722a58cbc41184423c0461054b85918200217391ffcb07a42a0015040a840a86054381da80f220f9607dd81f840fc807d95847a474d61161a061ffcb089497da1b0519cc0d3e23f104f802880c1f41f6ca2e41e8f04014a458bc7c5dfa889e5e4108bf05b7059187ff215c4161cae6a5f1884f80200ac1851d9e0f1f07cb81f540fb00f9a5655814400f9ca678438021c091c0c8d9606cd836780d940e46037701b685f1ebea260bc305d57dc07da97dc076c97d38bf605f7004004243214a51ffc8fcf47e7213580b0a300518030c0e514bc12fb4360a1b090d888ce6033a019e00cfc0d0f06a701ab80d800684180b04efd08340836047fa235c091a85b6258f04004243214a51ffcaeb655df035dd0d788d7a4673019d00cec068106870356c1afe06a406ab835f819fe301609dfa1068106c041c047fa235c091a85b60eeda2bb90b288a36028c8309831b41001090c852947ff210a0109e042a047fa22fc091a85c004a7a2ce9160e8a46030d063e846db0018294a299c23a6932a5d6d040042432bfbc25f62eb646bba35e919cc06760340833fc11fe8461045f81188277e848d42149a1e8200212190d8286c246c321b1119cc0674033b019e00cfc0699034a01a1011fe8461045f81188277e848d427c810a49fa42c394cbcbee01fac07ec0793014400802afbe42060bbf50802885e02270243945c82fc346cb0371c1c8c092e57d421118b0bc37581bb409b644dda303c262c100524ba2efd51720bc405e3e1062239c8672433aa33bd19cc0676033c035dc1b0c0d6e5f5704620f81099f5f53085e5f510ffe42c32c5f8523850982881aa98200a24390c9485b205b303cbc0ff007fa03f4217311c7c87204390a36581b360d9e1655814400d940e46037701b681fb69aa9422aa115910bc49560802890e432523ff95ed22f5542d902d9816ce0770079781f780fd087f242e62b4405a642f33179c838f91c7e934a46cb01b30161c06ca038703f6d5e9e884e055b010610ad2844405478af68200a3b3c1e3e0f9707cd23e7d5b8cad321688013e05e9e884e0288099e10e008e0646cb036780d9406da24ad0ffe57a623f590fe8af33179c95fa82002b75040bc36583834bad409f02f4157a203b780f2c07f607dd2f24979d8400837801bd965341fb00fb40400579421db11dbcad3217988817869f21a8519cc0cee034081a0164fc14a5272e85a21ffc85860c4f2d3785cf21764262c33980ce8067e03412c9f979223c995a58ad105e432d10176a2b4b10ae2b6c25e2010620888045646d7a1b610db28d9603660366c0e180e4603870393c0ddc0570176e97f1848721b291b2e8d9a46cb01b301b360daf037e01c000dac1544022b211415d9e844604ab01960147629fe08028b9e422aa8b901b5e86d8436ca36580d980d9b036501c301c8c0dfa03870393c0ddc0570083205fc51376aedd020c2269c178e9d8905ef82bdd0af4844605bb828ecb7ac10051ffc8c3f0222046b8084a0af6457ba2ddc61743f3d5d300510175b0b96c7e7424390c92864a43652365d1b348d9603660366c1b5e0700036b0115908a0887f02510255c12ac12cf4a2f829fd0b680caf428c04b1cc634ba647ff43ff95bc02e9207e7a3f395a202e985d3304f802882226853384bed0d828d864673019d80cfc068c033aaab6830481440647c10c82b7439185e3c19290caaaace0d020cff03468474d55b41615164435dd1af48ce6033b01a0419feb27e121c864a43388b9ed0b640b6603a901dc01e5e07de03fc01fe80fd085cc45af038f90e408d9606cd81b281c8c070a0f02ac208200a24395cc68414020a821e810f60495075701d680e9aae6e027c045486d7a1b650db48d9606cd836781c8c0e66039801c840a204e4a5cae0fd603f603c980ed807da027c0144045c81e9658fc8d9b02881cab85cf2192916bc2e2c1726a1780195c0775027c01441646c1005121cae3d420b0249c0ef004f802880182439569407056f2366c0db210f542bc9d5b8487219295c688516051703c7c0fb004f802881ca89718a144009f0aace3c582e2e5c5b04a9125d051027d31e0558d9040145cf215100a8a0ed607cb83f180fcc2c5e58fd04462289040145cf219295c0615444657a366c16ee0d9a037701c90083094d6444f013401b5e86d846cb01b300de006f6038601c385c0a09bf0277214d813769d3e24f1088e030a9453852701005173c954446cd836680e4804184a6b2227809a00daf436c236580d9806f0037b0379c09dc84f144dfa30ec3b6c888e05e3a14e40c280987139d05d846b3a1ad519cc0676033f0341890a410010a52add4453384bed0d828ce6033f034f80904883f0a2c0ad696db2474d0d028d064342233980cec067806bb81ad40d88b7220a2099d228b0182c42eb07ce47ff22c39554c243917369213471f21c851b2c0d9e06e381b6808aa8456422711dd82882d41820023ff90b0c1e4d0c4f053c856b4b6405b342d9d445f81001090c8ffe42c307934313c048142b52b4dc0ab010a8440ba630509480afb48e10ffe424121618f26c14a5095c095e08e9a42a10d028ce6069f2d3783fb216a4c0dc14a55b04895e08e9a1a051a0c8ce6033b019f81a7c0d560358819d40d52b6021ffc858626c1064947ff81184152e048049c102c5c9bcc1001080285ce47ff214405a8287b647aba55111b360d9a037701cc0303687c042d48118858b207f642412b4c80cfc86804673033b80d7406a109a9218900c4c2d4f040ba1064152e041842b4a13400ab409b642ec225ec0c6a6eca080285ce442702ad80830856944c302a58136c85d842630267c17de8c7a0f9122e4079fa55111b360d9a037701c902fe29064136509bb87ff216180ab215aa0b0c313e0a208b920ce486754673019d80cfc0d06593f052947ff2b491161c268254cba299c0a6478720a528ffe47ef01e500fe22d101676019c45a048dc746cb036bc08aa84490a2c0627848d2856a457d81560c60c1001090c8529453384bed0d828d864362233980cec0678033f019d40d08478e59eaacf716740243908aa84564443024b90944089f097207b08294ab3b07ff410050a528ffe566ca366c1b34041844270b3a513ce07b0549b87a6966f236bd0db48d9606cf039980e422cd74487219290b525406290207b04a2c0488d152e48ea0db2070259a50fda5668a14a512bc216859752cd00f4d13965975040144872144059900418422b21155089c508e121c86ca46cfa36580da00dda03930419008ac84554a15a137912ac09c614ff14580c4f134a82c302abc313c15aa494612060b0c8e5a1b0c86c44673019d80cf0067e033a81a1130243ff90ae20b0e11cb299782c287ee84df84ee8200ab2885cf416143a7425dc94ac3f3d0f0091d33c29090e432521b940e40107142d902d982e54b24d2aa214d6564096a88a6b2542d2e48469209504bce088c0444201d06090cec010051b3406ee0385026ed0adc8ade42191bbf825a8287c242416f05cdc359c0d8260b20e68b18e08028b9e4384238591c2e8d9606cf01b400d940e4603710377c08308484421806e744ddc4a786cfcb0fd58501008473321cd11b2c0d9b038401c9161044021608410c84ddc277d14dc13ca3058625a1b36070a03048ad785cda16f0c0cc359d0d6a8d6e4673019d80cf0067e0683033bd30243ffc0f300fbe0783a4d140b621fa613dc1ea2121c864a464f02ddc3ea22e5e13dc1e22173c864a431c031bc992c2c3c3c582c1056140366c0e14b0820c9486484647a31bc954424390c948b8702e2032bd125c8c6f2a8d064a466f819b8657c2d380b4a3f3e290433fa1b34923746cd81b940e681e3c21eb0b9e4dce81005173c8ade42b7215400aa21e36178f0ade42b721548e9ecaf687db41219126c04980b23090e4372a398837281c800e68229d21eb2be645ff013e00a52abdb48e9a25780d0286824683a1a1119cc06740677019e019ee0d47067d01a441a9c0d1f036203ff9137c044102bb215d5184e062002da074ed0b048b7e0c3922e5d243e8720426319d68294a4e6057b691d344af01a050d088ce6033c035dc0d88ab0a579c3bfa57a4af460c928d474352233980ce806c1035e10cd84f70f4795da83bf90b6004014487272ad487c1ca70f808366c09088485436c838d80e401a680d3f9d1382c508434ee1c19251ffc86a646a7233980ce80d7703612aca82da0b97955801f65573692fb4360a1b090d888ce6033a019e01a7c0d4706a701a10169c048647ff22b39188c062502bb215d1126c048d42c0212982c142d38562e2b9715a787dc82d4872ad394e1f010e7a8366c0db20dff071b01c800e6804864324a3ff90b1a2b62032723318186e2b73467301a040d4c1d3b42c122df80b84044905cba12354bb885b41597a21fc0d5892960aeb090e467b834f81a8e0d5605672acbc44d285b407a3a2e5d474014ec42e2014a1125ca1d642fb0ffe4360a1b0919cc0674067b834f81a8e0d5606a702b39565e226942da02e5d16fc058042c0a1881571c12190c928ffe4bedaac7119cc0d4706ab035dc565a862015978acdc0c9c8b7f0e9da35391a9e8674033b01a081abc048d446b8b37824321b090d888674033c035380d081d6d091b08bf02db05918243219251ffc85744315216d8186e064e436121b110ce80678035701a10091a88d702e00b378324a1a980d82064e45bf9d3b8243214a50c928ffe46138abe10b5207dc5564216d41a8e86a44352a33980ce8067603408356c1a6e0d3f035602b3d0b208591465b023e811ee08bf029a22cdd129c12361ffc9cab4e5387c0439ea0d9b036c81ba80de40def072b01cd055c0062a46bba1af119cc0674035301a900b0485764224821fd2ee43ff9187407ae51d18f47832521c800e68519a0b048580422482df83f1a8b97443fa2c98816a366c0e14ab2e0a528649429a249188d3c8b48a654315932c8315e1ffc8c2702da857486730d76828707b9851b892e8324a3ff918ae9efd3187210e23250e3e4390236581b360dc70370a68582db049c8f02026bd555c1362303699d90e61058a2f8b058a4543058a454104004240a120910ae083e102f04004294a17391ffc8fff1544a15000a820542074b01da80f2207c907cb03eec1f7c87e103f202b591a7c8ce6036084bec551889e604f381eb91e8e84b6526f064947ff2a97893e43ffc54ba896e073f83aec0f1a078e03c803cb80f308f36079d84d555394143878b4371d0dca86e646cb0366c0da00e5e039201cd5204c12d8521ea9b208028b9e53f48a34020c414a51ffcaa6744f38a97c3c4ca9800f1291dc07ff27b65184e0548245109cf149b8f0f8cb218848294a19251ffc8fff14cb83fdc1ff40ea703b881dc80f3207d103e903efc1fdc2a1c46130152415ac8d3e469fa1a8119cc0674033b01a040d8206c606bd04bec53068c4f44f30279c14b60f6643d42a6d00a200c37032721960121c864a47ff88ec4537a0caf43370293854468a3707bda24b918ce04a2065d22dbc83ac3ff9187e16f8453fa2c591c0c8d9e0e21090e4294a3ff91ffe29af14fe8a7f90a2009660258012d0125c8f0746e3a1b951b2c0d9b06ed036680e4810640bf8a26ed4d940f7b47b32143813ce24281203a47a828829f88294a3ff919b40cdb053329a48294a17390c928ffe47ff890b91a7c86a05203a33980cec09e703390359c0d7406c106bd03d990f5085d8430d015600be00c4f461381939198c0400432523ff9187e1aa214de832bd19be29c1040ba1064539684d0044f0805508aa8d9b070f8b168200a3ff9187e23b7420c2366c1c3e14ec458b01498a15c3ffc109c29a814dba3b787ff230fc1ccc948b46cb0387858b41f151b360a4729d9090e429e02598096023b1125d0fff04f787a882c82469469fc20dd34f416d418cc32ea18ee76c60b9c85580b0a22c88200217390c92864e521401b051b0c8ce6033b034f80d6a0ad6524c856a82432192509ac293542890289c0a2a0e8f03b283b381e3c07ca03e803e9c1f5c048a025b013e05278296f53050549245706710288014a552daa42e469f21a810d428ce6033b033b81ace0d7a03400a50d0a620a670241211887b7c144052d8273a1df70ffe48e72219c086c06724673a33bd19cc0674033c033dc1a7c0d4706bb833e80d220d6e14aa2273c0a900ace48fe23098266618a60b9c8ffe42268a52d0a9205d8430d091b90ae418a60b9c8ffe4567215600bb08c260314a2bed248c3ff918ae8c564613042640f44a3ef1eb5052947ff2279c1eb487a24288019c51f7c1001090c85295486222b8115e0459022d01cf01d74076603b483b7c1dce0eee0201010145224847a0f52012d809f0291b42990296c14be7abe480e1a0a42a482b390ce205100f52a16a4155e1dba1d6c84b5050fa90d897da8f50360c13e139d49a454d9004f85211084f13af04014487214a5096c28f1420b020b8116c08b7024a01dd40ef028f848e7290a114cca32a1d6e8a1f0483236fd1b2c0e660804243e8294aa34d14cc12fb521401b050d848d8648e7033980ce80676069f0351c1aee0d4e035a810010b9c8ffe4c3e017610ab0061a0567218a50a940572134f2213d1f9414400b1aa2920bf026ee09a0089e100aa26ed0bf013c6474628ee0a5285ce4324a3ff9239c8867021b019c919ce86754677a90a119cc0674033b019e013ce0cf7069f0351c1aee0cfa06a7036181adc26d842a4815880bb0861a0627a309c15ce05720327290e50b0085c2089b04004200a2e794e54847a13f3a1514151c0bc6074b81f781f8c07e6040f820980a90067102d80a1f8480e0ace421509a79106c05ce516422abc0ab00d77435e233980ce806a806b38355c162e05d84f4987ba8200214a51ffc89e702990295c14b60a5f07af21e914fea8599140ea10a80ab0269e441b01068106e284f46cd81b840e60048442348239c1f0c87ba542b21a551a5e8ce6033c01a040d500d670360836381ab40b174a2d05ce44ff218c80c6a0c8e42ec218e8c24424390c948ffe436c81b940de406f40381038d80e400734126122df8170e05c40657a53b1125c8658028e024bc088a0452422486f6809cc86111413211a409088dbf46cb01c5850528ce606a3835dc4d9a15da0d0206c106c724bc824323ff93afc8c370627a35dd19cc06810687185b8487219250c948ffe4567234f91a7e86a04673019d00cec0681035301aa01ace06c106c70355c1af40b17128b2366c0db206e50381038d80e400734073b093094a9c0b7e02e2032bd125c865802228193908a48c3735a50fba527422abc1b360ace4370834f909088ce6023481a041ab69402130c0887139d04004200a1739173c8ffe539989efd12ec0977025e03cbc0f380f3e040f017782662867102d8015201bbc8d9e039889f0c480e22c84567235dd08540558067309a791ace041a041b81761184c9d860a528ffe44f3896183c541001090c852945cf219250c948ffe53aa09ce90c1c0c1e030801958193e067102d8015200f54a7890567210a8155e2777534f21fd11ace86b4435aa1ad9083208360673019d00cec0cee0e98835581aee0d8f0683036180d5422c8458b8295c164c85914319019680b6c0c8e4327212350c7492b20a528ffe469f2901d19cc09e7052b8297c0d3007b4530da366c1b3406dc037081bb81cb407304c5b04004200a14a50b9c8ffe421502abc0ab0269e43fa217610832041a041b830983a62276144f381ed14c368d9b06cd10308324a8b210d788674035201ae015dc85ea432d016d80c641bae431d0c8e8487219290ca8067102d80606d1cbc8e5f439821cc91b2c06cc06cd81b401b8e0db7038d01c080e400dc60d34012153910893a08d10836041b89fe8338816c039569ca70f80873d44ce892520802890e420a021e810f60eae03ad019c40b6097720802890e538821050082a087a043d812581d5c075a073da1149239c854806d7a1b650ce48d9606cd833981ccc0d3e0ee5840200ea085a9395726e3078703c181dfe077a03c2815200a528ffe538102b39480e89e70338a4a98200210a84d3c8836020d014a50b9c8ffe4338892a513ce145902ac08b211aee86bc4673019d00d1c06a806b381a901aae09be058b81761164c8c260867231980afc5502239c84360339233bd19cc0678067b834f81a8e0d7706b726d58567217394da23ffa0b9c8ffe42a402b390ab005d846130924515f6313e0b5207f2494f040150908b9e8487214a50c948516051701d201d9e0f1f07cb81f540fb004b6027c019c40a200a7f438021c09394e8d9606cd816c00b5206ca072301bb80efc8f9f483205fc5239c89bb4339290a13bda07b84673014c814be07c24231019f8aa94100110de93bc102f0ffe461f8762430b43ff9187e04ee42782134430f42618110e271e0a528ffe524b2279813ce053205330295c14b60a5f025b019c534242d6d163c1441336467603984152015ac8d3e4350a339819dc0672034081a0124fc986c3d5424390c94851605170a7f8487219290b640b66079781f780ff007fa400b090e4325290b91a7c8d3f435021a8519cc0674033b033b80ce40681068701a600d500d5b06b381b041b1c068606ab835e80d00264a42d902d981e5e07de03fc01fe8400a85b0124f8f0685cf219294c3025f645df817800c1c0c1e0308032b81d5c0775064f81ed10f54a61b46cd836680db806e10377039680e60263042d80927c3c2c1634493e078542422121508d226210eaba11a10c74098604db21318133e05061f1d0401451b811142fcc04650a620452837a0821d146e85da173c864a42f08178818be0630032a81d680ef0065103db297e0191c8e5e4398236581b360dc7036c897f43e0412054b8a120a0802890e42422121534d089d2121ca49f12e683c39362c24ba0b60249f1e1d090e4325297910a2c0a2e03a403b3c1e3e0f9707ada3d1914fe87004381236581b360e46037723e58200a24394b828414020a821e810f625da02292452ce55c16c0493e39ee0b9c864947ff218d40c6805d843272186816fe0c76199d099f3d7d048642510227c091a84524463816d810fe127208008486445f011808f5c100108028486448722e794ace882f04bb025dc0978075e040f010480bb805de03c421e294ad2257952c301de9090284824234822ec4946079652aea366c0e0a0e0f038a838bc0aa80abf12c6096384b2c092e44978123508d421411e2f064a437221b990d9806d0039d01cd44a9c32be0b740c6f0b310526044f8171012b48b4643201eca8487219292662a10c06ed21bb91b2c0d9b06e38840d410e892e46679b67848724cc542180dda46eda1bb91b2c06cc06cd8371c0e34070203900840d125c85c5498505b0124f877a8200a24394a8c882e045b022dc4abe85b04abd2547124f8eb78324a19291ffc87340737839d84a9c0caf432c014700b740c6f032721989186e856e0c928ffe466308cf50c9c861806138c4f8dfa090782c681520493e2532129f294e40f48253c1ded0f5e077ba72ad39ea1f01492b23ef4200a2e790a8a0a8e040f82099297416c01dee8ef6477fa3ef82432243949be0481077fa94010b320b17128b2366c0db206e50381038d80e4024c245bf01710125c892f02228123508a48449129f048642e7219251ffc86dc037081cc0090a88bb03dd211a1164c9e930497818c80c6805d84246a32390c9c861a031d1b1c8243224391f748aaf12742366c0db806de037081be41bee04844242a27d808d0848e0497811e5091a899f0523814250b80063a1675090e437281bc81bde0702071b038ec0e400e564993090e4234892781dfe848446dfa1b810dc28d9603660366c1b8e06f0037b01c580e380729073301c680e040720125e09309498a092e4293183b848721238146e77420c949fe245cba3278149c22160b7d04864487219250c948ffe42d0216890b880b87031d024b9195e892f032c012350c9c8c373601064005c38b3f877ba8fbc77b41ec547de3d3a1b34930d490104004243223688f44479840bc1205080084864241222fc26c047ae0a9405d8455b88178c4f242e8e538366c1c6c0720490d048647ff2309820a290ce449b0441820023ff9184c10ce441d85ea8200a2439487c1d8f0242269a0f1c41b291b3e8d960368039780e4c90260c928ffe51fca4738481ca1640613862c0327439780e4c8dea48d491ba19ee1106488e173a0a1c3dde48d414184883244a1ffd048642e7219251ffca44c121ea33980cfc0d3606bb8315d18ac861a061b817610d6a8d6e433b019e01a0c0d8606778474c0c9c91ce0241212050cb8150e23710ffe5224271510c24629a239c910619ce8cef433a019e01a9c0d6e48750400456b262342b5416c0dfa417390d4c0d6711f905d882e723ff90ce48ce74677a33980ce8067806a3835381adc907a080085ce456b215a90a92054a47e30ffe4c532309c0c928ffe433aa7455312c8676030c98c291f9217f8200a24390b601cab4f808729c37e81cf50ec7812111b36092e471b01c8011be8e861ffc8c574c53035dd242c8fe616b4106444ed05ce4324a3ff91a7c86a04c42233980cec0d670360835e818ae8c260613985682002473815ac856a42a481528240c205e45963ffa0ab20558207923d24d5108ec4113e0526022928f911b3606ee039208e991dbc1ba80de40def0381039580e6823a3453fa1b291b3e89c606cb01b401bb407262fe30c2f2a8d0ce6069f2397848726a884762092e451b8111408a4889e11dba366c1b9e06f2037a01c080e50073410aea6ee114fe86ca4e7aa261837b20d9605ad016c01b6c50f208028d9a037701c90083089862fe30b9e46e3a1b951b2c0d9b06ed01c9020c817f144dda261ca2b44190a2d4763c341612120802a361121d1a680831090e432528d59193c0a4e053fa28dc3b2e1b9c125d054815ad04004243214a51ffc8fff0407810200872043a043b010f009180e77073f03a380e940751075321d540eb004891188a279813ce0a66074321d05096c8de620c889e20ce205100d5108dc8298e8455444f942b8200a2439245c858903a728d51168e1cf50f808729c39568d9b037501bc81bde0e56039a08d59149c0a7f451b824b9113e183b0ff402569083084303bbd090e51a1064a8487219291ffca332119a218600c34233a455783a7d0b521cf50f80872ad1b360734073b08cf4195e94ec428e0149842ba24ba170e0a4e03200cd782e728cd40bb090ce42a493c0918a0d6787ff28628627c3ff90c440c26061388c9d0b520e9f42a402abc0b04a284159d05ce4324a72ad1b36231702ec21ad10d6a8674033b035381b0c0b06432722df8198c7f8a459a85580353233981a7c64760b74627e0a5285ce47ff212d845e6866c066d04bed0d8286c246c32144019cc0674033b0351c1a9c0d66035a813e045f08589116681d39459c17621ffe22a103a6276193b068b9a45c422e345a388bb816bc1d320a2005a9074fa2abc2fb6074e42c488b903a0c1d050e9c9aa228d3051045b309ee0e830ffe434c21a6519cc067406bb81ad00d8460b60ce204f80e55a366c205aa2ad515ea2c685cf2797d0c100bdf15bd0c26458d0ffe4917218680ab0160a0b6815d63ba83ffa3dc612160b12122e43a7243390a920d474de5233980d824bee1ffc8c2603a0a50580e9c85890447011591b5e86da46cb036781ccc07210804049d85cdc17391ffc8589091721d3945468c27062ba35dd32f6862a373e218a44330b5e0a03878bc8134221c20c478f05cd415a915ac84824240a20fc0858205e090c852942e7219251ffc85d8430c817d0135e868c4346a33980cec06c1034e01939144c0a270a69127d0d4d040046b3a35b919cc06780346034f819de09af42b526a449c9c323d44e61922191ea26f0c9104663c710b9e4325219000c8477d2173c864a431c031bc178e8c7f195f1043080105480ae904864294a359d0d6a8ce6033b034d81a0c11d3247d0529432523ff9442a8c9e111281f300fd40792076b81d300fb20fd71126a279c1ebea2180f4b222642c20892039508a370f4b04014487219291ffc851e029a829380cd20f5f461d088b517fc0c8f472f21cc10e628d9606cd836780daa06d90d5423778127e04524228221784ddc12191ffc90c1062b212351aee844c22a51cac205b058a04872501c3c5c8d9b0381038ec0e4010f545cd21280170e77423b2c3ffa394e0a4e051b8a7f90e0a1610245c058a02c481f300fd40792076b83f390fb20fd710f922ff80c94a1b34e53873d43956a1d6029a8366c191e8648436c81bd01bfe0e3b039a07af5195e8b8f432f0321c427214a20c949cab46cd81cd0195e865843d7058a0fb5064a50d9a729c39ea1cab429a8366c0db206f2037a01cd043a20caf4dd7218e843ac0c8e432f01e954278044520e50e5e4398a36581b3c0e46431f052947ff2279c1ebea15d0f4b0486435a21ad50ce806760348834181a3c048d44df011304eb484391b360d9a037c837dc0e48073010d5a1005173c854402a284b943ed485a09a2c1929394e0a7f451d032bd1ccc9eff0e6904693ca1040145cf219292e48156b108d232bd16f40a3a05cda38f91c7e872146cb01b301b3c0dce073701b6809429cff022aa4a75178e842e026a027d8190c285a1bbc1064109aa5fc53bda26ee0b9c8ffe46bba1af119cc067403530359c0d48058242ac01761184c433a17fc0c8f4643884cd1b360e3b05c79ebd822284e68294a3ff90a6411d349950c5685ff04d15191e86b4431d019d01b1e333a26c0205e1adc9370433c033bc8e7414a50a6411d3468327c6d0cec06b5268b04014222a14083088c4f86672855d23fe363a0800848646672363d0d9086c9433a019d80cf00ce703410349c0d3406880246a2358129e8506423f27b0110ac04f9423008178ddc21149130c531212f627fa0c948c8e432f016280f4a84450fa784e6872f26a8109941bb8f73c1005173c864a472f21cc51b2c0d9e037f039181ccc0dde0657a26ed09bc8a3a053fa14a109a004d13bd30b264241252f86abc18c832442358240c19292574156b0657a2de814740b9b453fa38f92aa20d96037f05288a5d864a8b9212a08294a3ff913ce078a43c424cc5146e04450ddc86ee848723ff9187e06e506f783958125c861e029309de8200a14a5173c8fff105021510151c0f9703ef03efd1f8c07e6040f83d791f7486711072a474c3f040534500f07ba8200212191ffc8eff505da366c0db806e1038a81211090a8469023881ee9418a892f0246a17083ddc86350b92216280b1207da47dba1524184c05ea42600205d112c0559160f090e4325224b908d086e6436801cd4195e8c6f02dd0b2e832521b940e680caf43dd21e91121c8ffe4ff12147016fc05c40ea3224b934a88b7a087aa6948088a058903ed26ee11f6e854904bd830980c6a17aa173c864a47ff881184060860e060f018400cac0cae02ed0327c1fee87f443da2812c0f0a86710243281cc091a892f1043a366c41021eaa121c86e506f7824b90a4c089f09e10d9a036e01b840ddc0e5a0398012113ba2048542348755d08d0863a04c314558487212883600863a0d7381ea940c28a3704972371d0dca8d9606cd836fc1cae0e5e06cd07744eabc243914fea04f049725fc01b8e86e44372a13991b2c06cc06cd8221c1b7e0dee06ff03668360c1212371a844506cd81bd0273414a523a61f82029a280787bf414a50c948fff032a019541ff487f6501d2474c3f040534500f07c08787219c430368e5e4399236580da006ca06e383718d46c3ffc4022a02c433887d28294a19291ffe0671066f83fb81fcc8caf4ea183c1d23a61f82029a23ded090c8529428c812350b841b00446b07bb918ee7ed6173c86ee0392054bc4db424390c94a00b100121458145c72a2121c864a47ff816c816cc0fee45cba38f9394a1c823efc1fa14ffca7e083ef88ef74fa7250603c1e1e020802890e4fea87f980f048ef74f80873d4125c85c4029307b28113e095a423a810611dec9aa2044384528294a474c0a6885183fc11ebd429314ec8243224390a529f01049721288091a85190e53829fd0a4c1eb2090c892f0246a170836008c770d2a27f1d23a608d60fda8253d2740889613370ef74e7a87f0c77b436786ef46a88080084014222853d108a4858a0224822780f008b07420c215640832205e0800852947ff2474c11ac053444a7a2258102e9eb242600118013ee047e421b01070157405ea42c02309856fc1219121c85294324a3ffc1e0e91d3029a27e210cc81f010fc6024b9125e048d446b0253d089207a8422286a88229412190a528fff02511f848243214a51ffe1b1c0246a14647bdc17393c0809af4fa71828823d0763cfbbc173934a805d84d8e01324f8fc7dc13ee885e43ebf05ce4d2a0176136387cee0c948fff07f3274a83a861bf40832032bd090888e60fb1a68cc18dc1922173c9d2a0f83219085e3c7d2d0c74090e4ee407d4037e81f0f4242239191c8e8d96036606e611c7404aa171f1d2a3e1f09da08a5040044d7a49fcf0ec7c443e7e07b147a727ccd37e81aa204438121509088452444f9f1685cf274a8178e86423e1f040042f807c7d09980817420c870153e5c1bf40e89a1215090888df3e2d0b9e4e95074c4178e8c6e20d10d9b036e01b8408d012160b9c9f2102ec2265cf8fc1739173e7b9a0800850645f7a10b046f43ff90d029ed2467303098a5e42439125c9dab483721658e7ec3ff9186e73f208028b9e483202f1d191e87314d19a3678081873ae3a5408e60832068cc647c366cf5ec371d0dca8d9606cd9ee98200212190b9c8ffe42a102a180ed00c37062b235dd19cc06810353012350b8416020b9c8d6702ec231dce8f413e4f60437681cbc072437d705294a8d81464f0f42439302a0466125d1059490b95408523876b814fe848448ce0702820021739097004b929ab1bf40f5a848482a4056882e723ff90d028d064673019d81aee06b53067064a437421ba51b2c06cc0380038f81cce0a7f48c30b978294a14802824291c284424390c9486e5039001cd0125c9297172f0d961cbd090e423804678cb1c34580d30099b140d1557467f219d00d1406960ca3217390ec494fe42f484fe8f511ea38f2885298f371a0a87ff213583c861e744f4387a481dae8b0f076d2309818ae86bc433a0355c0a9a7a260c6a2c9a1ffc8589076d230980a920c57435e219d01aae0b26431a87628294a3ff919b40cdb052f014c425f69e344360a11e819cc0cf6069f079e00b143b5e3cec086f15ad05ce42f41d6b8f36a366c0ddc0724039806fad13dc3afa1ffc86e5039001cd021ea8b9a42da078f01db48c2602a6816451aac93121aaf040145cf236680ddc070a039202f1d2880860602b7215780bfc0418421289ba82989e348294a23f90a6012021ffc867e467fa1a0119cc067606770359c1af406a137a705840a2c03b5d3c7a8d9b03851e2e827c1a52848727884325413e03b1e7722125c88df0831055e08311e050c910529453384bed0d8291ff2aaf0d9b039201cc0f07424390c948e464392236581b360e3e037281cd021ea8b9a42de02ddc221e24ba0c6a27fa0990205e0c92864d03aa03b982508932a23a70ce6033f0473c9bb412f812fc0817426505d882c515ca85cf2781434a0864842b722b7917f405ee178f067e11ff138d173d04004433010d440bc3ff938a88c27314d040046b724e590cf00866021a939a85cf21929190c064105e3a31b8657c12190f980ed703a6048d823115528200a2e79134c04d20d5f8bc78c0c846491b3606e10242a609cc02424390952092e4b748dc78277226fd09c4114a090c8d77435e233980ce80681034312a7862ba3159184e6e7e20aa10063b3a29fe09c429fe1efe9db708011007136d0aaf159d04280214850682c48464930e092a048d21ab684872162834a492a04c382366c1b3406e10a3da5ae41b5e9451232b155d13f70b9e437701c9029949d3e2a5f04cc17df064a42df149f8487211c0148e47de0802890e44972371d0dc88d960366036d81b76046842060479838c838f8ecc4309c65d469a43254139451dc149830760a7f45cba697432546e7c62b419251ffc864e4360a6320c21c73ac5e3c2439091c757e121c893b0250024f8ebac2e7917ac0bdb09bd0b0642c122abc5c3417391ffc861a0310843382ec412190c92864e436121b110ce80678068781a10c2dc12150dc086e143660366c1b9c07200a5184a182e002abc2c043b980ec4952b4a65906087bb21f300fd4612a121c864a4250028e825502e5e121c9ca9449d9bf587ff87a882c4045687ff2357d30a81ac22ff42e7a08028589022921551081811420c929bae431e031e8c2d432bd0cb06eba09aa26ee0c928ffe432724874a66c192537443ffa13ce3d9a1ccc9a4346cb023981b7e121209a240c615762f1e245e1af2080085ce4324a3ff90a840a8603e481f801f8e15450b010401472f21cc91b2c06d0036503718817c39190e48872646cb0366c0da00dbf03728367cd46c4bd47234141927841b0a0b9c8649434c01b041b1c05064327217d0667473ece734173927a63ffa080284184d199ca282d20f9e82d20fe7876ba16903b741194090a8dc6436801cc808ca048546dfa1b891b2c0d9e072303778df5c31b82172198a18de6c6a16fe6bf220a006050e75a2e5d1b3c071e171f06ca46cfa36580da00dda072f1c9d82002173912fc04be20790401436703778083089a713770b9e45e3a70151c8c8e47439221c9916f40d9603660366c0da00dbf071f038e80dca0d9f0242a6c1c2424469834ac2e790bb21cbb0e02a31b816f41cca0d8b0c8e8e1d042e40cc49320039b239b91cde8d9603660366c1b8e0e5b037006b4438781216121c864a464f06c890cd20668053fa1c091c0e8d9b036801b840e440485424f0b9786cd81bb80e48714639380a7f438021c091b2c0d9b07231c5283652367d1b2c06d006ed01c98df5c1005121c9bf542328127808cc093a0e46a39190e4c8d960368036bc1b7e0d9f38fd064a4e1723278389c9c6938f90401472f21cc10e648d9606cd81b400d9406d906e301061233e114a20c804014647a39790e62873246cb036780da006ca06dd0371c1bbc0dc6020c2121108e41a6c0d7f09bb8200a32180c841c5e020c21b291b2e8d960366036fc1b766e4238a48d9b036c87154090886e246e3236780da06fb6380c10060c929c501ffd06ee03981beb833aa621cc4b42e79178e8c6e0e07270e821720662499001cd91cdc8e6f46cb01b301b360dc7072d81b80205604844d3606448200a39790e648d96036801b281cb60dc6020c2121111cc04720c891c2305cf21929195e9c05473321cd10bb20d9606cd8395ca2941005173c864a4334870390bb21b8d46cd81b6408a49c110242210b8083086ca46cb0395c1cbc55fa1b8c9be3436807328200a665134f61a7406cd81211083086d9021704528200a1929195e8e664733a1cd11b2c06cc06cd836fc0e5c0d9a081586651090899c50c89048546dfa1b891b8c8d9606cf01b401c8c0dde039902e7920c819290647a26ed17f62f1e18dc0c0e0c91064a43349a8285cf219291ffc8c3f02732271d0cc050be13b413820c948b7a0657a293809c01bd21e7f18a818af090e45cf23ff9187e0b7a049f86f19285e271e1ffc8c5742bb2489035e424390c948b7a049f832bd09cc8a4e09c105510831052947ff23ffc13ce14811ecd0d9b036c81bd00e04045244e3a276853fc17a913fc86b946770d2e8243219251ffc9b9f062b235dd19cc0681036083638091a9b1c0c9d0c564d7e048c46bbc192530cc3ffa0c1049520c948720039a0443c5cbc19291b7e0719071f03978090a8b974dc78c8e823c8484865f016582df41b841cb407300242a6b4c647424390c949b694db6024b91b8e86e44373236580d9806d006df838f81cae0e5e06dd837d80e6a04854242232390a120479465f818e5195e859605c38b978487224ec3588121614fe956d0e05064a4db006ca436748c8e465f055b4d96414d4358a890e4325212a009541b56465f819843230323a1ffc8c3f0da22366c0db806e1039801215191c846842cb02e5d1c7c8d96037b01ca429f284ee187d064a47ff230fc1bde0e56039a039d809dc0caf461f0cd7848726cc51b3606e10242212a409540a7f4a240b97848721c080e400a7f42560b97832521c080e68539a121c873043992366c0da0070206e317e784872665134f60d9b0242a1278d54414a5148c6c020c948caf473326bac733c24391cbc87304399236581b3606d003650371c0e38072006e3012150908849e0d3613218200a40ac083085284218010b8c2741708667418d0aa0c1005086011e61ffc8c56466724bdc6bbc243909088dbf46cb0371c0e2207160497216300b8816860b8805a142ca8b9786cb01b301c7c0e3a26430401448721c010e02870246cb01b301b3606ca06e381cb00dc207300242a1211191c9a8a020c2237c125c84660c730449160f04854d6684848242265082d0c6b184874239c09088dbf46cb01be00df448e234da40ae090886e246cf03778998c12112528285a0988106208029abb121d04c4201f0847023284678a65411c427742e5e1b360d9a28f704014487210c011be092e424f024ec35508d9b037701c9020c826ee0c948702039001cd014fe912c172f0daf4b17236581c8c419208028b9e4d198323d191c8bd703028419134e80e46420c236581cae6a2a0800886e056b2108026c4121534d812120c0a323e119c18e60802890e4497211e508ca0dbb4ae5841888320c8f8200a2439085c08df0497224e822942e791b7e8dc646cb01b401c8c073233230b9e43652367d1b2c06d0072f01c98cc8c11c0d1a41005121c88e6346d0cd6171f090e432521215090888ce0232824b9095204aa053fa2e5d0cc216fa173c86ca46cfa36580da00e5e039304e34647c18f018ee68960b1440b60b1051a60e60199443020c8f8294a28f84ebc2439149c0a7f449d824b908e2089f02e3095a8200a24391ccc8734439aa36581b3606d006df836680dcc048542422106108e20465125d0401472f21cc50e648d9606cf01b400d940e4606ef03718083097f14423848582e7219251ffc85d84d092359d198e53320a52846e051f93a08243214a50a341019431a01404147e04fe4463848d82e72176118f692300d69048542422119808e224ba0800848647ff822bc08b00459022d024581d740edf03b8a3b9c1ddc04050244065e01dae8b5e0288019c40b9c8ffe4cc6831591aee8d7a4673019d80d3006a606ad81ac81ace0d7f0360833fc0bb085f00cdb8675c1d6c98f30cef067503b7464680a080ec74643866510b140d9b204d058a33a710e1137719450a53055c0b3913c90ce78167033881dba155c055c03b721005280e141102b621211090a8424047304188a0385044337c8484459f018242b7424393328941106cd8121521ea849e232505ce4324a3ffc0c7405f502fb066950b14199b0ccf81939170c06580583a112408aa92a04b921169875b263cc3238058a0ccd831f9166e8b7e0cca244885cd41929198c199446cd81cd021ea929723250b9e439201cc0178e8c8f45eb8c8e86cb0e4687ff265f818ae998402e723ff927e286494c440ffe82e72518c0bb08d67467303558cb3c17391ffc8d7746730359c9f8c10c420c417391ffc86710cad817611ace86b54673019d81aac0d7706c30315d18ac864948f2819390c928cb7032c8592861b98c385cf21bb80e4807300c9484190178e8c86191f05f0028803ff9322a0c5746bba35e919cc0676033e01a380d2006a203530356c19fe06a0030d064d90b60191e328110c70ec50a0e452b0505824221c591b2c36fe1db4855802c4863f530e092a045bf05c90246e11a428f70b9e4c79864781db48adf02c486494204c8d9b037701c900e600bc745cf25fc520c80bde0c9105ce42d481db90ab4059c42fb064582c1415600a902b3a0a52850d140d0529428707628398244885cbc40fc226c19251ffc86110c678518c31080c5646bba33980d3006a203530356c0d7406c103272331831c6076e42d4863a81d6c98ee0c7e0ec7856f858082ac02b39151e1893076d22b7c0b121292493a85828294a29580a58555e1bbc8d9e0e63052942868148018ee14120a5298e10763a148018ee05044286076282ad031d82ce419250ab00ace4c6da1990214c160217de859c026301db9190e08e70242236fd1b2c06f8037d027d850b41925196e065907ff2518c18ac98c50d790ce606bb984f8663064e833a0355c2c94309c32743618327410010b9c8ffe4c420625818ac8ad642b5235dd0ab20ce6040ba359c0a98176208008ace420e186487ff21b051b0c8ce6033b034f81aee06b50c2c8c5685b7048d87ff219c90cea8ce6033b035dc27d4315e0a38198a1a7c86a04c42233980cec0d670360835e8c1643ff90ce4988c0ceb0ffe461381520159c986e310905580bb1054c25a70ce6033b035dc1b0c61f60d6a867606c3154582ac056a87ff234f90d408ce6033b01b041af412fb18ad040047ff230980a920629456722bec08540576420d081782432251c226c4099233812120b9c864947ff22f9c0c320ace4996064e84df121f830d030dcc2d410011ffc8c5646bba33980ce406a6040ba213c2c14253c246c610c3274173915ac934c0ad505d8430c864e8673019d81ace06c106bd182d830d0c5685cf21929183c061013bf12fb4a6589fe835a219d01a2e069904cd850682e723ff90d828d864673019d81aee06b52331090e45cf23ff9187e05c504ab853b0137e536e0bb0861918ad040146db03768206611a218ac85ce4324a3ff9186e518609921762121c981504972371d0dcc8d960368038f80e6a0b9b45cd25ebc32542e79301e192a121c8e5e4c06919584d30bc78200a36680dc204844242a237c8294317c0c60323a121c873043992366c0da0072006e302e69095412120802919246cd81b700dc206ee03920121508d088472fe30c8e4647a2f5c31cc5f70793c10010b9c85420bed8fb68b71064e883204de8487237991bce8d9603660371c0dc00701049725110242424390db086d943660366c1bce06e10273224e8242c1440be8c2abc0a528ffe42a405d5d159c8cdb035024658b72442d5242e5056173c864a4be285ead18be06300787219c40b60102646472366c39842439173c8bbf02f001e150ce205b008132366c1b3406e102422121528f6972406d7a1b691b2c0d9e06e381c84288624ba0b7405960657a19a064741005173c858d0b7385e8d12ee077a42d810eb8487219292e5c0ef6477d81e100f0c0eff033885e19091c0445022b236bd0db086da46cb01b301b3c06f0038e039981bce0e4f070301c8414fe970b464f12e98200a24392ef00a7f4380238191b2c0d9e03650371c0db4092e422aa50b8806c19292ee016f5022aa11592e02088e0b838caf8487214a50c948ffe464f019602eaa94c304ab012b01dee845544f381b691b3c072105cd217310b520b7703c121e05161c05480bab02abcb7542ff8b1741005121c852947ff250ac125c8dc7437221b951b2c06cc06cd836bc1bb40dfe071701c4808aa84564a170531c0b18088e020c251600a508ef743c0a10b810be09e702a405cc00f048aaf0b7522ff8a91c16a4190e168a08029722440f819c40b60102d49502366c0db804684487224e8a93424390ce205b00816a4ae825408d9b053fa36680dc204844a3da12a41b5e86da46cb036781b8e0721287b0455422b250b8088a403a0c9496f80657a1380a1dc24390c948956066b024b92a3e371e121c8e66439aa36580da007000373029fd12ac24ba0c94948b08a516028487219291b5e86da46cb036781b8e0e660703053984974217820c458f0a4bc36581b5e51ee0a300a76029a96e187ff2525d184e315e2d6885a90816a55ac29ec0d9b036e01b840e240e2f0b6685b4c1dfe058c2d8f0401448724a812d72893b040f84688200a20780f10877a451b811a0950410050c9496b9077b21470146e0caf48b481900170e04554a1701685085c1062121c92a04242224ec2d5051ee0802890e4b51a16c0205a92a046cd824ec0db816a8022b21088234419290db4916946cf019848d0414a51ffc8779077b23bec0f080eb6073d01e091dfc0786077f81de80a380a3703be258ec28b0168a44f383bdd2936961f46cd81c90832424390c94966e4a458573429368caf46cd8584d1b3406ee03920223829ac8daf436c21b691b2c06cc06cf0371c0de006f6038601c381c0c092e444f91c68243224390c948ef74863043042c7e07814447011591b5e86da46cb036781b8e0e660390824b9195e84a202e2812350b9888c702da0593808008ffe461d0516525608a97207d04004294a299c25f686c146c3233980cec0cf70342834f80d6a049c49a52106822141520155e145949968ace8200a243917fc162e022aa1159285c09c6026f237691b2c06ca06e3900e8200a2e791b5e86d946cb0366c0d940e460377026ed09bc898704c302f1d134e10620802949b46cd836680ddc09bb426f21340a5cc47f822b447380a902b3e235235de121c95fc451b8526d1b360d9a0a63a36bd0db0916946cb01b3016b40dc7038d024b90b7c47be29860a7f49af23819113c0d9e2a4f15b045ad15f982c3134a8200a2439173c864a4aeba1280127c093b02e6211590cd0066a06d7a1b610db28d9603660366c0d9406f0037b039180da4072c0398026fc09e0889e020c241900c8c863942f702f782134526d14768d9b037e237e91b340d9603660371c0db052061c7c901b2aa306cc1b2f102d495d055ac1b360d9a037715c085cda50485cd424392b78192a121c864a4abe056ac195e8a4e053fa56c11c7e87214366036781bf406da051da24f822b4243917368b9a425001714abec10050c949599099885544173686610aa5a2de814fe8dc746cb036981b5e0455422b2276c28581122121c8b7705cda38f90e428d9606cf0371c0db40455422b2227c8eec1005173c8ffe461f814e019bc10084733a522d0d980977025e017781bdc072a25a50639191d155b125d1575499885544298e8b9b46d7a40f4aa5c1929195e8a4e053fa28dc22d21331298f056015b50d9b03771331873321cd51b2c06d006d7838f80dcc408e0c948a47032094e9862ba3159184c4fc611b6141a09fc883e09850dc7451da365837e420dc2614541475b41001090c8876043b89d6846d88ff871f21c851b2c0d9e06e381b68a40c24390c948b7a03308530c497428e8a77430dc32741b642936844608ad05b5197505294324a3ff90d2006c10327218700a44275a090c852948e9814d1147c0521027d01235117c13fa130e2f1e19ec0d7708eb8438820021219115e045909fd06da08ab049e0a340456822489d78200a137913768846201f0d96038c838f8950c4c28324c10010b9c8672034701a401ace05d842600205d137c4a3a090c8649428a04fa8243214a5128c47b629ac86d848d221b300b780446295504004243222bc08b023fe17348b9b42e2139d820021219115e045913f514f10801064a473301ce4a5fc50890b8848de204c91f0298f083f0905045e024e2106824142de83314366ca74419290e0407340a5e8a7f837c837dca6c432bd149e29fe121c87004703a36580da00dc7039112538246a146478b413c109dc85fc0c3d09f60a130d3a0a6914d0080314d20c930d3a46770d7b834801b04a374115508ac889e24ab06c1490b8c568a3b06c185cf21bb80e4849ea080284554a170227820c41498113e0a7f4a230455866b8caf833a0cfe828e0caf86bb8c57839a04a5c87ac261820c424390d948d9a46cb0366c0e0010f542500a7f84872192914fe84a0051d028dca54c3738250c26fc195e94a305cba19a828ae11e6121c864a4250028e825622e5e1b361b9608ca1062130c26da121c86d9037292d1844f892e8324a3ff9155e0ace469f21a8119cc06760360835e80c9c8c3718ad0e66439a21cd51b2c0d9b0368036bc1b3406e6290306740d2d040144872115508ac889e044f92998200a115508ac842e02110418867306958324a1a090d088674033c01a440d88064e4294a3ff90c3842da0a3227ea111c115a0db4927717370caf42dd0b97886485d8830d0ffe826109fe8327241749f8c19290e040720053fa19842e6413404ddc2abca21416187ff4267c4ef413445e3c1419098c26da0ae015f20c7243ca121c919246cd81b84090884aa025482e6914fe872243680e0787032367836d412a453fc12a85cd42b3923b21a82173c856c42fd0ade89dd0b9b846784a1848722e790c948ffe461f8327819ac05cc449f816f0138e84e645ed86168443845683660ddb842309b6848721b291b348d9606cd836bc0dca04564222892e8487219291b34923746cd82e1c0dca0734087aa4a5c4974100110dc4f0613de1d060d1c0690214b136626e7106425590dbf4370a37191b2c0d9b0368039181ccc072003991392838421c291c2c8d9606cd836781c8c0e66039001cc49c943ff90d20069806bf813a5140e8a06430e0236c63dc14a511ac0a3f140d061a0bb1040043390205d132c046c2741067606c312fb87932182408028b9e44bb025dc1e4c89ba45af037690ddc8dde46cb0366c1b3c0e660390043d50e624ee60b9c8be6133712fb0a690672433aa33bd19cc0676033c035dc1b0c0d6e097d919885cf2367d277086d00607018100e4c2f1e0ce81a660868205e244a2b3a08008817421c219c919cc33da093c24ba25582e6a0d948d9a491ba36581b360e5e039a04ab087ac13d813de3cfe08008529423602358102e90a84339225789ca419c90cea8ce6033b019f81a0c47ba1a4c0698027c8a06849722e1c94bc339869b433bc40bc4e2c200427bc7a3c25781ace93704673123b842d081785cf22d7817368b9a495621810181c2f1e0ce4128d102f09af420021739131e10a302ec249fc40bc10010c928fff046d023d8102e8a9702b4a16680b228b26432d05b88240a120911ae4bae0b9c8ffe4300131382432359d0d6a8ce6033b019f81a0c4d621adc1762239c903a268b06781add05ce4324a3ff9182c0c170c550461054b92ed853fa1c011c0c8d9606cf04a748a9c123523a608d7090309ee1e1f04a6166f09ee0f4b0400456b215a926948a97055b103b85e782f9c2ec4173915ac856a454b015682ec417391ffc860105ff85d882432359d0d6a8d6e4673019d80cf0067e0683033bc091a91d308e70235c47f43ff918743d6a08028b9e44bb025dc4db44bed23d234fa19cc1a06242e1a06173c864a432083218195e8bc7439a2366c39242e3c5cbc19290d948d9a46cb0366c0e6c0734248f06fa0983a321c284c2dd80b92058c167f06020bb10ce6033a01b040d7812fb18af0d9b0e6905b005af0780834801b042026193a1b7406fa023c0508848721929125c895702e282299195e8b770891054a102f05294324a3ff919b4426a19cc363a0b80253e13768d961bb5090e449721b910d9806d608a1045e056b247202414236808c242a216f40b9b42e6216a45c7c2d7895ec1001090c8ffe42c30475d218210c606bd2474c091a91ce033b033fc0d40048242b5211780ab2205e0c3c277a125c889f08ab090e436c038fc08aa89570b99045648f90af6845f88ff824321b050d888ce6033c01a140d08048d48e9822fc24e440b50ad88d9b0e15070047032381d1b2c0d9e03680371c0db4072220470b87195f0ffe42c302abc254c315a0c9486484647a32f80cd032be093812361aee8ce6035101a9815be160a0b7c1732090a919c205b06d00e4d0401448721b281b8e04184443092e85bd0caf833b06a5850f90eb86dfa365837d419292426925d05bb8caf894284008200217390c92869006b3817612132060d08fe89d682e7219251ffc8c16060b862884bf84d885bb092e86730d3e87ff2466c62bc137923780608178f0d9e0e4305bc234908ee0487219290892045546d7a1b611b2c06cc06e381ba00e180e660387015c020100af742bd2111816ee11694497232bd0b9042a608028e66439a236581b360daf06cd01159088810620c0c2f1e173485c4125d0d961ccd040042e723ff9097004b9039f0474d187410cb0d050662195f04864294a1b050d888ce6033c034d80d08048d42908534824c8534833f11cf82002431840bc27d828541b291b348d9606cd838f80e68419623d2193a0ce81b020ce81ae21ffe074c42c50ea687ff22c38184c0ffe456b2466862bc34fd0ce81a921ffc858608eba466856b43ff9187413a60c928ffe430e042652192193a0a48256a19cc35de19cc068123a711d309050401487aa366c1b3404184222011591b5e86da46cb036781ccc072121e7040042e722adc085805d84240a359d19cc19fa21c21b6610ac13a60b9c85d8484c82fb8274c1618567424b914fe91241b8f0ce6034709be889e06d8851f04ce86cd8d9a82e285cc88e9848182528534845f8205d08d4123619cc1b06102e88d7022f048d861b8ffe833a06c28240a1209117e048d42350118440bc1118497433981aee475e0ce81aba0cec0d7a07ff230e88ea420fc40bc161862b412190a52895e0257048d845f848282002219c086c205e0a688cff433b069c8340233b8350c100509ea0a7f48dfa134008308570236f09b64277213844dfc2e7909bc8bf6136d0b6e093908bf091b0b9e48d702f1d09a209b644dda26180bf009bf13bd0b9e45538131015ee8bd609bd05d846730d678291064e86730698833a0d57836d245a51b3c0b7703908b9b8217048486cd81b944974366c370c15a91af486760d4105d846130c57833b0d7a881e892e87dba22383d2424390c9486e5038101c800e6810f5449722e69095805c5053fa1984657c1ea9111c3f7e121c845646d7a1b691b2c0d9e06e381c848854100522e6882e075fa27bc21e48d9b036c845688b8227bc2292448222d8914408792366c816c44851b36073022bb090e4325236bd0db48d9606cf0371c1ccc07210497232bd0b8a2e6a21e48c8e47dba1e912276851c08a782e690e428d9e036d0456867301a380d204292121c864a4334043f0657c366c36cc2938657c1e990f4805bc08792366c87ac1005173c854402a303edd0b780b9b48660af68366070e84872192922460b9b45cd22ddc2256092e46e3a1b991b2c06d0038001cd414fe8cd6195f090e43252171409580caf453fa39991b2c1c022210243a1b361c82221c243a121c864a44f7814f80f4c8f4603d203d3c21e48d9b037281c800e6810f5449722e6916ee05c5195f06d9037281c8008a8892e44ab8b9a871f21c850e448d9606cf01b401b8e06da0703824b908a8895614ff0e66439aa36580da00daf0373043b022a41c800e68100817370b9e439201cc0178e8c8e42fc864884ab892e8200a2e7912ec074003af03c7c1e5e04f80816a26d91b361bba090c849a049b0cba8294a28f80a1a1412190e0c8e45cf239790e628d9606cf039181bbc0bc74832026984ddc15242bb4416432744288387419d00d2213a60d6a86761b0d04c213f505ce4324a3ff90ce490bc212b05ce4324a3ff90d029088467303058182e406a173c8bd602f60648829104e98294a3ff920b20c564850a29680d848d87433a033b80d220d1f207f0a4f12b504004802848682b90adf84df101684df09d684c709af83660e3f8294a17390c928ffe4314a3159182c0cdb0c9d05ce4324a3ff9182e41da0a5285ce4324a3ff90ce486754677a33980cec067806bb836181adc41ee0a5285ce4324a3ff90d028d064342233980cec067806bb81ad40d88105903272336c20ba0c56461b05d8824323ffc0fa2123609c0139a121c84b104b3892e86e3a1b951b2c0d9b072f01c9020c81922090c90610c93100817350b9e4607818145e3c1930246c12190c9289170c9d052947ff2336c0c24315e0a528ffe466d0187062b41211090a88e60467041888190ffe85cf238f90e408d9606cd81b281c8c06e1037702f1d090a8605081c09bb82a4015d50b22883a088309be09d30897102f0d961b8f05d8440ba35b90cf033be08028b9e44d382fd80830884709bd0c260ae90606137706e1020c2239824241cd02010409a08028d9a03708106108e412120db206e503900115908aa890e45cd22e6d12ae093f125d0ce61a8f0d960d950d770c530529428d0143029a414a51ffc89e709d10529429103ff90c38275e09a41062125c844e08310529451f0295809f427ea2008192a08a484ec138f1002102f0cde03380caf833aa19d81a0c1236

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20079 24174 == pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20079 24174 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 5 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 5 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 120, 136, 145, 169, 180, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 68 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b60 b68 b72 b84 b90 b96 b103 b124
