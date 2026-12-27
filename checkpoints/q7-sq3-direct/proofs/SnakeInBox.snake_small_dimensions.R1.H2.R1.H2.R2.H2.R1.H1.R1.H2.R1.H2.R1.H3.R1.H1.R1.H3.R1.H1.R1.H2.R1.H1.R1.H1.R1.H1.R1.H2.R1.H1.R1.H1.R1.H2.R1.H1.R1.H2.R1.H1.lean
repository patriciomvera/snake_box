import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 119309428007061))))) (.fork (.fork (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987412501) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424633258007) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135801968320663)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 127007486173319)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 57729259986953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 58829174317131) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 61029271330891)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353681))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397276985583665217688) (leaf 142662397308512430458470552)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538582734)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147497805479605312215908520)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))))) (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 112434676543674628493180980)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 65427854778423) (leaf 151729562424653919393988822)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641107641) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8523833403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4276487)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309287) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (.fork (leaf 4292929) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4325719) (leaf 4342103)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4325725))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4555199) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4522451)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4538847))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4588009) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4522493) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760)))))) (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 11543207980) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 11677425710) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffc571244ef015140a8c185369dda1640ae540748074b03a7c0ea20754075701d610eb2072904f381d35ae2a3a9a1ffc571244ef015140a8c18535d9534eed0b204ed704f303fec1d0e0ee703cd01f381f7407f207fb01ec50fcc851402f70c6ba91e43ff8ad444ea042bd13a949d7856d4428702a1c0a8853bb42c815bd89c9ec8db233e2bff00b341caf56a333b5c1ff60e87077381e680f9c0fba07fb557387ff95a800998051a2b7481fe41cfc0ede03cb01f240fb207ed24d70f0687ff0bff0adb8ad46676b83fec1d0e0ee703cd01f381f740ff629928785ab5001d201d2c0e9f03a881d640e5249ae0e950ffe07ff95a80ad4856bc03a403a581d3e075103aa01d590eb087590394939aca81285902b5fb3e49ad4056a4aae956a2246d93a9a33e43ff8ad4056a22b5215aa49c9ece6b17fe0b5199dae540947fd83a1c1dce079a03e703ee81fec0590aae756a02b5115a90099853d3ad3d0fff28208edf87ff955b479743ffca6161fea1ffe0c5e2ac1323309dae0afa03fc839f81dbc079603e481f280fb207ed03f703f1da6b0886e059381005a7aa05112ae6159750bd00610165c2307c17cc05f0060f0b9140e18870d4387238795a880d7e036001b081b0e0d97036681b841b9c0ddf06f381c000e0806e0037501b640dcc0e4706ff81349acc0091f55688112108f284405b5153d5024c812196c8c3ffca7aa564242a00404d0cc00722472321c911afc06c0036281b340dc206dd070701b68a6c255d7048fa3ded0b6253604292128106200a8de127f53d529ddb58a15d0e1f582ac28bde8333055860200b4f54123e846d023cb58bc09a889a7420e8263c208c1b850dc48d7e036001c180d980726ac1f0fff2afb03dedac0086e14371237191b8e8d7e036001b081b0e0daf038301c880d98072606cf01bd40dac0e0729b08247dac0c047969ea82cdd08c20b0702c20a4fd35c82a2e02d8a0b7a9ea8127451bc0a8f58802291a50241351134ed5fb46bf01c0aad054f54a6c0852425020b95988054d84abae86e14371237191b8e8d7e036001b081b0e0daf06eb01c880d9806ed06cf01b581c0e091f427c0b090166e8c7669ea8118808f28501546f0311c0c48294d0c990acf29ea81351134e84ba04b7012e452a68d7e06cb81b3547dc16e91ffe0acf29ea81af91afe86c146c321b111afc06c003610361c0d8a0d97036681b840dd807020713838bc1c5c0e4706eb8387c2026173e29dda1351134ed598027c156801ef684ba04b7012e40b9a8bce0308ab65061820500445f28fb831d22ab85d5a8c57059bade7530b40aff93fb05ba463b23ffca7aa2f7e0264013141ef685cd42e701760097006114306232bc0c8c053214f2aa8e94658448a9ea81c095d0a381e1ffc0fff07fd83a1c1dce079a03e703ee80fe407f856a335025a7b6859002cd556a87ff118c48cf887aa42cd143847eb43ff81e6cced71d2f0ffe02660614c9d40857a27528bff00b6a05b42aaf23cd915f63a5ea946c8cc057d81d201d2c0e9f03a801d440eaa0759039483a991d4e8a9f2aa4210a881bc8d27433301aa06f3a05114735553c4248014443e0cb79d4354a1aa9199e066906a3019e8a814425aa99605112a9c217a0f8355478123e8daf46bf01b845d5a8c571bcea61680d5086a94355235599d5606660667819a419ac0d3f0348819e80d1810964ff983a7913dd535aa7aa049917712de750d5086a94355235590ccc0ccf0334833581a1c0d3f035a81a440cf40686035d01a30212cb9f20ff983a7913dc54d64370a1b891b8c8dc746bf01b000d840d87036e037580e4406ed039301bd40e3206d62a74138000c748c76427c0315c18ce8c36030e027fd0c8a8529a4950401463b34f54095804b904b7010456200846c0293021f8523c847942fe027f809fc0611465716ea8200b4f5409a889a7425c812f808228c570263014190a5c1d3a0b74d3d5035f21b050d888d7e036101b140dc20e2f036c8387c123e973e024c8bb8909a889a75bcea12b00d5086aa4333019a41a1c0d3f033d01a18212c9ff3074f212e812dc05cd588022f380a4c087e148f217f0308c23e90b748ffe29ea83fec1d0e0ee703cd01f381f3c0fba07f303fd80eb087e647eb221b8153e541602888acc10bd00bd71bcea1aa10d5286aa46ab2355d0ccc0ccf0334833580cd80d27069f81ad40d22067a035d01a3019ae40de5cf9151790d7c86c14362235f80d8406c5037081b641c3e04d444d3a247d097c04990242a7fcc1efe89ee025d0173518ae098e0283214b87b75513d1afc0daf2a1f2247d0da886d5436b21b000d840d870366036781b8e544409a9063a43708269d097c0c570633a30fc0c3809ee0322a297c283423e91ffc04991612012153fe63dfe11f48ffe29ea836bc1bac091f424c812153fe605a507bfb23410dc48dc6436001b080d9806ed06cf0b090a84604794236813e00a028c57061b0c67820021005a7aa08a6023002c190822a93f430e020f809b004094413404282480144411f4ab305bcea1aa50d548ccf0334835180cf40485462bceab87ff14f54a776854402a30404d0cc84ea043912391d0e488ffb074383b9c0f340f3603e703e781f7407f207f303fd81fee075846bf01b080d8a2d4646c70369c0dc206c1038701b68a7b688df093a02c9c08f888f7697b01ea9a0f285e8186e942c048fc3ff80f0ac8db428a81660099926ba1ffe53240fb50ffe29e4b4c2c129c04a617fe01d201d2c0e9f03a8d30187ff81fe40ff40e7e076f01e580f9207d903f681d599c9ea12c4252813329ac43ff81ffe534f07f703fbc0ff087f903fd039f81cfe0ede076f81e581e5c07c903e501f640fb407ed03f701d5976544e4f509633a810998057a29aa94d6110dc051129b094e250d7c86c14362235f80d8406c506cb81b341b4e06e106f381b641c3e08f7448fa5cf8093abd620802d37746d3a1b510daa86d6572f835f80d8006c206c381c300d980d9e06e385cf809a8a956527f0401423e223dd164e5365283ca1b850dc48dc646bf01b000d840daf036603678123ea8de2768a93f87ff817a09f3e459b0fd304900593823e95d5a8c572469261680d54ceab3dcd0fff078321456769c3ffc0a1c051a051783c198efc3dee1ffc4ed5282094c2ca6485321428702a189d40cea517fe14d059dae0fe6a66b0748074b03a7c0ea20eae03ac81ca41d4cd33603a53233a46dc237e931c3ff89dae2d4647fd83a1c1dce079a079b01f381f3c0fba07fb14c940f0a851a297a07aaa3c3c63187ff03eed9dae1d4a1ffc531103a403a581d2e0e9f03a801d440ea80755075703abc0eb087590394949267c943ff89dae0f3607cf03fdca5fd4c221ffc07fe676b875a87ff14bdc0e900e96074f81d440ea8075843ac81ca67c943ff811be5263676b81ff81e6c0fbb062f515f82660287c0bdc0ffe111803dfd0a30526507ff1457da50c0fd6454f94b9908540591614704004200b4ad080ec88f755be8229808c0046402c88c374123e8daf436ca35f80d8406cd06f381b040822883e295ba2798149e4ea04547a11210af4052d043d02ab8381a8d27434a21998199e0665068b81a400cdc290f0204a27b8105e8a0e4258818b1486c3ff80f62c1a5381b0da7436a21b551afc06c00361036bc1b6e06f507ff0164461ba091f4248022f80a50528c275022a3d0af40aae0e06b3acc1a4e869460d284b510ccc0ccf1880216b80d3406b8033a01a800d5a044221d90126158e83dba1ffc09de04f3013c80f62d2661edd05ba423101888a4e81274023e2369d0da886d646d7235f80d800d870362837f80e0207120390d26b82dd21af91b0c8d7e06c381c000e200e3f06ff8f291858e8bc602faa175542ec2bda768415189f613a821ffc0748074b03a5c1d3e075003a881d480ea80755075703abc0eb0875903ad01ca40cc85249428702a180a344ea057ffa15e88c8110f2195e193218bc503e0753b48ec9cf8985344f3814500e9a85920753217b8834a3aa49dc90c7642bd02bdc1d4c8596054f9438430a6074c68d6a1218a3de5221585121af91afe8d7e03600369c1bce07080707023d9092a04940c3d85b68200a31d911ee8da7436a21b550dacae5f06bf01b000d840d8703a6a1af80de2070c0366036dc0e2806f5038501c641b8e05110b9f013519ec851fe02db347d108bc04940208a2a3d0cba737e0b748c764567849c50b52092f0547a19700c2285d8180d0b67024c229180a504a041d3d040168d514738a3ac8d7e06d301c180e18173e28f0011f10dacae8706c38371cc9dc1250a0f28dc646e3a1b081b0e06f5038501b589d6e2a3e1b4e06e1023e2adf4a0f28e9e42f40289a2cd416e918ec86be46bfa1b050d888d7e036001b080d8a0da703708379c0e100e2f03790391c1c3e047c4b9f01254092809a742db22a3d0cba0a16029aa1931131c09d602e6a2ffc308d463108c851a94215516ea8ce8247d1b5e86d946bf01b081b4e06e1036081c3808f8973ea0f3063a57c12de750d5086aa428882ab818ae06660334863b90d6a06ba02d68e7c80c8a861c18cf5174047ba369d0da886d5436b2b97c1afc06c003610361c0d7c0daf036e01c300e2c0714037a81c280e320dc70b9f0269d9ec4135208540511206f2bab51a4e9ee76f3b516242bd03a990b2c0a9f0288945946f3a44420acb06a843330349e06f539f109ea0592395f0ffe276b83fec1d0e0ee703cd01f381f7407f207f303fd8a07c0fd668242237ca1d289de02a10614d13cc04f2028a01ec51edcd0ec289f210a80fcc8596054f817b8834a43880acb50f9288a21190a26486be4360a35f80d840da7038401b6488742dbe159e5125048fa36bd1afc0d9703668369c08f8d127022204498200a20d8224c10051ffc046c024f0104516de85920209014b818ae070a5de821b08187e06d507bfa118023e4100518ec8ffe0567823dd0da886d5676fa1b000d84064d036601bb41b3c070a02dc23298089285920222220dc106c0a0607bfa25f887f085ee0fcd50f2436aa1b081b3c070a02dc224b8224c11f134848927070b2361c1b3e11260af42d4642cb50e087ff13a810af42d4642cb02a7ca1be07aa428a017ba753c133010dc509442431436587401afa0802d0a046d3a1b510daa86d646bf01b000d840d87037881c301b1e0d9e037a81c281b8e50b028618269d09a8d0b9a143040142dd217a05ee085d60269342e40822991d022f1943863b2263c098c0448424b024b8151e85b6432e85358200a16e9a14a85e817b82175809a4884f0208a11780880650e080289a7426a2213c5914104608f888f744938125408c804484557063b91b3e85ac06c3838582db410050b748ffe282c941d0123e8daf46bf0369c0dc2047c447bb41e50bd02f7042eb01349109e04114209011801efe8a262221015850aca85585e17040144d3a1351109e041d08230ffe024c8be090bd0379d435421aa90ccc0669069f819e825a89ff307bfb416d0da886d5436b21b000d840d870366036781b8e2c2409a908f7424f2f258200a1af90d828d7e036101b341b4e0708036c811f111ee891f424f01274089085b6441b306387ff01e158c62851505978133009e926861ffc0774676b874987ff13eb19dae0ffb074383b9c0f3407ce07dd01fc81fec502a03c2b18c50a2a04cc027a126b99d4085985a8d4fb3427a021b87256857a02be0b5199f9e500e435f21b051afc06c206cb81b341b4e06e106f381b6411ee891f424e82c9c08908a8f57572ae640bd01352080285ba67fe93b4908f888f74593836bd08c20d7e0208a1b84109e09a74269217a00bacbdc218ec8da7436a21b550dac8d7e036001b081b0e0daf036e037f80e4406cc037801c041b3c06f503850371c123ecfdc02db22d3c0c9885340547b3f7d0bd00b275d5d09a7426a2b0917c6c31d9159e0b67024f04289127c0afe0547ab5a008908ca7022221184587416e918ec848602d4022fc08f88da7436a21b551afc06c00361037f80e0c0701038e01bd40e1405b642d9219180cba0a8f457f014a08bfc8b0e42ec862687ff01ea90a293eba0af446405a8d0ffe232087e687ff01d201d2c0e9f03a881d501d5c075843ac81ca49f24cf8c6776a13d42e7ccea043872387d183c0c1f036101b145c8a06d903620c28a76941d2991b885150266013d480ff26ba9dda84f52750215e815ee0ea667ad2369d0da886d5436b235f80d8006c206c381af81b5e06dc038601c580d980db7038a01bd40e14071906e38c288134e84d4572f81d350a224f6242d4022fc9ec804984523014a278ac1005159f3aa20b74891f57998bcf80b6c85cd659182f38308c10059e9e30a2023e223dd9da4846106d7a10451afc084f787b06be46bfa1b051b0c86c446bf01b000d840d8703628365c0dc20dce03760377c1bce0def038001c201c5e0e0e039401b640dcc0e4706eb837fc1c3e4f310288cf26863b212180b5008bf02db211f10b648cb7057f01845812117fa18ec8acf048fb3bf1086c0886278ea14d0127d3aea18ec8a8f452313c240e9acf130326214a41d3c8b2794090c7643230a5550a5886240231012e811ec8501423684f882dd231d914ac064c42d813bfc0cbc8611430001381dabc16e9181e2f669d7305ba463b211f111ee84d4423101274093c0a8f57b6014b10c9884b802e6a303d50141d310a284eda273e2279c0e9a8ea65d389069677142c9c87110e1e164e43881d5230e086d3a1b551afc06c208512eeb82bd03a9974e30ed609ec0afb9d413b261b5d4ea082ca49ae94800401841b044885570164474fe1c0d4693a1a510d2cc1a543330333c0cd80536029c019940d0a068a03540343c0d08290f87690fff1b5d0e7f90b085b683070305a162c31d908f884950c3d05b6833c219e90ccc06690693819a00d543a8261c10aae02d70235858fc20dc443d110a2bd41668e57c3ff81ffe0ff747f7a2bec757c16e918ec8ffe07ff939f10b9005c902e502fb8192c0c9703a083a180ee20ee603cc03e5c1f6e0fdf07fba3fbd1d5e866404a704cb11c5e8d7e035f139fc0f52c37903c2249d084e4e4ac0f08cc620fcb0fff272e22a3886904e6b03fd03b7c1e5c07ca03ed01fb80eacce4f5eb12b2e10944094792030ffe04a701298887c8748074b03a7c0ea2075403ac21d640e520ea642cc0145646f530849c804e4f6723139299c9c06642729139459ca01d4a9ca03a5e8e32c6eb9c8748d59c930401440f0207c8ec41cca1ffd391e1ffe0f2e979b0f36978905ba45cb02e5e3b1d2e9c0f2047620f49040142dd23ff81ffe04cc26b9a15200b980739073b01d981d9e078e07c301f101f5e07d803ed21f701f768fbf03f00205c081a05c605c781d490cc84d7626bba21b81f4ecded42f402f9c9bf885110c11138619bfd18469c248a4f0a0531831117c059a9c154dff05678247d1b5e8d7e06cb81b340888225e12dc0442044ba5f9d0d9c85a9036001bb40e380625140d046d3e5d460c42cd070383eac1ee9144c4df1044b21b351afc0daf048fb18310b34459b0fab04992308a86340b341f569af8859a059b01f55153e4dc903dd22898187e109c063b2309d184c902502fe0301c134e84d4425f012b021228d7e0391137340f5a84e1027001804112e864c46cfa19717144291c740a1e0324842d1ba6dd84270184e8c2648128269d21241028063b236fc0e440997460b02758d88d3648184e8c2648128269d09a884c504b70f1ec9b4647e94848a11b40a620d7e102b836bc0db806ee038b0b8b07266050c4db2ab318294022f89b2e0a8f437a21bd50d8006c2037681b540a00850a08f30a160284811e50a00b3fa0da90acf038c21c650e348e36436001b081b0e06c50366037180dec06d004d3a1351112e896e0222212180a50183f450b0a8fa590118308fd2091f493b0c27a6110efe828701468935c3bfa08028ffe07ff93539103c043803952395c1cbe0e6e039d01cf81cfe874203a223a3c76ba86640366a36790da08d7e036101b140e180dc6071b05cf8184e873c66a8a14380a3448520e5b3b9a6631021b8396c3ff8987e4c4f664201d200e920e96074b83a7c0ea0075103aa01d541d5c075843ac81d680e520ea6664393221995030a22694a17a02e7c870c438731cb01afc06c206d381b64812a859a0753a2a7e632410050b74ccdf2685238bd0e328d7e0361036980e1806d506e301735332209a7426a2132452a684b9020e825bc1d3c847c423ca1d35143c0a4702cd03a9d11bcba055f050c274613333ad1afc06cd03708379c0e100e2704d3aee690e1a870e436001b080de406d9072390bd58f8eba7025940305c5b284b230547a2db9127c091f429aa2858f4241c180e183a731e6b8ee690dc48dc6436001b088e580714037abc2a82dd21710995a8d7e038601c580e444cd623964cc28200a1c610e328e36436001b080d8a06d2036a837180da009a7426a225d8097404114427823dd08f29f0d34ff0c7645678309d184cba73217aaee6917fe286c0306216680dc48dc6465b819700d8006c205b721c140dea479e16af05ba4370838bc09a885d8184f05ba463b21af91afe86c14362235f80d8006c203628379c0e100e270717838381c5c0e47070f85cf876e83efd0613a309950d83c2a42e201831196e065c05b722a3d125e7cca98c41d2a0a1c051a2429074a82dd231d91ffc4c5e45cb818500c92064a03a301dd81dde079c03e803ef80fe807fc02e282e38191c064803ff331851f9ecc6207872146810dc059a03f622a7c98c685e80288c59a8567c75c846fca80a5f203c3995003f3e8f66cba703f1039dc1e3e07c503b403f381f4c076907e301f180f20392b26110eff87ff81fe40ff40e7e076f03b7c0f2c0f2e03e481f280fb207ed03f701d5972564c221e0d0fff0809b21b80e448e4746bf01b080d9a06c1261903b7c1e5c370d0ead0ffe033203fec1d0e0ee703ba01e681e6c07ce07cf03ee80fe40fe603ac2e4ac0f0a85159343040147ff0164097a2cbdd660aa10400e600f3643cf03a5d0cc92f7a1ffc4c0a03ff01d100ee80f9e07dd83f980eb0b92b02ca8785833212ff51cec0ecf03e201f600fc0075247d3b2ffc0b283bfa0a34086e97674bec4246812380e548e8f1daea1b351b3e86d046bf0361c0d8a070c0391038581c6c173e85eb4080463b32f790c92064a077792f900b2a3c3a0a34086e23088918421b84432123f4ba7975b0fff03fd039fc1dbe0f2e03e501f680fdc07565c9583c190b2884b21ffe4bbe25e61235487c83d3e9788866425e3a39d897821d4a8ec4074c43994bc087ff01ff81f7718da8dd6476207abcbb28200a3ff81ffe0410039803cb91e6c879e074ba1990974e1e4296412c7e97264762075f92b500b2a1dea0f8c0fc603b481e40725605951dff08fa431d32df50908051c028f028f80e6a0762076383c5c0f1a07c207c783e581f3e4b935c9592e490b303bea8ec41e8672560efa428a91ed893068a2f1de022ab808d20c5720d0a2bfc0d208691578881998199e286f069381aa46f3b072a080085b965a421528152e0b86039c01d941d9c0f1e07c381f581f5c040405bf12d25099839f6428a816608f6c4983451781ee596a68466052f0128018ae05ae2472a351d0d4886a54334833580cd80cfb034001a48855404c40a110469062b82c790d448d4643330333c0cea06791e261050a3b10f468200223e99666880f022601138113c048203ae83b180ed8077003ba92cd172560eb642cc01454155c0c57759547621d7d040142dd32c69129e095604ab839780f28079903ce82c9e592c31d90c8c060a61b14b1e200f8788863b22b3c0ca8301a090d1dc68c18502a9636851a04372d4ea54007798200223e995c08406021d021dc120e0e56039b039ec0e8007452570a133073e88598028a92bb5145e4af558360a16991f406be4360a1b111afc06c20362838bc1c8e0e1f0613a30990bf80c0714363bb696b48ef5c21380c274613217f0180e2fc4776d370a243f82bd8112c842a183603099180e239a45570de7524562b9e8ec41cc694fe476203d403c3c0f4c0f4e03d103afc95a28590256a0165233e49a884e628a260f414a81446f92a10958c850e053f815040a3030735398a1240f82d2aa97e6ecab1493a210c80d7c8d7f4360a1b111afc06c0036101b141c5e0725037d037ec0db206fc07238387c83e4bad09532909302cd042481b5e43f04c6d4a98175a042709532859a254d92a70302e0c2746132f5b12a0e8d7e039116f3a288c55583872a31d472d1831338c49d10d7c8d7f4360a35f80d8006c206f381c201c4e0e2f070701b6427a8c3fc4243031d93dc485b24295121297d70c13c24e912a68cf8851590a5040042dca1330948a84a80254812a80ebc078c079391ed86e7048fa03c4b296894d4370a1d3e8dc516bfc49ed184d0a2f078b2291c112ca85a435f21b050d888d7e036101b141c5e0e47070f8309d949a309a0d9a86d0643fa35f80d8a0a2f038601c881c6c0f164613a3099148e05fc06038a1b00f1489df0297026dd2af413a2164e4a3c2519a1d900f9025f0077db23250a1d26ca0b3c076e03f80b52574fa850e028d028bc90921e0a11f4863a650922cfc0b42076d07ef03f9c73e2b92b028a91ed815ec4a14247d12880943e8c071b898c26821547d09a260dfed0ab00572434d234d90ccc0ccf069381aa46f3ab54e0bd047df2e7d49c51c958dce091f449ef4287028bc91a80786078383bd90ef88a47057b018e9155c0c571756a61686f3aba05035421aa91aac86660334833580d6a06ba069f0e7c80afc0c6742c6218759fccdc2890ff26be93a21a5e42dd2a16910cc06be46bfa1b050d888d7e036001b080d8a06e106f38389c0dc00e47070f8f0a950d805c402ec026997416899742431272a4bf41c191c1c8d7e03600379c8f8e8d7f50b5091f429886979086a0866743f0401444f811400ee449b4075ba146810dc109c023ca369d0dac8d7e06c381c301b8e173e784508df028ac87c9b85121fc8fd83ac9930349ac646d07e587ff9269c93428edf6470876987ff03ffc0e548e7f43a23235039e43ffc933ac8e107f7474d909623ff893228a8e0809a19900e448ff603ac235f88f282d4621230ffe24c703eee47fc3e9c0f8c0fc624c4ab51875341e400fc80ea644a711ed892c2370a243f8225960d835fe91df05ba463b2d7f86e288c2664718225950b48866035f235fd0d888d7e036001b141bbe0de70713838381c5c0e1f1e152a1b00b88060c5d05a1970090c1c0b151f0a2f07bb211a418ae495403d7323e90bd02fa11dd61247c9224afaa72210400647e0291c92783b331cae815f892848456022a0102577c0855c033302c790cea0d4651e639109e10a11c90c3a0c3e033aa1999df8c16e51ffc491f649a0e71c7842b990461f3986820023ff808ac04541cca2ef8108400666033a8357c78788c3e027d02f79141e869143492333c0cd8069d0352b97b97d0860a8922486b54333019e00d38390a02bf011c5163c845602ae3994847d2c7b50c6a8d765e22229ec0cd805ae0238a33d9c4d41aa10d548666033481ad40d7428da2bdb091f5472070e83ac225385a8d1ece115e0c3f91f13bd75f7ea85a82002291c78cebc6f5dd3a128472f484021cf339d7942d210d410cc06be46bfafbf41afc06c0071383839ee7416b8119c16361c8eb5fc5ef50ffe246f03fda3a6d23501d5cf31a86f21d3286f2bffe1ffc0fff07fba3fbd91a83abe1fff218a129c0afb91930fff07f7379d826a31e584d3c28bc8efc3a7a1ffe0fee457d8eae82dca18e91ffc0fff243e22dfc17dc05f803a101dc80f3207cc03ee01fc01fec87fc07f723ab909ec0664243ea16608f6c48a3451781ef908d20c570557122988f6eb95d054f815f8807a2c7a50deb99f4457af119d3e8dc2890fe403e1fd3907290bd037144613222590b74a85a435f235fd0d8286c45f7e835f80d8006c203628e1150dc20de70713838381c8e0e1f02340f0a950d805d803db22699088c04be743d06cd5d919acfa1bc87a887ff03ffc90b885460809a1c891c8e8d7e036101b340d82486a43ed219907ddc3ff81ffe07fe433207fa87ff921850cc80e7f076f83cb80eacb70d21bc8f4f87ff01d100ee80f362319075887ff03ffc90a407fe07dd83fdc0ff087586318a13d23d9d213c86f20f56798f04f502cc120d5145e484947dfbcc682dca18e98fe08614030a81858185e0eee03ce81fd41ff407c05c5a0e30015ec4836442b8dc610bd0e7aa7242ed3a90580749074b81d480eaa0eaf03ac81d688fdeec1690548fbf8fe1481c42f412074904a879d8fdd4823477747eea410a18523f74dce12658b86d5d918e2f874747ee8200b2025081c081e024703a181d1e3b5d5d82a1b351b3c86d04215035f80d8406c50386037181c6cf08a1ffe480143b701e540fdc87f103fb0e9f56a4d1fc48ffc8eee8fe1040142dd31fd912ac095703ce8eb690854b53a0b748c765b8a22fd871b8ec160c283ada5ccb0eb697548a1be4c748de74fe53ae785678247d1b5e8d7e06cb81b340dc20897426a213842224c1b00e18870d43872c3741afc06c0036101b340e100e270717838380db24277112f286f4332a335d0ccc066c0693834fc0d6a0d57710b05ba463b21b841c4e04d45dcd217600e1a870e436001b081c1c0e471e152180409c05baa7f4f037a6e703b651dba370d87ff03fec1d0e0744077381dd00f340f3603e703e781f7407f207f303fd80eb0c63642660e4ac0f0ac79342c8479d84978a8f828a91e5d75b4a86f466bae66214ec3ff83f3412e80972a54e1ffd1a721ffc07e6428a816608f0c0b6f4384238591afc0d87035f0367db86c3ffa3c2c16b23c1c28bc8efc3dfe75b4842a1437a6761157f0a760b302fc95bcea1aa10d548d574333019a40cd80675033d0335c50dee4420b74c74b45cb02e5c0c28074603bb01e700fa00fbe03fa01ff00eb4c76007abb0de48bfb11628c220f0e42ca91d347e7c42451afc06be0378837d81bf40716056704270112c86ce4360040a0204a071433d905152396bada87ff11c5c0e900e96074b83a7c0ea2075203aa03ab80eb08759039491c658e5805b845b7a99c0093c0ea6459391cc5614408f757c1217a138141d290a2a0ea65d732e6597dcc1c210e148e1646bf01b081b0e06be0386037180e34173e0613aee69085430a203a523a990a2a059875cd074c61bcc633a35882dbd0e1087094385238591c2e8d7e036001b081b0e06c5035f037e80e2c07220366037181b3e071a06f711b8c8dd646ed446f918c586f2051503c401cc41eac07a8075f01e841e1e0f4603d221660760a842a1437ae6657c1519ec48c319f20a90073903b301e381f0c0faf03ee03efe322410050b748ffe230891b0d0a90054c02a681ce40ecc078e07c303ebc0fb80fbb47df8205c171e0efe6195814548c7e0a8f63628225d57320fa7426a216600bd0bee608543cda1f4f040142dd2dc35129e095604ab839780eba078d078f01e500f32079d03bca13490a2a042a1e6d079087ff11a4c1ff60e87077381e681e6c07ce07dd03eec0fe40ff6231b318c072560fd643c2a16480a2a469a044b210a875b41f9a0d9a8d9f46bf0361c0dec0e16230785b8a32c119bc8cf62676233e30de40a2a073107ab01ea01d7c07a1078783d180f4c0595233f04378376685e817dc87a482150eb683d2511603bd4253c0f1a0f1e03ca01e640f10c379028a01de58c20842a1e4887908200a16e98c22465b44a78255812ae0e5e03ae81e341e3c079403cc81e740ef2851502ca8b53908543ada0f213a7d02dc299c1c7d415200e72076603c703e181f5e07dc07df919118c220efe428a816548c8c10de0dd9a17a05f723e9e08543ada1f4f0f47428a03e9d15ec0b2787470c7645678a38c14cc064c422521830088886010c250ffe03d5318c48b5911626e1a0ffe8c250c76449f016c0093c461a032622d3c0b7087084384a38591c2e8d7e03600361c0d8a06dc03660367c1bdc089656b43ece87ff0391d21bc86c2184601b040f0aa85a21bc87aa8437086c0d0b431d92144893e4cc51760630221b558ae006c2037a81c28810c16e23484847c470b2249c1b0e0d9f112f08bf0b0d05ba463b23ff88b588614030c018640c92064a03a303a3c0eec0eef03ce01f401f7c07f403fe01714171c0c8e03ff21d698878866422d7917158bc0a46124fb246105b7a145078fe45c7493a21af90d828d7e03610365c0d9a0de70388038bc1c7e06d9031c0247d0bec3ece449f0309d151e84e2089510dc11249a16856781fb18b742461217ca16e11afc0b57435f01c1524e855f248c205b845a3824b80a2845b2133bb0e2493a414600f8285ee48b5059002cd06f683f643ff88b3284380246812381cae0e5f073701ce80e7c074203a223a380cc840c342f41110039e42a7c888470361ffc45924809a19900ee80758584b10dea2c51161d0ec8090f03a82145078fe25a94c75076e03aaa91856a4c3ff88ad2074803a483a581d3e075103aa03ab80eb0875903949111221e4c3810cca8668466ba19980cd2066c035a81ae81aaec6d61b4e86d546bf01b081b5e072203853e79a232110f1894644a92258b054d89c04514222d216400b344550428c0711c2138455543872a31c0d8406d94c6d43f00aec298d91b5ec5180db14540028a0f8f478fe28ac448fa42701afc06d8436ca389c0d8006c2070701c383dc45762080285ba42430522c518e43f042a0828b808ea08ef0f86a1b350d9c86d046bf01b000d8a06be0364036bc1b7e06f9038301c881b1e0714071b109dc2fce85a90a042c35d682a0c1602e6a1578099405d602ea810795dbc35f80d800e2707071ee2a276114450b3511660b748c766276a12180a540442044ba1b350d9c8d9f4368235f80d800d87036281c300e440e4f06db8373c0dec0e36146181849174e060102e6a1931178c44f20bce95d78287029fc51cc957e0c9f065e9e402671828c09a89149e1c47084e01668281488be02210a31c2fce8b662bb1148b084e0424c0a283e3d1473216682814c4ba226102db987e08acf02a0828b808ea08ef044b25f9d0d9a8d9e4220035f80d840df606fd01c44159c22e945771a068497016a4112e94084367218280d80071461af0acf044b214a80d9a8d7e06fb037e8767a8ace767f0ffe074383b9c0f3407ce07dd01fc81fed129e166c0a37886b051402f702c9c853a895a1ffc042a021a010c824e886be46bfa1b051b0c86c446bf01b000d840d8703628379c0e100e27071781c940df40dfb070701b640df80e4706ff8387c15fc447e03cd01f381f7407f207fb017b8164ec28e82a6907c0b03017a027a88514223aa121878ff0ff218ec891f4f71216c90a540646032e82a3d0a300478023b09cc54af20f1707c722c9c153e80ce1ffc044c072b01d781d8e0ece03b681dc80ee88eee806f26a2028a26e787ff01de00f0a8782077d83bf81e1c077e03c303be81d6c0f0703c081cb41d6e074a43960199088788afb20a9a17a2220416e5870c18ea0a280b275f7504a604a7074a877fb10e075346908449223de1ffc2d46221887e69230843704c6ca6e10b710664078f910b00f8a0fcf80231ee4059b039dc0f8a07e407e703e981f9e05141fa4a17a087f492744219011e011dc06be46bfa1b050d888d7e036001b080d8a06cd06db0379c0e0807080713838bc0e4a06fa06fd838381c5c06d9037e0391c1c3e107c09d322d9887f88486213b87b890a541262123e893e61193e3d21fa940a861f812b44ac41336092028c721f82146049663dda0b748c76484e042451afc070618e6057610b648cb7030922e9cbcf43ff81ffe0fee03fc21fe40ff40e7e073f83b781dbe079603e481f280fb207da03f681fb80eac8f06425290eed0a88101343912391d1afc06c2028a01b341b4e06c1093a03f1d0bdc43c042c830c2823e22c9c55a228bc42bd2ead87ff90e750af40fc742f701450164ebd92617c85ae8759063a44470b4e00aeaa90d430343a28200222385a702f031486af1cc08128bfb021f09be82f72f648322a169148cc35f80d9a0da756e93d6242f40f4a88718842a1f1e90e3d0920439121bd2146030f8adf61ffe0590871d3c7f4ce30fc75d52290f87ff83f1d164ec1da51101afa09e2c65642a6c4fe1a4e86954333033580d5006b806b70e7c863da86364f968187972843ffde8743ffc11be0a2721a2a2a380a8a436007f701fe40ff40e7e076f01e581e5c07c903e501f640fb407ed03f710d847ac485e821a48fc787ffc31f87ff025380e900e96074b83a7c0ea0075103a901d500eaa0eae075781d610eb2075a039490d311d4c885f85ad415342f403a9910bf05961ffe072a44a70e7f8200223e91ffc0fff219421018101c0906048381ca51cbc0736039c839ec1cfc874003a083a1d0e8c04f6033202bec81ec85e821952217c73bc2d7c577c39dd0b30c1da1ffe431c07f701fe41dbc079603e481f640fdb01b20af40fc7442fc2c4a188a16780ed80f2707c783eb80fe007f521892217c7e34f3687e350c250a90076603c703e181f5e07dc07dfc06ca180a14701d8c078c07c381f200f9807d180d942f344a781d740f1a0f1e03ca01e640f3b01b2159e0704038402d5c2dc4309d803a309a1ffc42de422601d781d8e0ece03b681dc81dcc0774477703bbc0e928664057d813d882a685e802ca8ea907a6d012285a80748074b03a7c0ea20754075701d66036415e885883a9a1ffc42c342bd0b5195ff80afb042f83fec1dce079a03e703ee81fed0b120a3206220c7109af09c9059480770ffe215b219901ff60ee703cd01f381f7407f207fb03ff80fcc885f79674225078f816548532c2ab430a01dd80fa00fbe03fa01ff2045c1da2153c14c0119c088e093907e207d30f4d90f8a0ffe03f321f901f9c429a42f43aa487ff03fec1fecea9209ed0a161ffc428042f410a4909ec0ffb0773c28e87ff10a1073d4428a03e703ee80fe40ff67b5b428543e803ef80fe807fc7b5b07e582a70ffe03b883b9d0eed054e0ed00fa607e7109940f8a07e203f2108d180d709d2123e8442049738468200223e96142423357d40239911ceb0d9023301414082c04854268219e114f4be8a0800840203f101f140fc80400612822618108c406b0473219d519de8666033601ae01ade39f218f6a18d90c50efde849a406b2125c24a82788cfb611ad015ccb44ee1008d03da94473229e80cea86764677233bd0ccc0ccf066b019b00d700cfe0683835bc2bda899e431b230dc25b413c5a07cf4d4200410010b72b0a117d40267d133c88e7453d01058081286655113a19980ba47cce1ffc085f2108a279809e404f607fd83b9c0f3407ce07dd01fc81fec07b147b72165079b030c917cd8c33dfd0410010b728ffe20fd212a00952075c078b83c980f30079a43ce1054d0bd0099e4340a341d0ccc0cd6033c033b8721405947265416460fba3efa095416e50c74c1e8430a018540c2c0c2f0320019040c84077507fd1054d0bd00594769d063a60ef22fb8190c0c8703b801ff082a685e802ca40c58200223e98388844d0227012040904077103bb0201c82a685e802ca011c90cea8cef4333019b00d700d6f83930af6645315e71d90ae7c80ab23bf70c6d41af42f40ea090d5086aa46aba19980cd2066c033a819e819ae0594047d2a2788362847e047f01285d8344cc020b301d611f4863a60b7212100a3c0a3e02ca1063883208551834904f1635d419f433301a4008d20c57141d0400433a81a041a4e06b50563b065009a084161a7a22c5c239414f014f408e6458b8635820030574204c10010804046802ad105f9153e0550057b0b89c50e2907f4693a18a80ccc069c0351290182dca7a313e3a1f160693a1a550ccc0cd60677065a514f6053c031b2267d09a085d280b708fa431d30595167e05a002d08120018fc05947e13059475b30ffe07fd83b9c0f9c0fba03f903fda0ae42bd946b4165082ae8666033a8a279e43419940d503a821fd3a1318200216e5825440f64254012a40e5c0e5f03ae01d781d2c894e078fa14508284859002ca4133a09a304fc82641de27e48059a03c4a1e4509e20af60557017b8153e04cd4f6d8561a099100383bc4217c15ec05ee04cf21a110cd80aae034b05648200216e50a92054a054b01ce00e74076503e101f581f6c075144a703e990a2805ee208b903dd0b31042e0b20410b03bf216680fa89c0d4693a1a550ccc0cd6035c035b8f9cc23e910be0ac74693a1a510d2a8af603330333c19ac0678034d034bc19dc390a19458239d090a84910249056d9398877e8200223e981b48405021c02418120e0729472b01d000e8a094e073bb038c0a2840e442ca1037c4e621cb20b200514206e81cb110bef24215ecd66e7e480e664278be33831d3030d0c800641032103a380eea0eee031e01d65129c0fce60652164073d40514485d40c445138217c0b2839ea057b3fa9a0070786a03a81d200e920e9f03aa03ab80e540514204881d35795e3f1f205a225180948247e815a85900753272bd0b34074a442fbae89381016e116de8b47205201d290b2a0ea6442fbb77a0401026d0b500ea6448faf1fc093c08f75d38c0968753a3a9974e24093204aa10a9851cc3743484247e0a30245a1d3d04f18103040142dd22b3c175e041a0aab3d36466baea910cd80d5776c10c764243016a4125e121261a7407e45938ea682cc0ea6a03e2e9c47534c35580f232391d4d04a603a52217c7534146023e425388064401a422603b1c0eda0772201ba289c7af501220b728a7b029e0e429773e8678433d219980cd20681035a81aa809a0899f431aa1749880c10010b728665035433e482dca18e90cea8cef4333019b00d5006b806b78e7c851b431ed431b21915189e5f320b2a04691dc20ed807b52afa85d6b0ffe069701ac417fc15c20854225a0d44bb951a8d3b841fd382ab8750415921d6ec0341ffca66182c81007c3b4c395c1cdc073e03a10ed750d9a8d9f4368235f81b0e06c50391038581c6c0c274613300750b20073c457b017b97b2c31d90b70925916df3ff842c810055144e05947e9308fa6008212041d6c85144e63400e028a3fd3847d2fc907e6e26a2028a09c684e62a6e7423f023fc0f588f6f4215049d1514686be4340a35f80ccc0708033c13c88289273182dca18e97f843fd0028a0fd257fa6bf241fea22fbc0bf005f9064381ec14e628af60278816680fd485ee054f82ab8381a8d27434a21a590ccc0ccf0336019941a5e06841487815b9133e843e64c93f457e6b0efa078381e05f7ac23e90902048203b421dc01d6c8af6028a09cc50b34076a42f702a7c155c68c6080088fa42dca289c7e92885f1fd7a1134089c0770023922bd80cea8cee4333033580d5006951d4128cf831d2fe7d190c0c87057b017b8155c05644693a1a550ccc0cd60332819e019dc390a7b1708fa431d2fcd50908047e047f818f818fe0af61fa52136072ee3bd75f7e8fc7c0bdc28d618702349d0d288695434b21998199e0cd60336033980d34069c0354035980ce40d2f06a701ac819dc06841778810010b728ffe07ff82ab87ecc0b4e02bf0fd450aa0055105c3a2ff80812887f18f5a261815bc85715aa104004200a16e51ffc0a9f1fa8a2d1c16dc85ac0225210600822883e0204a223c115c05754473a30390a7805de133f044a42dca3ff810f417cb45ff21745d6dcedd43d641f140ed007e203f23ef5877d2fc900f5884f103e2afcec4e3426a21878210a9373c16680bdc0f8e58d71c0e9dba049d1da8423e90c74bef5459f02cfc0b4208fe0240031ec18fc3f2103c0a9cc50b2007e242f70fc8977aebefd24e93e3e1ebd3f1a42ca07e28384238591afc0d87038d3cd787ff0fbed09b007e2457b0bf7d750485ed0354219980ce20d2e035882ff80ad88ade42a8887f857b0bf7d750486a84354a355d0ccc0ccf03360349c1a8c0cd77def06be5d97bdfd87af213c40fc485ee66cf040058f3b7fd9f30a38bd0e308719438d238d91afc06c003610361c0d8a06be06d781b940dd20dd6038601c780d9806d206df0373c0dda07050393038180e4006f6070b01b407cfa88df1f5e816e116de909c42150fb2c7658840145678121983ace81d090c3ec4485122d3c0b280b260fc304861ed804289169e3b8403f0aed81dc8c10050b748590044b210a87ae6ba0742430f6c07d3e059c5dc20ed807b5284f007b3a2998089484180208ac1a5109c0b660851213b90c020a560304832b9188c17360b323e9645b304289127c0601052b02a3d18dc32ba08028c76456782db916ae8646032b01950194c3e8a420c01064273416e9118c3069453f829980a620c6f44d7813e00c5c89c75320017104bd44271085412741f3a0eff863b216e116de8b5f05af1068857b0f9880b708b6f5d9621005090c10a2422522d3c155c041803c0210450b22083e183b22f59f02c1641e484309d184cbe3c5398a16400b343e4d493a210d00d7c8d7f5dba0f7f41afc06c003840389c1c1c3dca0f7113d4847d2ed407c7a3d6c42480f41c0fc2be400242a19e93e7e866903553b6082d70605cbc4c13c5897c1219e4d4f7407bea84861f190ef5c1dec8eff427882c9c0bdcc8e608543dff1f0f8f89d0e108d7e038601c8850d80eff4593b4468200a31d90b708b6f432a042891afc06cd7bef040142dd231d972ee3cd74300818007bfa0d7e038403bfd16de8af6065b82ab80c98844a4723a10600d8404114387020f80b9a85da05938100160ecba8242f68355d7542a4360b203c901dff06c1436221b080d8a0e47070fbca6822521061e514f7ad76a08c171d380f70d1dee8ef642c803bfd09e0f75a7baa3de4477faf6b01dec84f11ef1bdd69eea04018200af7210e128e1643600361c0df00701038a0367c0b2c30c11edb878082f7312f82c83dd19e3ea247d0814f2ca7a0e3bfe7af8842a7b933dca048fa7b8873de112a090cf28a0b2af6c618ec85b845b7a1950196ec34e08028c765db28edb40c1405b845b7a195016be044a420c024b9e25c16a061f6840a12b901129124e162679b2f6be79b0ecae7b503daa5dc23b609cbb8f2bdd03cee107548f67a0b748c764278813c00f5c8f67430081800182c060974d105b95ec50e4287b1686754677233bd0ccc0cd6033601ae01a0e0d6f1cf90267d63da95e7031b22efddfbcee30200416e50cf08cf64333019b00d0206b506bb0267d63da95ed5cf902efc2e1a18da77ae3d745e9b2335d0cd80d5702ca8ed81d524165479b207ae42788ee107ad2bb6019f6a89e8200af1f50814f17676c008fa59f68d03d095c30d910d504d087ff03ffc1fdc0fef03fc21fe41cfc0e7f076f03b7c0f2c07c903ec81fb40eacbd314543812940944094707832247d1b5e86d9436d2f2bc1afc06c2036283d7d0dc20e2f036081c380e4805150613a309950d807b544ef8f4c81e9ebd341f8f393108013aa4081305ee02cc3c81942d3b9a87ff8f339090c04901e93af4a80a2a3c1a1ffe392b028a0f4f87ff8f3701e0cb92b07a7af40077ae0f5f47e3a3ffc7a16a90f4332a19a119ae86660334819b00d5806b5035d0355c75043d0c1e868a15c7bdc1460e2e416418ec4f4190a301c5c42c8017b97dd43ffc1ef6bd0142c8017b942bc17b947d43ffc08540432093a210d0516a06be4360a36191f8e8d7e03610361c0d9a06de03760389c1c5e0e4706eb8309d794c05fc07afac30476a404f10225221e8092c09271e4183ded50f6a87a5da98d0e9e6a884b10b28eb6a5f74bb847505070c03913ca690962a1bd19ae866c06ab816606f3aea921ffe3cbd07a7ae4ac1e0c851510962166075b4a86f4332a335d0ccc066c035a8355c6f3aba3a08028fff1e4ca10287942842a0219014501e0c8fc742ca3ae886d7af2bc1afcf28a1b5e86d9436d235f80d8406c5071781c380e480c275dce0c26828c8188831cc2b3ddaac3ffc78ba8499028a0f2281ffe0f065e3faeb4828a03ffc791a0f065e3f8f23908540fc7459382bd80bdc8e6a5d68f1f61ffe3c7d424c8f22110be3f1e1ffe0fc742ca0ec407504beae0a04bc7c140d085f6599050e053f81505839cc44c48fc145827c416e918ecb0c1432902eb80e2a86254361071d8200216e512bc04ae287b04004457830fc78cebba75cbd2e75d107ee652148e3ba75ceba1198119e3be65e0b219980a08068d73250acf048fa36bd0db286da46bf01b080d8a0d970366838bc0e1c0724044ba309d184cbb9c0889390a5f5f0c765869a193176ca3b6843912ecbdd3841ae50d748ccf0334835180d3c057e0b1d06e1134f08fa5df0219980d6a0c67453d8e7c911cc86b946bb2e651199e066c02ae0351819ec0b1f42d70485863b22b3c180cad94032a02a3d16dc893e3dc53b9a184f3c1c0238a29ec7214afaa18cf06754677a19980cd806b806b7bc0d847d2f010090abc0c467b219980cd806b506bb0e7c8633c100111f48665033c01025090a8aa602d28b068200223e91a7e86a14333019a40cca0678067d01025090ab90a043db99182dca18e90d5006b805c3a30dc322c16e50c74869c035101aa00d70064545c3a15f80b5a0ab70b1904004332819e00812b90a025939e28200223e90cca0678035101025090a855c02d70b1f884e0309d184c909146bf01c300e44ee720800bbc4433301ad418ceb9f2435ca1ae9199e06690348819a1de0c10010cca06900fb28409847d218e90a3a051e051f03e391edeb95e0457811a5cb14100111f48439021d021d81ccc87344733a291c0a5ce596115e0c3f1dcf818d174f611c60800afa81dcf8239d08e288cf1cca2209dcf1429ec7214afaa0c6d05ba50940c7682dd2269d09a8b41202ec05cd83330333c0cea067972213aa4020027cfc72143b8a04732ead5775419d519de8666033601ae01ade7ce6080086a843552355d72b086660334819b008d00675033d0335c756a10261d4cba7175b3382e0f4306be4360a1b111afc06c20362838bdc9141c211c2c8d7e06c381c69d39c31d9159e0b5e76b706cd4368235f80d8a0e3674e705b942f5017b05c3c10050878112a0c98872246bf0365d45f41735179e269a1b2e06cd517d1ee7750505ba42ec04bc884e0ecb844b4ec1571860634435aa35bd0ccc066c0332819e019de3b4003e0228bc52183d5a7168e31e0c140b5e0af30c7646d781c88112c891f432621b390b5223d3436007268332abee10ccc0675513d0d7e1c5f06cd46bf3a738848044a824cb05c87ff03ffc0ff084f60ead0ffe0395213d83a2435f80d7ca16a0cea8cee4677a199819ac066c035401ae00d2a0d6f1cf902b1d0c6c863542a8033fc0d08eb620d5086aa46aba19980cd2066c033a819e819ae390a1d79840082dca18e975e48615030b0190471863afc42f439508200218d10d6a8d6f4333019b00cca067806778ead58244eb991cde07c803a8298e91bce8d7e035f0eb9c0f4485ee75b3285a3ed308fa431d2ea3475b48b3e059f8168409000c7b063f0e9983aa4eb202684ea7c75aaeb1e0b72863a5d3c8b8782dca156808d0195e5cac0e5740aa00a9f05c3a15f80c54185a163d3738725104695d6b040042dcaea90081285510caf2156475688666033c01aa00d700b875cf90ead519de866c06b7baa5986d88fa847d216e50cea06b5186c8a278090a867a467b219a40cd806aa06bb02e1d73e42d4c2bdb066558372bf1cf45419b00aa24316080088fa5d478de750d5086aa46abae5610ccc06690336023380cea067a066b8d6f8242cde7508d0e5620802843c039521cf80894afb942f40de7572ee39584234384582dca2f580bda2e1e17ac05ed521b07085b84070a8677a19b06b7c313c177e064544cfa26790c3aba420e1807223d3d05ee0e9905ba463b2309d184c86010300018280c10064c57c585cd820022bd868983a411bfda102509b005511d2a217a00bdc379d43d321aa16e28866602fe034b82b6410010b728ffe18238b54d0d2886954667833581a5e06b20677015b50ad8841405ff2239d0ba00a7b0c6d040042dca15607452304716a9abf7c1a4e869543d32199819ac370a034d01aa019dc125742b922b990aa0042105c3a23990bba7d660bd005ee1bcea1e990d52b70a0667830991a6c0c070ae52f8a089505b9431d2e8550bf20af6055702b9d084aba061a6f3a0c447d218e9167e05a018f3a17a41a8c8ccf685d39586f3b091f4225211083dc4e7be61a8247e0cd2337e0c74b79d461f81aa10d548666033481ad41aee06ba1cf90319d0c50064542d2395187a32e4ac3bf41cc572561cb23f9a18ea0f4cb92b0f0304014220024b80822a2ed16dd05b9431d217040c80e5420800b9944413830fc09f8868d468f219980cd20678067d0233811f484855cb8b99182dca3ff8738e0c3f1ce0219980cf0390a0238a19d9199e068e027e22e7c736885dc17bd0d5f43582199819ac067806770e428238c16e51ffc067503468357c0d6a0471427e229ec173e0c6745db0bde82dca3ff80cea86764677233bd0ccc0ccf066b019b00d20068e0358035bc187e04fc45cf82f79176c050845378c679437a19955f7086660250019d4238c335d0cd80d576f3b379d4a1da86f8200286e4218c30fc4fbc1694493416e508e28675433b21998199e3980434702e7c173c13f217bc8a6e1c85217700cf2a06c0a1105b9434e01a880d500b8742bf395b843f0128408aae5b60b748c764366a1b411afc06c572d10400447d210f810fc406e0b4a08e74493219d9199e19f20e180722071b212a84ef84ccd2af4137618ae09f7450724cc4346c28bc89041a7172ac1a7a0b728bb605db8b1e835421aa90ccc0669033a819e87214239a0bfc19460b72863a47ff03ffc0b840614030a81858185c0c2f0320819080e8a0e8e077701e740fa20fbf03fa83fe80b780ffb43fca1d650cc8094e027b02bec725e3f3a21bc6ece08d2239a085a08560813392a03c32e4ac0bdc3d5a10dc7c3a11be051572131a5e542d21b050d8886c203628391d836ce4510cf486690334010010bdc38c307ab22399145e07c044678e2d0204c17b81eac8a2f03e0223e9721408e744732115008cc1216634623ea080085ee07ab2e30c71b607c045178dc286e288c2642fe0e3d50804042e1c7c8a168d2f41b050d840e471c7038459c6e0e3c10cea86660332b89482002c12111f486684334819e834bca85a4360a1b081c8e38e003d92e1157132a85c3ff90c7654a1218040cb819320854697a716838c01c6622afc50de8665466721998199e068d1c5123518148e09f742380b1e8200223e911ce84540cb4b2e08200219940cf0389d081308fa425001285c52c10010cea8cef4333019b00cca069006b78102518ce88cf05378a0e821701158715286764677a333c0cd8068e06b7827dd14ec319e11f488e7586c8128014f6048557d535d9833f01a340d6a04b41b980c67847d2a17011ce8454090b06655c46a199814ec06b56bb304004204a156032d28468033aa577058f419950cd086660334819f81a1c0686025aa91e9c412e1fc0f4ce2021ffe07ed1bcead6f9bce8e1e95ade873e1c3c075487ff01fc96b7c199015f6387443fa2d6f9c3921db56b7ce19c70da2d6f43ca03ebd759c16e918ec85c902e502fd85b4edc52145e38611c312e1811f5eba3a0f78ba3a1fbeba3a11f4863a5747216780b40079403e40c374112cafe503f421b350d9c8d9f4368235f80d800d870362836bc0e0c0714070b038d8123e85a80f710b6e82dca18e91ffc0fff1bd68e0690bf005f906430321c0e840ff643fe03fb91d5c87b0433202bec09ec0af61c168df400f5085ee68790400447d221f8087c04094332a33390cd086660667819a40cea0d36033d01215094008e6449b824d82ba4100111f4863a47ff0dfed0c82064207fda1d650f6484f6057b0dc610bdc37ae5bc6221f8087c04094332a19a10ccc0669033a81ad40cf435d94242a29ed9ca410250aa2d66e15ec0400447d2df8d0bdc379d4c298deb90d5086aa46abade710ccc066903360dee80cea067a066b8102510f6043e020a01eb1a27410011ffc0fff15b58df3d1cdc07c943e721f401d3e87ac457d8199009ec344c0204a10f86fa0343c0f4304cc6f390400447d2ded9099818531bce2dee86f7a8d27434aa199819ac0665033c033b80812b0d9020a344e82dca159569e28d5a08008f5e5a26010f8204c23e90c74b7ae57dd22cfc0b420480063f2fdf8c29b4c08200223e90b72844d022701dc00eea0472457b019d519dc8666066b01aa00d2a28cf4acf05b982002de300f6407ac03d803d7815ec344c0204a15445f7285b945eb817a4170eb6550d5105b9431d2d9fd17de05fc02ff02fec6e748ffe07ff8ddd51d1c0eee03ce83efc1ff687f943aca199015f60af61b8c217a1b8a410011ffc0fff057b0dd791cdc0ec703c683e180f928f9703e721f401d3e8afb03320d130081284b207b7a28bc6e28b06c34bd373e42a88dd5c5d1a85e91ba581d51a2dc23e90c748694434aa333c19ac0d2f06770c36469b48b3e02d0856d87ff03ffc0bd005e91a2da1cf80eda079407d781fb50fe4affc033237148200216e50812b72c287936b7057b373798362d6982002dc3008128cd743360355c6e5edc8a14ec27da0b72b72b05c3a17a5b8cc3ff81ffe0e8e077701e741f7e0ffb43fca1991b90c1d65a26416e51ffc371942f4017a4170e8ffb457db7149a26216e50c748615030b35108613a38bd1c6c8d7e036281af80da0285a112d05511a37b7028717a1c651afc06c2035f01c301b8c285a33b708fa42dca18e96de436cc459f016840ada8d2e4697a1998199e06a8034a02e1d0bd2ba360b72863a47ff03ffc0c280615030b030bc1d1c0eee03ce83efc1ff40ffb43fca1d656a208664057d817a0184e8e2f438ca35f80d8406be03860371850b419db451781f01148e045604fb220bd1a3e8cd619bd05b9431d2db090ccc06a8035c02e1d0c8a85e90627ab0e847d216e50cea0d271746a17a4170eb5120d550ffe039522bec3a24100111f485b9431d23ff81ffe051d051f839b81d8e078d07c301f251f2e07ce47cf81f401d3e8afb033202bd86898040942a88da2d0bd005e90613a2e1d1c5e87194354235f80d840666035f01c301b8c066d142d020bd33b6845605178f6f82b2aad8c0d288ccf03370343c0d68082f44db222b808ac0a7a5c3908fa42dca18e96b7a366f428e828fc1f2c0f9f026f22bd81a1cad2c433302f5c0bd2c1aa080085b9431d2d7546ca685f902fd0321815ec365746872343d0d10868943330333c19ac066c0332819e00cec0d4f034c8cfe0204c13790a7213720ccc0d276b3708fa42dca18e96be685511b088d919167c05a107f38d09915be8bd76a71063a5b130d8a10c780af61b1a0d8bd0cea86764677a1998199e066c03428343c1ade291e453b35d98250029ec0a7835d94befb43b847d2239d115c36294333019e18d243ffd68f416e52b3ad85e1ffe06a84355219980cd2066d0687034b80d4c06860417aa479115c0af605272d1c9b09a19981a4e0af60acb0665057b347082dca16f80bd234261afd219980d0a06b8057b018e969e2ab63034a2c7b5199e0c4f068781915149ca47a0db290dc436101b0542d416e51a4e06b50563a2ef85a788a7a0c6b040042dca10250cca8668466ba19980cd2066c0673819d41a1c06ac035a81a180d740d57148f229d865608a9f1aec8d0a0170e85e91a1331b582dca18e90c2a061618cf040042dca18e90a4c35c504df2137913be05fa026b21a150d0c86660334819d40cd0d6fa08008d0e4687a1998199e0665033b0c364204c100111f485b9431d2d5c508fc08fe02508d6286b5285f905bb8d5d915ec06660332810250aa230d95aa2056e8200216e56b3485bc1abb22bd80ccc06650204a154461b28cee466b01a54155c158a080088fa5a2d810250cca86684333019a40cea06b506bb8d5d90d7408e745eb812498e9410010b728b7b02df02dd80bd235764333019940d70040942a88c36519dc8cef466b019b00d2a0d6f18f70ac7833a819f861b208e7422a04b59a7b8100111f4863a5aaf21474147e0f9607cf82bd868980409420b0259c20fe86a84333019d41a1cd36e0b72863a47ff8d50d0bf20c86063d02bd86a9e8666069701a980adc8ade454f8b4e8200223e90cca06780204a12150aa204160250015b911ceb06f1a5f08fa42dca18e96a6c8b3e02d083f9c684c8af605eb82b79170e9ee71a5d0400447d216e50c748fff1a87a18540c2c0c2e031e02bd86a3486660332819e00812848542a881058094008e7433b2333c1a5e06a006a7015c10b042d3a080088fa433a81ad418ce8a7b0473a1059970419a40cf4c69256c618d2080088fa42dcad16c0812866543342335d0ccc066903360339c0cea06b5033d01ae81aae048545c3a128017ae09660473ac6d422ec16e516f605be69db0675035a87d64473c16e555be856445df215a8200223e90c748af61a6721474147e05e91a260ab7d08128694434aa1058199e0cd60687833b85d781376080088fa4693a1a550ccc0cd60332819e019dc04094242a105942fc100111f485e91a260d09855be84094693a1a55082c0666066b019e019dcd13a0800863a47ff03ffc1e9e873207ab83afc0f5207aa43d103d385ffe07a6079f21e841d7c07a807ab0199015ec344c0204a10f80aa2349942f482abc608e2adf582085f2d1a4e8666035c0c7b5189e0645432730de847d216e50c748c765a2d8d1bc68e085fc02ff02fec60828b8742f401aa10d548c274333019a41c5e87184336819e80d740d7e0360020bd090a864546d781c880e4c0456045701264195e064c43d021e95123e85a9052bab709a12b46d84538be7586cc16e51ffe346005c3a2f5c608e2adf55b7a1a51186e0ccf06978353968e43ffc0d50a92d43330293968f4100111f485b9420b0259c170e86a84355219980cd20675033d0c36411ce84a0090b05b9466baa3590cd805e905eb9ade877d03c1c0f0c0eb6077ba1de91dec85ee04ef81451897c13c59f1c100111f4863a4667019e41a1e0d2f0204a13710aa20a3f02b822cf8242c16e50d520b87457b015600aa0876a17ae061e174d0af65a6b040042dcad05917ae0b8743542355d525a86660336014e80cea0cd70473a22b8204cadad68dc31d90c988c0f61b105ba42f202f38613423e9680231a44200216e50cf0867a4333019a40d02066803550267d5236cf92080084a104732a3c10d0286660332aeea836006ed82d686458200223e91ffe048542500239d105c08ae02b7215b50bfc2d3a080085b9433aa33b90ccc0cd6033281aa01a0ec39626642e1e080088fa42dcacf21101e04080226811380902048203b801dd408e486754677233bd0ccc0cd6033601aa01a0e069506b78267d52360b8745dfb2058200223e90b72b38d42a481528152c07c203eb03ed80fbc0b7a0563a349d0d288695434b21998199e0cd60336019e00d700d0f069781ad019dc0d6e034201341514633a2426c8136815bea89e0242a1285946423e9673c3393443f2909847d218e90bfc0645548401215094208e7422a8188526641198473423e909ba853a029302399119c1216080088fa42dcacb9c66ee84a8025503c5c1e4c04d04340a1a091a0e86660667833580cf00d0f06770c69110fc0526136d08fa42dca18e96604336719b2210f8095c04d043412333c1a1e04dc44db22fbc0a3ac4be0c74864407ef312f8200223e90c74b341428e83e5808fc08ff18d70c4ed66960ac742a802a7c0ad2056a1985ac8a00ccc099f4332819e00d50040944c3108599a40267d5236cbf60d02868243330333c5f248d0f05fd91ba8200216e50c74b12f45f782ddc18f43332597e8267d0d0286660332819e065b410260800b30b4333019940cf00409598c219d919dc8cef4667833580cd80d0f035a0341c0d2a0d6f145181591158e856a054f813750c420a760c6d0400447d2a170090a887e02930128409ba88e64687a2118199e0682133f0ce7033a834381a4e05644563a15a8153e32b009bb08fa42dca18e9147e05fa625f0400447d216e50c7485e002120c67c08128b87483f819950cd08bef02fd019980cd206750687019e8513c0485443f31a082dca18e90b840615030b0cb4433e0cb7e513c406e080086650204acb3c0982267e080088fa442381090133e8d07466b033b850b8cb3a095c04d04bf48d078242a1284473410010b72b24e19528cab50d0286824683a1a110ccc0ccf066b019b00cca06740687833b80d2c0af618702159542a604a8025502a7c656009b7456b89b6829d0291c0a4cc81a080085b944cfa13415146291b0254812b99434100111f485b942a481528152c07c203eb02b1d15ec0d27434a21a550ccc0ccf066b019e00d340d2f06770ca2c090a887e0250815b50924239e11f484a00473224d8126e2b9a080085b9431d22bd861e0ae2705f7817e00bf205fa0643031e864c884240204a19950cd0866603348339c0cea0d0e069381a980cf40565454f8c9a110fc31a2211f0fff192e213750a4c2d3a080085644693a19980cca069a0204a1088573c10010b72863a42f0010900812b19f0332a2e1d0ccc0bef02fc834b815ec2b7a080088fa42dca203c0810044d022701dc008e48af6033aa33b90ccc0cd603540341c0d2a099f548d815910bc02e1e080088fa47ff0c4bd08720876048381ca51cbc07390743a201811f631f2442f8c80190f42ab82b241a091a0e8ccf066b019d01a1e0cee026ea14e8148ec81a0b72982218fe02e1d0ab2062a0563a1591153e05691902a1ad91adc8d6f4667833580cd8067406878341c19de04dd5451814e808ba239e63da8635435c232fc0cccc79617f6095e148da7a5c26e41aa10d5486660334834380d6a06ba0af6a29380bfc13760e58a73142cd0703c73d42ef80c749fcd0c6b0400433281a880812846802ad058d82dca1a041ace06b514518a46c133e8b8742f002efc158e8634454f86219837257b50aa00bfb04af030dc5d34c1b92bda8bfb0527030dc197e19460b748c764567837d81bf40722044b22b383d3c86ce46cf2575d0d8006c205af02d980e4c071103262295c5ee605cd43041a0682dca18e942b49f2d0322a1960189ec456080085b94693a1a590ccc066c033281aa00d08290f61cb289e090b04a06343045d50bf04a1090b052609bb040043542355d0ccc066c03408335c521e0409425704d082002c5f10d5086aa46aba19980cd2066c0340834380d6a0686035d0335c2bdaa90f0527017f809a084ae0204a7a31514a056a026b04dd82dcac5990aa2085e021f012b8158e84d042ac81a050d048d0745c3a1998199e0cd605fd81ae01a1e0d6e04df22938af6c10010b72b157435aa35b93e3a8666066b015400ac00665068382e1d08128986133f040042dcac51c521e04094f4621540170e898603150267d0c6a8681465f819980d7057b60b72b10b583727a290ac00b7604af030dd5b7c1001521e040942ad05648200216e510be056542b2215405f24866603408267d0bc004245b930af618782217c521e8665466ba19980cd80d27035a8355c623cb12103c0af6482cd0bd91381c1fa26236311a43ca2e8e87d7af6487ff0bd910fe48754536e078185c3a187831b410051b5e86d946bf01b080d9a06c11832089682dca199519aea15a4333019b00d020d57148d8267d177e2e1e1ffc0fff07afa1d3515f61ec608028708470b235f81b0e06be06d78367c0822891f4220044a8200216e515ec28d618702349d0d2c8666033601aa00d08291b04cfa1341170e84ae266504005438a154864f8636824c8121981dca278090a84a132d5132c02dd22b3ca454c28547841108225431d90b64864c55ae8e0e833c219e90ccc0669034081aa9778c19d519dc8666066b019940d500d075de305145f7505ba463b22b3caccc100111f48af6146b02ab842628d27434a21a590ccc0ccf0336019e00d0a068a03540343c0d0804855781821f8081285511784012b8521a8bfb523d051160ed308e0803063a4340a341d0ccc0cd6035401ae01adc28eb0322a18a50a043ff8202686640723a1d610f0a86c2036092748433810d8208c3ff8159e1274421a01af91afe86c146bf01b000d840d9703668379c1c5e1f32436e8391c093c044a42222b5a126583fde15ec8e6a0894841808890a2e051b814600a349166199e19da5ebc16e61c3e7a7a50b490302e7d06a8170f0401435f01b7008228426127f285e08230acf06cb8379c0e0804444547a29585abc23e915ec28d616a9a349d0d2a8666066b019e019dc0485425081455825c1af91afc0e2f0996285682002239d114e19690813040046b72ad8d19ac0402034aae8b82dca18e917f605fe17372b9510a443ff860688ff74757a199015f604f6355d2f82428702a180a880a7f02a08bfe50af42ffc17e483ff860482fff428d01e1515f61d2a0c748ffe1808a2bec0f0a851807bfa8dc510bc290f42160ba0120428c77065f818745cfa052502d32da6831d21d290a300e9e51b8a2178521e866557402889d0ccc0c77065f818745cfa052502a8088256d343ff80e988afb0f550ffe03f922bec3aa423e90c74afbb459f816800b420c7e057b0bf890a3407814557011a40b1a86a246a321998199e0d2706672d53854f822bc187e160a0f4cafdf17d4878187ff0217c51ac2e884693a1a550d2c8666066b019b019cc069a03540359819dc068417788baec111e0ae642ba22abc60742bd85d30bf160ccc0c375b3b2f6f0c7508964366a1b411afc06c5038601c881c6c173e5f590af65d5b0af65ec90af65adf08fa4332a19a10ccc0669033a819e8090a84a1022a0471851b028dc3bd4a1b061342bd97ab477f833c4146138dc33bd53da866c065f018a41ade18d63bfc18d619dea9ed4336035bcaf3c20bd42b619da0b728665466ba19980cd8068106ab8a22852362e1e080085b9433281aa0439210260a58af5a5cab212b1c8f04014567810450d7c8d7e06cb8379c5d1e11121ffc0af617ab81fc975741351134e84ba025c903683912391d1afc06c2037081b040e1c66460b7485d405d38cae96a22e1b97b5a31dc55b0b54e5e8431da568c8558156faadac56c6bab2097017360a2805b94557060882e3aa13142a80335d42b4866c03151ade825c825bc2964b09426a419917714100111f4885f05138a3585d108d27434a21a550d2c86660667833580cd80678067f034bc19dc0684177d0485837a81c28151e86560b6d040142dd2171012ec05d80208a1845098c084f0306214d049fc10050b748c7642d8024f821448a8f432a81845179c05cd4306225d8098c104608028c764567823dd08f8849d02360104508c2041d026a21b891b8c86c0036101c140dea070a0547a6fb02db433390cd48ccf066b035181a7ca4060800840950dc043083028130009d084ce425704d582dca25fc088c04ce44e7a13a909aa860504af0b8782508239911ce88a7022a012480922040944232ee98200216e5514a288a02780ba48204c1c285b7c11a0204c16e5133e899e4278812d90aa005d10ae10400447d218e95d5c8b3e059f816840ea88afb027b0bad00f0285151759a349d0d288695434b21998199e0cd60336019940d340d2f067701a1050de08964d6781e995d76040942a8815b5082a04140268214f0473c10010ab00ae6421101084133e853c11cd1ad9388f2e8d1745aa35910be1a5e0f4d05110c112eaa956c2a3ad5a241001155c1c0d462b815910aa20a9f0fa2861680812ae3e441f832fc163c863542bf21ad50ccc1a720cca8cd74333019b00d6a0d575d1d04d042588b87827884b685278a8f9475ae8082a8810b82b2c100150de21490813214a55bf0da7436b235f81b0e06be03860371cfa8c18e90cd0ab4342b505b9431d22fe8193c0cbf031b21ad51adc8666066b019940d50069514878a22c5c3cb9ad0ab008570ac905b9431d2ad8c55be8668546b219a4085c06ba1727a19150ba093321b4e86d646bf0361c0e180dc70b9f01351134e896f025c29538693a19980d5006b814520b878200216e50c74840955b58ac390cd08b8743348313d5a0c369d0daa8d7e036101c300e32173e0c230400431d22ab830440c5702b0a61680aa20a9f0204a67f111ae05ad058f219150afc86ba4334869e82dd231d90cb405e50c191bad151f040043542355d0ccc066c06938335c0812a14a02ac0b5443bd4188431b43ff81ffe0ffb074383b9c0f3407ce07cf03ee80fe40fe607fb81fe15b9a848616e5a2bd85b902df5462f016e95b688d7e035f01b201b5e070c02e6a1768178e05e40269237191b8e86c206c3836780dacb6b2080285ba47ff031785b688d7e038601c881c9e05cd42ed01788178c05e416d7a13490dc48dc646e3a1b910d8006c206c381b180d980d9e037a81b581c4c0a8f4294829581efea93f45130b1885840044843c2a20d823e4b72d18bcb72a5a8cb53615ecb71256d62e1e20268cc70391235f96da416e95b688d7e035f01b201b5e070c048fa17350bb40bc702f2013491b8c86c206cf2d5b82dd21b840e2004d242f205f4863b219312144197a0802ad5a42242b3dcc8f4213c208cb6716b4c18e90c6c86b5435b21998199e06b8035e01944322c32fcf99c16e918ec8fff05fb03fbd15f606640849acbd863b22b3c0caa301a183c0c1f0200a31d91ffe044856bb826b8527e840a020e020d85af00997429882a3d5ae41adc029623ded194e0a2616bc8aefc3f4c2bf82c442998276c100508822d644208a13184d7c31d90a522ad00c990aae0c110b0690ac8862a10ad286f8849973e863b22a3d127e8a56213d0c7647ff8271d149e0a56053f03ded0c988caf551d2d5608030ffe024e811e40a22b06e08908440167b841194378852556fca1bc2b241ab80c541786204a134a2126b52e186e18da1ffc173e0fcd0c7642d102d185b743ff815f61f9a0b748c7642560134459da8bf6168ba307cd68434380d6a09be453b06358557818144356158611f4863a459f016841dae0781456f234b95a4434be11f4863a428e828fc0ec407ac477d213791a1c8d0f43330333c0cca069455bf0d2e035302d382b8416e5170eacb3430f28868200a16e91ffc0ffb074383b9c0f3407ce07cf03ee80fe40fe607fb01f9959e48d7e035f01b201b5e070c02e6a1768178e0af6167e0104559e8b3de08028acf04b7820dc55a4180a107c042942322cc987ff02c9c3f342b3c0d9a0e27022421384301410050b748ffe162b235f80d7c06c806d781c300e44101316588b2e1595c84b90208a20f8597a0ffb074383b9c0f3407ce07cf03ee80fe40ff607fb817350bb40bc703f3210a508c80af6059383ff85968078542360247d155c18ee4248014440b5c18221035902182dd231d92e7c8afb05fbac5787ff03ffc1fde173e0ff1051556b905b955b68b8787ff01fc42e7c3f9a0b748ffe162e85cf80b9a8ffb074383b9c0f3407ce07cf03ee80fe40fe607fb03dfd0bb405f105e381f99144c0b270200210051ffc2c7342480b2180f0aab30164501045107c0c570c1107d1559941005081408370e28044882dca18e915ec2b5715b18adac170e8c3e031b232f8197e0645435c21ae90ccc06690693819a156fc299c938c1005123eac610208a1074106e0ffe0224236790d8406d503888b1880f0a9ad9423e215e961042bd960d43ff8107c042942362b9b82dd231d91ffc0bf707fba2bec2138184a1ffc0fff06cb81b341b4e06de03708379c0e100710071781c94588a8ff747f7a199015f64cb208028ffe07ff8ae5509140916024c8121858482c2203fc217c02e7c870d43872387d0d8006c2036281b240df40e4703620404c584a849d044b2112115f408370208a1578214cae68547c25b80972a4fe5810859058330ffe02fa22898566005da03c2aa80d5ae43ff8112c857a057d83fec1d0e0ee703cd01f381f7407f207fb03dfd0fcc8a2615980ac403c2c1001080285ba463b23ff8159e2b9a0224221e8106e044455db02a3d0a68049d049f023dc112c85b642bd02bec1d0e0ee703cd01f381f7407f207fb03dfd0f0a87e642880af250be205cd4386a1c391c3e86c0036101b140d920e4703620193108228b4f041f010a51fac8556059702a7c115e05614693a1a510ccc0ccf0332819b850de082f081305ba463b23ff80be8859805e38aef80c988b4f07eb22a7d00cc10051c8c8e47436001b080d9206c1021484118200a3ff82026866407232391d1ff60e87077381e680f9c0fba03f903fd81efe86c00361028980d9206c1038701045107c18f743f32a378164e2ad70f0b04484200a2b3c106e09bf08890ffe07ff8acb41ff60e87077381e680f9c0f9e07dd01fc81fcc0ff603fc2ad35092007e655be216401ffc059802cb01e1556223f5a117c11f218bc05f442ed014441ffc2b7303c2aacc055a211f256e2857a112d2b5756b90c47195d0636465fab658f96818795b2c1aa11aae866603360349c19aeab7e0c74994c499b06b546b72199819ac0665034aaadf83600e4682dca6088381aaadf42a8143c82ac0215c0ac88d27434aa199819ac067806770a17096a43ff8123e86d9436101b040fcc8b2756812adc556c218a50a4418a40cd206ba0c8b04004200a3ff8159e0448441b810450888883e04b703dfd144c0c570c112ae091b21c0d84fd847987ff01668381e3f5a18ec8fff0b9f21c350e1c8e1f436001b080d8a06ea037901b640dcc0e4703620404c4c742b16048fa1688168c07ee457d8b6e82440ac4d08841122135c2b0c089108bf08f90aae0cd42ad790ad0852156fc1005106e04960493824b80822897b4547a20f856028c1e112d0fff030922bec1fdc07f9073f03b780f2c07c903ec81fb41f8e84ec1578216400b30047c1e0d0c7647ff8ab940c98853546572a32c188e0f0643f4a1454e07c1001195e0511156c0315c55a67036080084095437a8bd82b22158550de8550444f28f80c75040045570315c32bca15a46c928d80e290927089104014567830782e7c8be702f801c310e1a870e470f2387d1afc06c003610361c0d8a0d97036681b841bce0700038101c100dba06e00375037780e5006d90373037fc0d880a8f542d0293c0a5009ae05ab0247d527e840a025c8134908028fff0224213b408380997554d87d401e0c85155533049e050b865e863b23ffc127e8cb6028622bf80b3a09fa0557065790b0a6b7e080284f91533a5cf90e18870d43872387d1afc06c0036101b14144c06cd03708377c1bce06dd036c81b10151ea85a14cb214a8123e84484220826fc082284d2441f0213c155c1822049fa158518ae05ac02a8a06a8513010051ffe0acf150c83c1910dc2a2e14b82a91c151e8de7437a21bd50deca93e46bf01b000d840d8704bb01af80d9806d506e30367c082289a744278112108f28927088905ba54ce01351134e85d804bb0a8f91afc06cd54290401463b21af81b5e06dc0208aa6a4109e0611465b824fc123e8496024a0112130b811e618eca990425c0180009a8a93e0370a3719151e8d7e0361014a80d7c0daf036e036780e32091f4308aa378196e24fe542c842a14f6a9fa950821739509c377d4cb4a7b4444e286f53f505ba54b82a7f8151eaa044607817350e188d7e036681b84531213525404a5ee155c66a252e884e006bf038bc308c379d0deaa93e46bf29808200223e951ac29071434810250ab008cf02b2223991a4e84a003332038831d219d519de8666033601aa00d700d6f51e329e046bf01b341bbe0de75341040142dca16e918ec8fff035f036bc0db8299f44bb017600822a9a90308a32dc53780a8f437aa1bd90d840d87036a837181b3e09a74427824fc08908a1e02f48247d170e849004938a65008f23c1a5338040142dca3ffc134e884f049f82878123e8490024a0125808908d9e436101b5408f20f0654ca1808838c21c691c6c86c006c381b140de006f603680a658547ca4f809a88a8f4371237190d8006c20378036780a58849608910d575450a19b019aea1be53108d7e036681b841bce04d44547a26fc224416e90e1805cd46078a5f0151e86f5549f21b0812de0dc614a989a794ba013511b8c86c206cf01c640c2284e2089104e004b78184552a67d6e080285ba45678a53452aa285a026a2269d52b48d7e03860a54d0b9a88370607811210d9c86d0436001b140e280e3652210401436681b7812f68837089105ba4567a9378200a16e90d7c070c0208a13242e6c16e9159e06e14371237191afc06c0036101c300e28071952610a4f04b70a4f8547c2b3d47dc379d0dea8d7e036101af81b8c285a09a906be4362235f80d8a0e2707178387c180c05cd46078611820021aa10d548d574333019a40cd80d0e069381a1819ae056242ac01025087c09be426f2277c26b413c412bc1342080088fa45fd018802f968ba6458321054092222de180c18460800885e29bb1eea0b7308fa442f8a41c090a846650b7040042508239911ce88cf0453840982bf0b1e823e223dd117e0461146d891f8222044887ff8a2dc7bdc349d0d2a8666066b01aa00d700d6e14758645827881341133e895e025721bd82dca32fc0c6a8636462b170d935126e7848fa1b0836cc31d90a68065d048fa90b05b7c100508d810220891046c08230cbf030e8636836001b38224416e50cca8cd74333019b01a4e0d5702b2a15910aa00aaf170f04014493811004e0211e60e18a8b546bf010c8848c16e90bc4060d02e6a175943841110225415442b2c15102026a636439221b1436d43ffc488e3f1e0802870c470fa35f80d8a06cd03620104524e858d61b5e0722131b2404c14fe0541051722c982781add862786458278812b4268423e90d54a88e513904a0046708e6820021aa10d548d574333019a40cd80675033d0335c202e8409425001158473ca20d0cd204a03dcb0aaf0ac904f00260099f86bf01b3422542e990d6c8ccf0d5b06a84355219980cd20675033d0239908ca405e148ea1ca1ffe087a022103d7d148e04f1025687a60268412b44df42bd90a5414a82734100110ae042e08130c7650d403058326411580aa205654693a1a550ccc0cd6033c033b8202e84a011cf041808950afe161f0465025008e68200a2198086a104611bea1360d7c86c14362235f80d8406c5071f8391c1c3e717e080285ba47ff8317850088b47024a824b8125e1418141407c38112e8f4f4366a1b391b3c8d7e036001b081b4c0dfe037c01c040e3806d507e3a11f108f48a2e122d01fa50b5408de4205095c815fc95ce18ec8fff0215021b80868127447a7a3f1d0d7c86c146c3235f80d840d8706db01b781b9c0de7071381b981c8e0dff13ad02a3d4f10064c42d501fa5153e0596061f860883fe422d34563a2c582c043ffc4f908d7e035f037f80e4412740f8703d3d21380fff07e3a717108008401431d23ffc0a8227ca465789f7108bc08bf0208a1fa5107c0596061f88cb543e405a40204a19154ac4095f042f01ae109a08666053d1f338200a3ffc2fce887a022001045107c0896436721b000df0070112b902bf80b0c0b2703f4a2a7cf95c31d9462619320d9a0db6036f037381bce0e27071781c94112c88fa431d231d91ffe042a0437010d024e88f4f47e3a1b051b0c86c443610361c0d8a06e60723837fc1c3e277b13ad02a3d4f10052d03262193447a60f5f4523813c4095a04d04340a34191a0e86660334833580cf00690035401ae01a4c0d6e080ba1915197c053e424d016e50c520508463321308be6416e918ec8acf03230197014ce0c264309226bc174e097a0603211084e3410010c748c7647ff8291814ae052a032623d7d195e04f10256813410d0286824683a1998199e0cd6035c019d01a1e068e06b701915197e061d02ff018d909f889be42cb0105022e423e90c748fff02a0828dc08ec05ee139b8126110f4044207afa291c09e204ad026821a050d04a1b643330333c139c052e04bf019e00d2006b8068787abd202e89be449b017f80a1086290c8b0fff05a3891680fd285aa057f2579939589b710ee407cc03f809a89380431d90bd0271a448f014800a42076403e68243c4d44271e443708be43d147dc50998263745172304938c21db9374c31d94e0826a21373a21b824e886be4360a35f80d840708071781b6416de85b84996030994dde8cb70243127192e7217b83b4c971063b411b8208c9b9d10dc1274435f21b051afc06c2036681c100e100e2f036c82dbd0b70932c1377a121931e4247d4cec893e02a0828b8146e916618ec85a24abd1f0e1370291844c3c85b84517024b933bc99d914fe0541051722cd8200216e5140e26c242a481528152c0ece07c383eb81f6e26a21353a10a824e88fa6435f235f80e100e2f05b7a16e10b580b47057b0495c826c98f44cc226a2078b03de80f780f7e03dc031784d4e886e093a23dd90d7c86c146bf01b080e1006d9072382dbd0b70a5f742d403ddd0b2c0a9f402f1f0e130f099d914fe054144890c7645678146048c20b6f42dc22d184d16890f0647898e91bce86f4437aa35f80d8006c2035f01c140daa127405aba118823e431d94ceca461029402dbd0b70892e02d4899dd24e886be4360a35f80d840de707178391c151e932c032e864c8c2e9a42923082dbd0b70a670093a0437131b431d90d7c86c146bf01b081bce0e2f036c8391c2658091f42d8024f80c988656151f0401463b2227c08a00451048b812301dcc048903b0a146011ec8da7436a21b551afc06c0036101c180e4406ed038a01bd40e14071905b7a16e14c80064c432e82d78151e8a4f3dc50c76432b03298280413e531a416a0272c49c618ec852002908a8f88140a8f8f870711c48fc31d918bc262f42d101db92af410010b728c7652faa12a00952075e03c603c980f300f37130a07c384c3c246105b7a97402dc431d9090c246105b7a16e10b50092e0497816a44a36919a0c74842a0437049d11e1e8f1f435f21b05133c8d7e036101a051a0e8708036c8391c0ccc0cd605b7a16e10d700d6e12fba12180b50127143c8a32bc0b2c87a618ec92ab4aa725c812e7097bd0f9a07a244371f71863b29779090c246105b7a16e10b50092f02d4897883e1c2521432ea4b9843701e980f4a9c100f490c76523082dbd0b70a5d34437049d14aa687a90360a2d3d2d8c31d93e1c07a912aba19592cb41005113e0ebf428d021b830f811f20998254012d801da52de4369d0daa8d7e036101c880e140719092e0b6f863b21f1848c20b6f42dc21f944ac28b4f12cb249d10d8286c221550c7652d3a14800a420764122c82a3d1bcea45f0ded0c7652b2a965048c20b6f42dc22d3c4b2c9274435f21b051afc06c2071781b641c8e132c213f109c099610a38200a16e90898089f0229039580eda0eee040b095bd169e257f05b7a1c251c2c86c006c381be00e02071c038d257482d608f5510bc042c05938315d035416e91bde07000717838dc4ae424f2161f05ba4567855e42aac16e9159e05b84384a1b000df007010587216190bb215564ac2876d0e080ed69269863a92af891845b7c957448c216e24aa6109c09960955d0a821c472815140a424f024f8435e711e18ec8acf0215010c808681274435f21b051afc06c2036881c100db208c705aba247d0cac049e049f242b82dca18e9090c090e04878124048c20b6f42dc216b0168e092f02d4816a04900a51d493a21af91afc0e2f059388e184a4a2520430b01d1445a63f5e0fd08a9f057b02ab88f2c427128cc94754a309c101cf50c76528ba42700cba132c2811042a47ab24b903a401d440ea80eaf03ac81ca44a1485ac05938315c30540aae45d90b6f438421c251c2c8d7e03600361c1bfc070c03910393c0d980db7037c01c040e380726038d093801d4e85a8045f8126149d893c645ee189a0b748afe0aa5a8bc50bb22c3a080285ba463b22b3c47a60887420e016250ca40c46030928f34613c18e918ec8c3f02cb02a7c465a8b4702d20932c0c98a3d303a6a87a10d028d074333033580d700d6e0322a32f831b416e50b74863a4657819150d7086ba4333019a40d6a06aa031a2313818ac065e45c3a303c0b9c173648c20b6f42dc224b80b5205a848cd0400447d216e50b74a48042c8011e008ea059a073b81da00fc40fce07e781f940fc28c570f9c07cfc3e1a8c3f031a212150d9a86d0435aa1ad914bc08d606bf01b140ccc0ccf0386038d80d2006a803568142112fc04c2026083d9d170e840942e7012c0154e05cd45d32182484ec3a9948c20e7703b403f380fc40b6f42dc216b0168e05a812338100111f487e1461f887c83fe41f3f0242a57950ab815530204a22d8583416483f0c4270112e932c0a0422d78be3c1c211c2c8d7e06c381af81b3e1274112d0596465b0ffe1182210a808f00474023b091181ff60e87077381e680f9c0fba03f903fd80f548f7f51eb07e6857b237182dd231d91ffe0acf1218218600c3405c5064701fe90eb48434093a21af91afc0def038001c100e10055502dc22c3c5abc90ad0864895230441e8a426312750e110c7647ff82b3c46548434093a21af90d828d8646bf01b081b0e0d970366837381bde0700038201c201c5e0e37036c8391c1bfe132c11fb83c3c1e9e87a047ab01cc41d7c07a103d303d180f5007a203d222dbd123e85ac02d8011290c988444459382ab818ae185a030088bb10bd0309e18ec8fff11f081cd00ec00f1603dc83dbc0f7807be03e003dd91ef687b802f702dbd123e85b0057b01931164e064d46c70fff11e583fb80ff20e7e076f01e580f9207d903f683f1d0bdc0af60593a37182dd21804195c86124613a17500bc41736199e19e618ec8b6f42dc216b0168e23bf42f403099184e8cb7032a08be4326431d946fa23b343e601f91123e85b0032622d3c164e0c570f6c07ea8200216e518eca39d4254012a41e2e078c079303c7d133c891f4340a341d0b600666066b019310d700d6e032682c9caf6c8e641cee076846ef0aae334d2396439b03b191bbc100111f48c76448fa16c00c98844a432a02d3c10f40612519e8301c470c2377421d21d98200223e9089a089e024101da90b221ff2061f8581863b23e1c1f4c891f42d8085850e9431d9159e235042910323c46aa2d5e0800a363465f818740c6c86b546b72199819ac0665034a8159542940551081305b9431d285610c520c560322a1ae10d74866603348349c0d54056542a80b87857f01129159e0444517aa2f182dca18e918ec891f424c816c00c98864d032a02d3c0c248c07119e88ce50c2c064107e723f5d0b248b4e0f8a8f8e42c902a7d01bc1001466007e203f0a872018ae0c3f02c9060a904d42c9c46589f200fd10c5745a70af6062ba15887ff81d201d2c0e9f03a801d440ea80756475703abc0eb2072903a623a791d4c85ee1187a35f81b5e06dc048fa24fd2144864d062b82c9c15ec85621b2c07080437a2dbd082405ac062b82c9c30b422ec42ad206a9166a14700e6c0ec603c603e1c0f9007cc03e881e8945f085ee0f8d22480f8d0bae02ea0c2782dd21800184e85d6138f04014567818982e762c3e40de1afa163ea262446b218d8200a2b3c112c86cd46cf21b411afc06c2036281af80d900dbf06fb037e80e220e360208a10a5159c1a06460b81820265430fc153e1ff2031a22c19116c7c761ffc22c947fba6ab8757c3ff81ffe226c07fd81ff81d0e0ee703cd01f381f7407f207fb01fe10eb087aa47bfa8a950b2008ef02cd01f991fac85ee054f8315c3fe40c3f031a27fed3e3a9f24424c822d810f40b0645a397e790ed816e50c748c7647ff0315c29160b6f42dc216b0450a85ea02f602e1d0d5086aa4333019a40d6a06ba086e0247d0b6010de032621934169e064547eb232f8187e059218cf140a463b23ff8093205b0044b243780d9c8d9e432621b000d840b4f036901b541fac847a461f81648118e982a0ffda10482a9e207040d52255430a01d180eec079c03e803ef80fe807fc112b8f578c15016310afc869c434f219980cd206b5035d018d10c3a57b644943f3e304484c644880748074b03a7c0ea20754075701d640e52074c4753217b91244127848fc315c164e182210ad213187ff886bd08ea223f10ed8f4f911e2876c0bdc84b21ffe21db07f701fe41cfc0ede03cb01f240fb207ed07bda3f1d15ec0b270200288890aa205501113810253044852a0b728cd750ad219b018ac6b7a080085b9431d287cc441604094332a19a119aea15a4333019a40cd80629062b01ab00d740d570322a2e1d0c3a04b005fd0ba6842f060882b2c10010b72863a469381ab0429405614204a2abc0cd08cd750ad219a40cd80629035d0355c0c8a8b87430e8194009602e9a0ab05fc20c7486654334285690ccc0669031481ad40d741f2d0c8b04004278812b4099a84d04260821780812a1bd4332a2fec174c86660d5921b0281515a60aeb0400447d221dc1cf48a9f057b049342ba410010b72854902a502a580fa88596057b0495c2b0c2ad85c3c18e9199c86684667819a41af606ba0322a297c197c06290cb3040042dca1304098450f608128670433306658340a1a090ccc0ccf03428343ca04c1278abbc86890b2021a407ff9497887105758242a7b70340c16e9184c8c27430496f48a052815d0c5c3ffc427e872e078b83c980f2c8f2f0787a3c59432e85ee1e3f109146bf036bc123e8499102b8862d0b340f1f43c8a30fc153e7fee080285ba463b28581112c86cd4367236791b3e86d046bf01b000d840d87036281b701b7e06e5037481c580da40dcf036a838581c6c093f423d216e10b6010a2432a02d3c0c2488c742f10183108140836020e8265809cc09ae13af0b4f0c99140a444b21b351afc06dc400b0ccf0cdd06654fa1a151820028520429421510204a154410bc15960c7486654334219980cd206b5035d21418216015602b2418e91a4e86954333033580d700d6e0322a32f831ac3ffc42480fee073f03b780f9207d903f683d3d18ae212c42f7060883e8a0400457b02ab8381a9ed90ac90fff1f8f06c20e1d0c264613a18040c00064c460785cd9069a17a021228d7e035f01b201b5e06dc03860247d400c0499108aa1ea10bdc1f9211f485b9507f217b817ae05e903d023d580e620ebe03d081e981e8c07a545c3a2a7c0d5086aa4333019a41a7e067a0ff984858200a16e50b748acf049fa4270400890a246132309d11de089642fe0180417fe0f7647d303f380f4886ce43d7217350bd805ea03600291c09e204ad05e701798170e8d8f06df01be0085206a844bb8155008228666020f2343810f426fa40dc0f76473b81da01f4c07e203e283f380fc80c570c1507d14418aa057281520a710602166816dea0b80e1107e1461f818d10d6a8666035c035e841688d7e06d781b70127e247e0c74870807178541c16dc8612496ea301c0c9a0645465f016b414be19660b58109c1045216680fc28c3f031a21ad50ccc06a8035c035e8212482623ff68aa640e505b9431d236bc2144891f4326812640c8a9ffb465f0297c0aa4065943020b878200222590d9a86ce46cf2367d2f8e8d7e036001b081b0e0499085121b480daa0e16023d216e1169e08c743f0a1048187e1ffb4204a553c11ae2c7e1afc1c2240a4206328150ccf0d230551381b0400447d260a83e8a04094227022782c7422590d9a8d9f46bf0361c0db80e16049fa80592144859a05a785b885af82259127e86cd46bf06dc847d216e50c748aff054f880d11afc0daf048fa1264406e85c006430321c0e80077003d421ef940448c57061f818d10d6a9f244333021ec0cf0121640661f2003de201783669fec847d218e90a3a073503b101f080f428f6f462b830fc0c689f1f435b222d812be0ccf034704fc82dca17000e80077003d421ef93e3a0c57061f8634900ba30fcffdc1ee4f83410011cf4076a07c701fa00fa807ea07eb8608818ae1f45049fa16b0381a8aae02a899fd82cd024fd18ec909c085122259184e865406cfa5d842dc421f8242c100111f49f3f0ff907fcc090a844d044f058282d29f73869fa1a810ccc0ccf035c01ad8f9cc7fa9112c3a5a0b72863a4fa307dc43ece85e805eb817a43f98850e028c014680f408f5603d081e981e8c07a803d2a315c187e0b87435421aa90ccc0669035a81ae818ce8cbe342f1f664f3f9fc986bf06be82dca6b640e900e9f03a881d501d5c0759039483a9d170e8a9f035421aa50d548d5646aba1998199e0669066b019b019ee0d2e069f81ac40d22067a03460335c3f508d7e057b1f968200a1b441b4e06e106f3811e5134e84d4425f01074118e84f9027f027b8151e8511062b814b428341001080288fa47ff01af81b5e091f424c812150b4a1f73074f227b83ea00411441f0102510f6045902b822c190bf80c5f030e018c4184e8bfe438ca14980d84092646e3029b8134e84be0a0d0c3f022d0b06863b214800a4207d203a821e890a340a8f46f3a696c37ac7d90112c1d32130e14223cfe1f0e074f81d440ea80eae0753a2a7c0a227c1a0e329197134f0a7b0c6b0daf436ca35f80d8406e1036081c382e7c664608c004b9023ca369d0dac8d7e06c381c301b8e173e09a904cc3e8106654f4521998197e06b50c6b0896395f0678467b219980cd806b506bb07cb4af6c19953d148666065f818700d6a18da1bce0704038406fc0547c14c4d00432fc0c3818da08008c3f0f92018d9197e1e8a0f491e96835b27c75199e066e3d2b0c573db11f1d062b8634820021ad51adc8666066b019940d2a7c3e080086814342219980cd80665034b07a30204c1468d6cc1218121e1e844287014600a3408963da51822381b08fa42dca3ffc1eac0731075f01e840f4c0f0f07a301ea01e9e859a03d2a1e9115ec0aae054f87bac090a8678433d219980cd20d270355159f82d718128c03a2e1d1a4e86660d510669033d048587ff816687e3c16e918ec8acf02d921918196e522a0ccc19e20d08866c0d2d055129bb0a9f061f818d11adc8cd6034a9c0d820023ffc0e900e96074f81d440ea80756475701ca41d3c874c42cd03a9d1d4c8a9f061f817b818ae1822031a27a300d6a86b643330333c0cca066e03500102510bc1e95445b0159515ac2c1a1ffe0f5f43daa291c09e204ad0297025f8099a8681434121998199e068a0687813a9249e26fa0b748c764613a30990c10060a2deb09be4ed906828204a217812be08b6105f066d433721998199e06b8035b15ed821601568563c19950cd08666033481ad40d7457b638c2859a059b019903cfc88960eb50acf0e6e222580e900e96074f81d441d4c8754075701d640e520ea7454f8791838ca8d7e035f037580ddc06f106fb037e80e18071e039102b383cc2860a0af30401463b2193114ae05a905b721c291c2c8e1743610361c0d8a06d5038881c681bdc04794ef382a3d08bc08be0208a27bc340c8c17029aa738c577c100518ec8acf02d602d9816bc1df2438621c350e1c8e1e470fa35f80d8006c206c381b141b4e06de0370837381bce0710071781c940d920dde0379037ec1c7c06fc07238375c0d880479456701931114c0927022f01250117c157e4208a3a7913de083e061f828983bfa8c07060b8182015dc042943a7214d50c5a04be0cf901d310bdc04f00f01876c4184e9d700bed05590315017850c6886ae433306b582dd230990c2485e805d3818043044097b0e7581d3131f2134a18ec9d270ef3877a91afc072203262295ceed4369c08f284943bb505ba463b25cf8184e8c2643040173517fe05d80326213510e448d7e0dc3040142dd231d90e9885ee028a060883b481dad03262770d0c1005cd45ff8309d0ba80cae4392a1c991afc06c0035f01b50ed3416e9159e0c26430922e9c0b9a85da0ed8811e51b4e86d646bf0361c1bec0dfa038902b38d034333c687c2298117c0e9e461f9d8d8200a1c891c8e8d7e03610369c0d820479422f04118200a16e9107c040a0eae235f81b4e0dce0392811e5114c0927045f03a79187e1d7c061321849174e05cd42f202f1c3b0810a60c9a060103a6a291c095a194c027e257b52fbe1a3a159e06c9436521b000d840df7037f02b38e75c16e918ec8c17030402bb80e9c85cd4278075c0184e8bff03001d6982dd231d90c1a05d602ea01398195c074d43262291c095a0e46427e21b000d1c86c90667810a50d0404be099b05ba463b22b3c0d9006e506fb037e80e440ace03262751008f286d4436001b301b6e0726024c2221d0c020c274309232b90c10416a0b7488a60493822f81d3c8c3f0e9c030990c248ba702e6a2f1c2bc416e9182e06080577026bc0e9c85cd4214a13c017fe04be0613a1750195c8e4e46c381ba0e79c10050b748c764567838bd0e308719438d235f80d8006c206c381af80d9006e50378837d81bf4072206e781b541b8c06f605670193108f28a5704530249c08bc08be0abf210451d3c883e061f8289839be074c42f70608839d68c17030402bb8135e074e42e6a10a509e00bff025f013940e9a8a470256813f1099a868e466786828200215e10aac18ee4563a235810bc19fb0813040142ae810a00c5a14362e7c09a74cc898f8863b2732c397e8e2f438ca1c691afc06c206c381c180daa06f6070b011e5092a157e4c3d0b6e863b21c310e1a8d7e03600369c1bce1c654707011e50b64865d2afd0c764e48a7298395e88974d182249c092c0d7e023ca1c180daa85b24361019740dea2a3e1d2c0e9f03a883a990ea80eae03ac83a9d37b41d3218ec973e0613232dc0b64870647072383d1afc06c003628369c0dc20de706bf8379808f289a74cc8855f913ac14d618ec8896074b03a7c0ea20ea643aa03ab80eb20ea7457b02ab8153e171d03a625cf8184c9c6546bf01af80de21c73023ca1b550d8406f5038502db924e2892f2dd30c76424a82db90e148e17436101b141b8c0dee04d3a66442afc89d6032e053586d381c2008f2849516dd0fff044b07568b030309d2e74309a21b8091f47ff822591b3c86c2036a83f1d08f888bf03f4a2c9cded410050d9a8d9e46bf01b080d7c06d50208a117823e410051ffc0fff024306fad08c8046c024e81278112c86cd4367236791b3e86d046bf01b000d840d87036281af80e180722037801c140daa0e06037b038581c6c0411480981048151e9bf007f703fbc0ff087f9073f03b780f2c07c903ec81fb41e9e8a1f0e03811f108c2046003f4a702d0bd00fc7459386088153e0af60557056182dd231d9184e9b26184d040047ff8164037e88aff07e3a315c0bdc185a0c1102bd8155c0564458f210b00afc8409469f2335833546fc92c0c2cde184e9597184d0c76456782dbd35722dba0cac2d5e1ffc0fff086e06f5c1ff6079a03e703ee80fe40ff603fc21ea9342c859002cd03f590fcc8aae054f82bd8b8ec6d650cc810914d0b21668166c0d7e036e036fc0dca06e906eb01bb80df20df606fd01c300e2c071e039106ab818ec8acf056706eb03766089646cfa1b4136b88d870362838581c6c0b6e432a0c27884e02259184e8c2646cfa6c511b0e1bda080285ba463b26e29213810a2449f02d7c0b6008964367236791b3e86c003610361c0da406d5037b011e5151e9a00052b0195413de08c744d701849081405e20316818310a18099613af040142dd231d9112c893f4367236791b3e86d04dae229f80a6206c003610361c0d8a04f8036901bb40e0a06d5037b038581c6c047945b72195026848ca6030922bbd0c100abe42e6a10280bac09ff118f06d4436aa1b000d840705037a81c280e32134216dd0acf036726ab46cfc3ffc1fdc0fef03fc839f81dbc079603e481f640fda0f4f484902b3c0d7c06c8036e036fc1bac06ee06fb037e80e0c070c038f01c88159c1013044b21b391b3c8d9f436821b000d840d87036281c980daa0e06038881c800dec0e36023ca23dd0b201b0f0613a30992e741b14364306550326214b1181e06000b9b040142dd231d9127e8534032622ffc0b9a8bce02f3010a408228461166f0c76449f032dc151e86550c990fff02f4058181f8e840142dd231d9166e8461023102c1c0b08041144f786bdc127e8a7e029a01931195c8ba702e6a1790178e10a6127c1af445571aeb82dd216c5340c85e205770305c0c5a0429428604ca82dd231d9196e061245d382bd829e25c7618ec8a7e029a019310c0232ba153e1fa61aae2e1e12fe267e18ec8acf032b0b5687ff03ffc09981a80424c81218359a0fef03fc222590d9a9a2934bb0c76456786ae1093a049e044b21b350d9c8d9f46bf01b001b0e0722038281bd81c2c101305b722dbd151e865629fb109146bf01c300e4410130d0b216400b341aa74d542427099641b001b0e0705070b02d5c5b745cf8c74418e91ffc0ffb074383b9c0f3407ce07dd01fc81fec0ff707eb21f9931d08a9f02f402ab815ec19d842b0a16b41a4e8694434aa60890ccc0ccf066b029dc0cf006b80350035b825a8864542d2818700b00858a0c65109c34fd059a118f0ffe07ff8437820261a7707f7869783fc43ff834c6079a07dd01fc81fee10dc048fa22591b3c8d9f43610361c0daa0e160d2123ff80b2007e645571a61833204cb0d2f468f534ae8664044b21b351b3c8d7e036101c301b8c676e1ffc07ce07fb04370123e90de0809842451afc0da6044b236791b3e86c206c381b541b8c0e160c9ea17a03480047c424a85b887ff0166833dc3f5a1ffc109c0c9c86208341a1a1507fd83a1c1dce07ce07fb068b87bfc60882b0c1b341b4e60d621b8091f4248028783450685a280c404e0c748ffe02cd03f5933b08c57061f816b40b5c12d4433c233d90ccc066c035a835d818ce8cbf0c8b187c11ef06640b9f0605c184e8c264a83a35f80e445ba20e18870e46bf01b080d9a0da7036c983682dd230990af0861245d382f1c2fb42a3d127e852921450409446b98ee847d219950cd086660334834fc0cf40b0642d2848582370263c286c19980d6a18d2153e0af631d5040145678269d09a88c2746132301912de04e00208a2a3d131e04280263014d50c18893e15df173e04d3a413026a4100108028ffe07ff83fec0ffc0e8703a203b9c0ee80f3603e703e781f7607f207f303fdc0ff087aa4cc4a15400aa20a9f07eb266940812883e0cd801e150a34059a044b21b351b3c8d7e036101af80daa04114230847c82dca145408d01864431502e1d0d5295251aad0515042b860882b2416e5199c866a466ba333c19ac066c06a3034f81aae057e05c3a18a82c641b351b3c8d7e036101af80e180dc60200a16e9134e84d442640263c0b9a89760823040042dca3ff8329c0785428a8657917ae05e905c3a1aa10d5286aa46ab2355d0ccc0ccf0334833580cd8067506a3019e81a7c0cd70cb384b51094219690204a10b8114e239e10ae046811cd04004467012800b1a84714473215f9115c08570813040042dca6088158e88570217010250cca8668466ba19980cd2066c035a81ae81aae5c4a0a340af631e505b9435c21ae90ccc0669035601aa8170e8bfb174d05ba426881790083c85d50b9b0b66093104014c3c8269d109e237a112c86cd46cf2367d322c0d7e03610361c30f20daf037881c880daa0dc6037b03858123e9013047ba11e5134e845e0abf21254205c0b6e45af0535841b04118200a1100124e0411423ca1af91afc369e08028c764366a36791b3e8d7e03610361c0d7c06c806d781bc40e180722036a837180dec0e16048fa404c11ee8479424a811782afc8b6e4208a197431ee898f0263053582dd21349085285d605e385cd8c60a121831d8846402888315cc32463a10bd00561428898228200a2b3c31ae8d7e06cb81b340da20da703708225d11ee8479426a220d80888859a04b708c78200a16e90d7c070c044b21b391b3c86c0036101b480daa0dc6047ba11e509a889a742cd01074082288c74264812e82e6c10010b728ffe0c5022f5c0bd20b87435421aa91aac8511062b819980cd20cd60c2d02c7d3068058c469f819e81a7c0464046b0235c0afc9882096a210251efe845802d2830fc583416e50c748ffe02b0a349d0d28982243330333c14ee0538051301a700d4406a8035c01af01efe9882423202c7d0b1a86280315018c00afc864545c3a169017f4194621228d7e06d78247d117c0479481206d58547a19742d9461dc2124618e080285ba4237042451afc06be06d781c300822891f42200225d1b3c86c206e301351134e8976026405cd8c2d0b1f86d786131123e845e0220011e5112e86d543610d9e82dca351930548ccf05eb817a40d522e1e1ffc184f427a013d83d543ff80eb084f50e990401435f036bc0822891f44c78269d1b8c8dc743610361c1b3c06d6306b0e2f438ca38d91afc06c20362836bc0daa06d0048fa553023cc16e50c748cce466ba333c0cd80d4606ab81631185c2e1e0d448d4643330333c0d6a06b90af6a32fc31ac16e50c748d27434aa199819ac06a8035c035b82bda863c2e230c764613232dc0b6490920e0d05b94c0003d580f4a8c57046b02a7c163e86a24ad18d4682f48b878200216e50ac2856242f682178085850f6080085ee0bf821544153e0fd707bba235814bc0c57058fa35192fbc8ccf022283338204c16e50c74971d42b0a18540c2c0695431a233586b74225d0d9a86ce46bf01b001b5e0db7024c091f866786b682dca1a891a8c8d474352a1998199e0669033601ad40d520cfb0349012710a108a7b02610319d187c2e1e0ae085614697a333c34a410050b748c76456781b350d9c8d9e46cfa35f80d8006c206c3836981b5e06e5037481c181b7c0dcf038a01b541c2c091f42d9216e10c8c0cb70497012540c248c26423d22e9c11bc8c06420601028109e097a0277026bc4e34225918ec8acf0366a1b391b3e8d7e03600361c1b5e0706038a01bd8123e85b24323032dc0cba06124547a14a8603410051ffe15db0baca15200f1c07da43ee03efc081a0fa7457b02ab82ef0851a07a3a2c9cb8ec31d921228d7e06d3036bc0e44091f444b236791b3e86c206c381b540dec0e1605b7212540b52092f023ca1931151e853211bd0d871c2d0b6f4385238590d840d87036a8367caa6c16e918ec8fff0b9c03fb80ff20796079701f641f8e8af6055702c9c2e3a15a607a7a42451afc070c039105cf8184e8c264603815d5111c16f70f6b05ba42f802f982e6c10702aac16e92b1831da080285ba4b832253c12ac0957078f01e640f3a0790457b02ab82e180b270848a35f81b5e091f4b8e81e2109a48dc64361036780e14089744970b6e82dca17b80a2805614693a1a550ccc0cd6035401ae01adc15ed465f818d50c6c862a061b8b87828d01e2111ac0b2702f70315cace45920184e8c2642fe0541d180e0d7e06d7837f80e180722048fa2bf82cae167c2db50c1603048193117fe173618ec889646cfa361c0dec0e1605b7216a4125e064c432e0a8f82dd231d90a34167f42ec041300b9a89a74607837190c9886c2032a01c285b745a7115ec0b270b5ea17b82d9e87a8428d059fd20981025134f1027063b21bd81c2c0b6e42d4824bc0c988c16032e02a3d0a340f0f07a303d581e7e95a6044705758200223e90b72863a42b0a349d0d28869543330333c19ac069a034e01a880d7006bc06b7015d50ae48936054b01598163e858d430b018a00afc864542d201870197e0636429c065182dd231d91f4c0f1f03f203f380fc2967d02e6a2ffc0bb006000b36219310f5c862a060b03d9d111c053004ef859fc0f4885ea02600178509d48d5e43348d16828d0409426a459bc63b410010b7285ba463b21528155c0ab7078f81f901f9c07e14b3601735181e064c432a148c82dca18e918ec85ce05ff81800170e864c43d721aa10d548caf0333019a41aee06ba0322a16900c380cbf0527065182dd231d92a96859a02d4022fc175e0b6f42e6a1c25181e06c0032621c040ca42c3a0b748acf02f4058d12a96859a02ea82dbd0e108709470b235f80d800d8706d781be01b3e091f42aaa110044bc31d92c58870c4a7e235f80c8c0708096e8b6e8200216e50b7496060aec258150a1c0518028d01528155c055c055b83c7c0fc80fce03f0a1e911eec8592062b830fc0c6886b5435b21998199e0665035401ab408128b87425881738174c85cd42fe01788309456002dd457610a1c05180af2a2bd8164e05614693a1a550ccc0cd6035c035b8112c8d9f46c38385816dc8b47092ba15982bda8cbf062b863582dca18e92bce0645430a8185831a432f80c5018d60fc28f7642c9030fc18ae08d6031a22c7d0d6a86660d45040042dca1524abb42259080285ba463b22b3c0d9a86ce46cf2367d1afc06c003610361c1b4c0daf0372837580e440dbe06e781bb40e28071c036a81bd81c2c091f45b7224b8125e049502d482a3d08f2864c432e0299c0a64061244d78237909f00ba7020501735180c862502f8027190a0025ea0b72869a469b21998199e0d270354815850bd20bd7170f0b1f42b0a438435141948175c301a0b748c764366a36791afc06c20391038180e400b37451b856180b9a85e50607831bd0ca419320b748c7645d702ffc18de865a0c9905f205ef85cd847781250547c1b000d9c225a2314343a175e05d5184f148b16df0fff054f055b82ab08f2e4aa581e49153e1e42080285ba47ff815380fb48fa7454f81f550b340b6f438421c251c2c8d7e03600361c1b5e070106cf8247d112e89272a7f0fff0a9f22ab81f8e954b078f81f901f9c07e1455301548a20c11f1124e225e0b340b6f438421c251afc06c006d7837f80e02091f457f022fc0b50161a29b81517460383ffc2a6e0fc7454f953588490543063b4100111f48fff07f701fe40f2c0fc742a882c9c2a401087449b0111408128cce43352333c19ac0d46069f015f82c6c34d91a6e8ccf0334833380d3a06a906a3815f8a4b416e91ffe06124613217a0174e150f0a4b94f6863b2541d1afc0daf03910247d0c9885a929190c76456781b340e080708044ba2db916de892e032a016685abc1c310e1c8d7e036101c2024e22dba1ffe0fee03fc81e582126040042dca16e91ffe05cd47e3a17680be00af602a801544170e8f4f43542355d0ccc066c06938335c0ac8842c081304004200a16e50b748c7647ff82b3c0c8c14870a4603fb80ff207960a470529c0c248c2645d383f1d0aa005510593852d51afc06cd07138225d180c844202208247d0db286c2036081c38082285cd441f01768a1ec16e50b74870c02e6a1768170e86a946ab2333c19ac0d46069f0315c0afc16321ffe0c07060b01ed5111c1087469b234dd199e0669066701a740d520d4702bf05259164e3f1e080085b942c6216350c54046a05c3a2a9c204c3ffc153e3f1e16dc90271c2d0612461322e9c60342b3c28f88d7e036681c100e1012dd444ba24b816ac859a16df0fff06d781c301c9e091f449701254112e8d9e46cfa1b081b0e06d5070b0512c1fdc07f903cb03f1d15ec0550059385181180e0c1603daa223827b215d60b7285ba47ff81849184c8ba702e6a17680be00bc605c3a3d3d0cbc86a9428a014b414fe0a670667811e527c41ed616de85a802c805088284a07e1478f81f901f9c05522873040042dca1570156e040945c3a335d0cd8355e0b7285ba430923099174e05cd42ed017c0178c0b8743d2219790d5285140296829fc14ce0ccf023ca4f887b3c301c182c13db1ecf0a9f02a801e480faa079107eb81fa80b5c0aae0a08238bd1c6c8d7e036281af81b5e06d0093a140f89ea140d848fa24b844bc5014281085a9086e091f826b09b6863b2423496ec35f8391416e50b748c76432304b751afc0daf03860393c123e892e024a8225d1b3c86c2036a84f780c248c2645d3817350bb405f005e302e1d0f4a865e4354a14500a5a0a7f05338333c08f287b443488119018ae097e0a110c07060b01ed1111c1087462b823581a6e8b1f43348d47893a21af91afe86c146bf01b000d8406cd06f381c101c5c0e47274d08fa48280415820b21077084b2426422a01153096a213d82650133009dc2492824902dbe20a68af609c8a49d10d7c8d7f4360a35f80d8006c203668379c0e080e2f07170391c274c85ac25a105ba463b22db916de859a023c04e580c989271432a01958184e86124547a178814cc183218ec8acf032302d5d125c112a080088fa42dd218e918ec8acf0996a2cfc0b58048545b722dbd0a3c0a3f078b82d1c0b20059a07c722ab8213808964366a1b391b3e8d7e03600361c1b5e06dc038601c580e440705038a01bd8268485a904978193125c805614693a1a510ccc0ccf0354019c81a5e06a009a7217f02116856c42b884d3c184c8ba702e6a30190bb404d8083fa21fd0c3c0414160d12ee18ed05ba463b2309d0c2485e2060381970182c05cd4547a3d9917cc4ba60b748c7645678247d16ae8646032a01958184e861242f10183114cc0a8f423a893f84ef84e984c3040983330690847d23e5c1fbe1216155c4c960b748c7645fb02fdc309423e91cdc073e090b08fa431d231d9159e12d005b722dbd168e059002cd0427023ca0485428f028fc1e2e0f96063f83e3923cc85fc032a04b751afc070c096c222590d9c8d9f43600361c0e0a06f605aba24bc25c805614693a1a510d2a869643330333c19ac066c033281a680d500d660356835b80d0812e706132301c0cb80c160547a3d990a341196427807a182dd22e9c2422173618ec85e802f7030990f42865c028d0a8f856781b340e08089744970b57863b21c300e4411d90c9908fa47ff01f380fe4121611f4863a463b249f0090a8e6e078b83e5818fe0aae0927210a808681274435f235fd0d8286c446bf01b000d8406c506cb81b341bce0e270717838380db20e47070f84aa90b20059102dc23e390b500b4f213f0c764567815891a4e8694434aa1a590ccc0ccf066b019b00cca069a0354035980d5a0d6e034204a440b64864c42430112908888601231305ba463b22b3c196e065d0323016c0184c8612448fa17a0174e05fc02e6a30190a540a8f4908811e01f1c85a80b7108fa431d22cf80b42073e0557126e8717a35f86d7c10050864043408230c76436c8391c8344100518ec924e4215010c808680411435f21b051afc06c207178391c24ae05624826a16400bd005b84613a30990ca80cb70c990d27434a21998199e069a0697815c90ad88c07213b109c2485056d434d21998697423e92486859a0829a2a7c1f1c07e8090b10d00b7108fa431d245590b20059a0829a2bd8155c11e50242a1478147e0f1707cb031fc1f1c922943330349c0ac285e80613a47fc61341aa5199e34da0b748665034d01aa01acc11e642fe047fc184c85e805d3815850d288695434b2333c19ac066c0356835b80d081211084985cd832e8a8f820023ff80bb405f00842a1e850c3c0ba6428a012c40c6c8409453d010b0133e897f0211030382bac16e918ec8c07065b843780c988896432a82ffc0c0206cd46cfa1eb11afc0d87038301c300dec05b242e6a24f80c120a8f47b32277c8cb4424c8c4c23e90c748b3e02d00168423ba056c42fe11688697219980d440c570b1908fa42dd218e922de0485428e81478147e0f1707c7246250bf80bff0300817350f5885da08dc830990bd005f002b0a1e851a4e8694427881998199e06a806878421512bc26de08008c070306818241ecc89df08cb0468d0ccc0665034501aa009d29085422302f5c08128561421f01a510ae08ccf1a5f0d0e069381375136e8561443d012b00bdc089743d0a367909a886c21b8d050e028c014681ede87a1462b830fc0bdc097e031a213a10d6a86660d15040042dd2309d0c2485e80603817880ac285cd4693a173817cc066603d0a33980d3406a2035401ab80aea9085431502c7d0bc284210260088f847d218e90b4005a1079301fa122c80c274309217a0180e43920b7485fc05ff815b10b9a8d2e434c217680ccc0669035401a84210a861e0b0105b8484982d1c8a6c23e90f1a0794090b08fa47c303ebc242c414d11f485ba463b22bd821b811080242a3c5c155c111f086f019310ca80b4f02d48309d0c248f8e448fa17a00bc40591024f017350ac2889642e702f981a4e869546cf21e850ccc0cd60361014500d500d6e036a8421511ee862a028c018d1187e3dbe18ec8cb702d80436d184c891f443d017a0092a05a8044ba3e391b3c85910361015850daa0d27423d2199808c806a2062b8b1f847d218e918ec85a002d082ab821da0896487023679196e05b0036101849123e86d502fe012540b50056c423d21fa11a5c846402c8819980d44163618ec865405a78309d0c2487e842f40301c0b22057242b0a1a690ccc349e18ec864c444b240a4391442486d7c31d9196e0c264309217a00bf805704697a333c0d280b270ac308fa485d812151cdc078d07c303e5c21881053454f842947c74335c204c100518ec8432021a0414d08228a9f0360a42b47c74100518ec873e03ca03ebc1fbe10a84219010d020a68411454f81b050fd086c205a7816a00db20e47213f1053454f81fa1169e05a80849031d91b5e0722048fa16c0326417f0309438d90d8a06d0112d08fa476381db4242c23e91d3e0754090b070c46bf01b3444b424b848fc1540155e42161afc07220c990b6e45a3815c115ec414e0aea85680aed08fa42dca41fc090a8fde07f38b8782dca3e581f3e2e1e0b749074455f21820178e309a11f4859e07c78485856782b380b748c764577a2d7820cc064c4613a309917fe06080b9b064c42d4891f82dd231d916bc0b5f03262247d14ae05a902bc218340bc40cae42ea05cd847d21f400fe8121611f4851c03e40485847d21f880f8a121611f487c203eb0485857b0ac68200a16e90d7c070c081f01045106e0976044ba17350da08bce0362838d8613416e90992089642e6a1b410bb006c5071b0c278200a16e9131e04c80208a17350d8886c51c3f0401426301045112c86be46bf06cd837b2361c1b3e225a1b8c86c206cf0896822084118200223e91ffc07ce07dd01fc8081284854334219a433d423e91ffe07c903f68485863b23ff81ffe100807f781fe10ff407ca03f7019800cc4193218ec8ffe0330833180cc807fe07cf03f981fee1932

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18240 22335 == pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18240 22335 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩, ⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 52] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 3 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩, ⟨(m.bitC 5 0 1 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 2 (by decide))⟩⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 18 0 3 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 4 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 2 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 38 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 3 (by decide)), (m.bitC 42 0 4 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 50 0 2 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.conC 11 (by decide)), ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩, ⟨(m.bitC 2 1 2 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 5 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 4 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩, ⟨(m.bitC 38 1 2 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩, ⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 43 1 2 (by decide)), (m.bitC 43 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 51 1 3 (by decide)), ⟨(m.bitC 51 1 5 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 3 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 44 0 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 55, 65, 77, 79, 87, 121, 142, 155, 193, 200, 214] := by
    by_contra hno
    have : (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : assign p 39 = true := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b39 b43 b60 b71 b77 b96 b100 b107
