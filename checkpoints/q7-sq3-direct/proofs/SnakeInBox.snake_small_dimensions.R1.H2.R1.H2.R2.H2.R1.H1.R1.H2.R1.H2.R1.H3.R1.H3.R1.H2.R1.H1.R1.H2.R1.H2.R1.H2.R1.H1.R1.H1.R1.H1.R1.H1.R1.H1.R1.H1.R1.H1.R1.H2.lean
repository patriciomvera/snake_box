import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 78624276406403) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119309428007063)))) (.fork (.fork (leaf 101715094446217) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 12550660251)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 103915460059277))) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045)))))) (.fork (.fork (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 56630687883271) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59929625468997) (leaf 59928551661581))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 114912724033677))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 141302345490653) (.fork (leaf 123710025179297) (leaf 141302345490641))) (.fork (leaf 123709890961569) (.fork (leaf 141302345474257) (leaf 141302345441489)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65428391780451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 66528037642281)))))) (.fork (.fork (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856946225) (.fork (leaf 62129856716849) (leaf 62129722499121)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4260105))) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292897) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4342103)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))))) (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3c980800849847ff974690814046a049d839ac0ec2076803b503b980ee88776077916a2113fe0500028103b291d8e8e9f68d28261c0ed8d813459582dec0b7971ce0f885c1545b383c9c0e880edf07ff973c91d1e07d607d701fe11fe40ff303fd03fd8b51089ff0280014040a04054c054d015200a940f6243d323ad9130e51a503f02170016f60b2b022103c290fe0dc8b6e648293c3dd43ffcb9ac8558073f01f000fb08fb303ed01f701f745a8844ff814040a04054c054d015200a940eae44c394c7515dc05c00221146910f0084742e63dc2a8651a3f6cb9948c62031902f18b5108501054d015200a9442de19355cc628c504742e4636cb020041f480800dcaa474d8201810165a8844ff814000a020502054d015281cec8e734733a261ca34a07415a71a1d0528c20b7b02de01108b9168e8a6d300746ae44a3e5c1f3c5a884271027fc0a00050202a602a680a90054a07aba1e811d5689872e0d03bf9a34a07c25f1082dec0b780b2b03e323e3db916d8d8052783da9b04f443eb1e4570534255c1a28d296a2113fe05000280814080a980a9a0545815200a9407de45bd816f0b8de53cb03c403be90ef88ea245958110869b84c74217fdc46ae3581d691d66875cb8330987059581108b8c487fe03d923fad1fc6da66b8b75c5f47f7b70647f3d7154b8b607b06e0c8f5f9a6e07d4c3ea24c74080790bfe9f342aa8149e5c34460b87c791ac48678069101a68b86eb4dc263a171181e96d8d71e95040145e1370a58580099b02671600d7d8c082645f321b280ae80701070582b6c57f41ea90f60dc1b74071d6044c9170adb85a07aa47afb609cbce531d085ff70a61e94d8277c41040145e130b00b00686ca03750381c1c1604e844dd826e817cc882645699f37832153ee82e05340ac6b87c7d3e3c58277c3f5bb107ed83ffcb8108748077383cb80fac0fae03fc23fd8b5108502b55f0f27076f83ffcb7ee0ff707fd03ebc0fb05bf80785b6d6c1d6edb3007ff9603d08823f0a122d6df2b7d65bf343ab2140ad4456a210a040ebb075716fb1a34a58b51d5f5ba91d450401422f0261cb7c08822073f81d38b7c2d1a52d370742add48e6e8200a2f0909c405062d4d81001b6fa5bc7455902acc1efe0fb607db82028178e0f9f6d44214001534054a03d621e85b716852a2dc50effade2b46943e156ed50a440aaa054f82a8c0a540a562ddb96a210a005bb32db601e05183d41160c605b6c0f115a8842805bb2a8d28fc6a8d2da92839c039f81d1e0e962d44214081ccedb7da743040047ff96df10ab00ab20559839fc1dac0f1f07bf81f581f5e8fb207db82028178e5a8744ff814000a020502054d015280f5887a143ab2261cb6fa0f9f6dc5146629dac2aa8183c0b732735213311a3e867806a31339d0af48b22021610b807d142bbac09c1005b64c852205538155015540a9f055183c9cb6d8882304a303bb81dde5aa12dad875083a216d68b6ce8c2b2dad8ebaadaf36d8d0ffc5b5b0ebd5a87428103ab8b02ed1a5b6b30fff07fb83add0a056a1a08bd6d5eb5108500aa4f0fff2da923eb80ff08ff3b561040145e123ffcb6928ab6055b81f000fb087dab5315aa947c502f090ca4db2f4615818601864061a0339146940fc4844205958410d9dac06ca06c996cd01ecc8500b503040144fda22cc303e209a15dd4eeea34a581307e3c342860d87c790d60ba034677034bea1c56a2513fe0500028103c9c1784865247ff96ad917c40c2b030c030c80c340cbb032f01d301dde0bd702f701ff11d748f6643d42db31130e06ca06c981ba80e404cc74d4d0305cb5de07e2459587d4c34248da7436a2363c1b240dbb06f103778b5e88aa20553013f109cc278ab5be1f5c44fda29b8207c4522189e0aee216a230a916dc0ceb03fb36b7cb58edad106c787d4c177e9f5c46dd81751ca5c2a780a8242c92d5e2363c1b4e06ee2b8482789129484e6036f2803d1b24378eb58e8d8f06dd8378813f684fc42320116809cc394ba347040146d381bb80df80aaf6d5f8278dae14273a0802899b027736cd86dd837881294a00f444f0139a8d1c3ffcb55a8748077383eb80ff08ff62acf146943f043ffcb54a07d8075bb46941ffe580f42210fc28200b6a7d1046075068d29604c76d41d1008028bc26d4aa2ad8156e07c007dd1572d15dd4c76a34a5a9103e10192ad47d6005b02154a61f8e0f5b47a323abd130e5198a7550f27b50f07ee07ed01d101e4c0ede0743819cad3a569fc1e4d69d608008fff0204039f81d248e9628d2969a8a742da6e0e6d0ede03e9146941fb607de476f969aad364170008836006b1d458f028c50916052703f5c1fb56992149e33aa1eef0f260a31213881d0f694e149e5a54439e211d01afe86c04240019e819ee067e0344021b9a174293d9c5c3f78b1648b672ccb2358d19e6068a0901968f4b4668aae02aa02aac130e05dc02ed02ec81d5658174757160599d41665616ce58b46ccb33b440d608d664d7f833b819ee59213e4359d707d31592116ce58b46ccb2305c0c1854630358235891ac686b246b3233b80cf00cf3033d033dc1a160d2f069d035ec1a440d2a03450349c1b0c0d2e067b0480cb422390a2cfb5a0d852783db916f605bcb35559f96cec03db9b3c2842c2cfd167f01eb684dc04e9a37491b1e0de6037b0283c7db88c7b19350ca369dbd3aba6730400ac0bb46010859673a14a459ed2c0ba2dec0b7859ce4759a1d6908595326b3b00f6e6cf0a10b0b3c886ca06c981ba81c7720d61cb6100f27a78f4682002fa251246d36907dfa6bfd08e408e70b2db3cd822159ce83e001f09b0148b7b02de02d9c0f8c8f8f6c6bd996acda81f48b168d99643582358d1acc8cee0679833dc0d020d0b0345033d8240659b645bd816f0b3720eb36c6b875aa92d93b449dd950321fff64c608bc59a82c5a36659182e146245bd816f0165654632c7b83dc9b1ae3dce08008fff0559015681f5e880a040787c8d08e80b3b46a9a1aa919dc06780689033ec0d0c12036a271f1eb169065247ff825d8b306865c074d83bc81f360fb707fda1e21b002898705bd82d9c0ebc8fe76b8cd8b487ff965c51d1e0ee603e401f580ff08f0a6b292261c16f605bc0339029381d6c87f043fa33b4675743ffcb0028b672cb0a14b01cf6076807bf83e4d1dfc898705bd82938b1688eab676887c68200212611ffe595342050235811ae093b03ba2d0bc1d7c8987074fa292a77ec126119468fff2ca0a296814b60e7a03df03e490efc898705bd816f01d548f8b47c7229289df05e761ffe591e074903ebc1e1686722c9803dd9148e58b46c94950191d6e853a2165b54207b1d64a475bc3ffc99e886ca06df10b2c1d6e8a4e2c5a33b443e3cc8a043582359919dc0cf703408342c19ed3bb20800909244c39542816f605bc06dda36f91b7e8d8f03650365c1ba40e3b267a0685985fe4c5704e9a2698b1fa8a4a2c82a204c0ce563f20ce404006c7d22acc0ab407ac47d5363187b5c1cdac78429281ce658b46a318cf243aa533d19e6406ca06d5036fa9fcc369daa027dee1e0c85c007d31632cb00287d6b18f04421e9b162ccb19058cc2c719638ac5b4221877fc3e98aca4d8b902e0122859c88867207512292c9d209f1e43582358d0d648cee0679819e81a3c0d2f06bd836181a5d300e110c3c3a09480e6e42e058018443078887fb58b9829d0120098bc8d5646aba33b819ee0d0b069d034d80920854e428553fb87ff83b9cb0241fe21fff4f02110d6006149d62c6110c3afe1f4d594a0ce451a508f9047d428c4d34045e121949b11a85f20633831a81974434e03af21108130e0b2b0283160050b780b7b07f7a3f9d9ddc53d107bda293c85f807b45f6ea37b91bde8d92036501b22c01c3e98ac9085bc05bd961c49d2c075a475583acd9ddc1200275534f440ea88a4f0b8a933d129844cf44365037ec1cb6100f217e03a9d14fc0aaf429958278329211780a0c044204c382cacb0a4853005310298c09420cb607c7a1f199ddc53d107b52293c99e886ca06d501bc81c9608d26c2b90bf07abc137009f888b3244e05974b35419c8149c11f208fa81fa9240012032755210b00a0c584445550403db0787c3eb06e8a522b79160a4b05e0f4b69e8960e91cb6d6f00e5d0f3e667a2447ac1ac7c3d7bba327a99e886ca06d5037ec0e280e2f9e4d0a6a04cd068590d9458064bfe97b7a63a10bfea04c11d0193c8d7b435f21b0119dc0678067b834ac0d300688050da287909209d6e447f4308a8d28eaf86df01c6821242efa088560061e1485c0aca504420ebd0fff03fe03fec0ff058001f850fff07c9a1f301f3d5c9608028daa06df1f9a86d5036f8cd443f78ae2e07c407ff95fa517a40bd3074d01d380ef00ef303e703fe9afda573543650396c201e56dd69dc56dc84ff81408a9a2431a1d770fda033903ffcae4457484280014080a9457d4074983ba81f260eb747a723d8dae6a86ca06d5036f8859642c04cf904016bc415ec5111c088f02240251c1cee873a439a2233d90d0098706d3a1b511b548dab46c7836480d940d9706f101c700e480dde07058c1d91c6c42ff02c021605153e0aa32bd635cec5dfd5e60af5a898703a854d1876fd7a685e1213f1139609bb04f1217e85f355e8caf44c31a1d47431a0ead431a073383a7c0eb08ea64753b2d7590d0052a2a9455e2832923b48094004a10659832d81d568f5743d035cd5130e06ca2a41a36a885feba5234250b072bc221cf81da53b82aefa8987073381d581d46073403a854d58200b5d68a49088db03b103b581d96876443a82fb4dae2a4868117e23afd1b4e8daa46d5a363c0d940d97038e0382c1c6c42ff02f021605ae884eaf45c502aec672a1f1e423a0167951221ac20802888e0447811201cee873a439a28bf11b4e86d446d52363c1b2406ca06f101c701bbc06ea854707440743851891dbf5cfe1784ce9c43650382c1c773b7ea49057252ac383c9ab9b42f090ca48c4f03370182031341f4ab9a4364eb8ec10010930d620446b0235c1db6b9c029daa1488a7c456586af1214a8097c48599dfb0768078d03dfeb29427fc14140e731a2083c4ab8dc382c1c7759460f420764ae310a4e9da3073aaccb0590076fd7148295564b87ff95990adec89ff0280014080a9456e92b7c95c0c3f6426e9a6b4100514dc089e1c3636cd836633bc65d6c2cac0e680ea303ab0399c1d3e0eab03ae15bd4aa003a8a1ffe0f9245958eaa83e256f484c356d8ab7315baca31436f91b7e86ca06cb838ec342cc2ff66e70b2b039a565887ff83fe916563aee1ffe56d945e902f4c1d34074e03bc01f381ff4d6db2b140f0f84c310faeb6c43c9ab6bc14aab6a41d101d0e07d2ad8953494807a1cb11cb48e5b472f2363c1b2406ca06cd01b681ba40dcf06c9838ec0dc11d421ffe56a1477583e5c1feed1830593819c81f9ed58622d701e19130c052a29a4a403d8ff64e650396239691cb68e5e56328363c1b2406ca06cd11fc10db40dd206e78364c1c7606e0060bc74f8200212611ffe5665446b811b00ed007744593819c86882567a075f212f8149c568742aa0293c98ba87664f8f21ac1912e8cee02a2034bced0d59f521248dbe46dfa1b281b2e0e3b0d0b30bfc98ae3b1e98ba8c172a9352bb848b026180a54534960a1a1cb11cb48e5b4397239791b1e0d9203650365c1b3406da06e90373c1b260e3b03705627ab29146283a203e2828c48ceb052b1595113fe392007930d4040fa43441aca50ea303ab0399c1d3f594aa76ad3bf21250fd7ac9142ff29ee21605154e439f4569b4408497a1b69aa0331861f1407de452595909130c563e1e0d563c2b1f03c190a554f12122c55c9aa510aaa02ab0403d0e588e5a472da1cb91cbc8d8f06c901b281b2e0d9a036d037481b9e0d93071d81b80ac4e8916ac3b42ff1cbd93bbc13a684ea662b9200c3be55871122c07de6ae4d529ab0c21550130c557c0f0356052abd03eed0f02b9a51d31a1b280dd40e3b0cfe01928a216852a2af6358190aac100f6166533fa2cb5345827101928abcc510b43c0a14a8182e1f1e43582358d1acc8cee0679833dc0d02068a067b157b1164616141ca0a10b0a5ea16d32a930f5b8757b4f39088005062762858a5e7c55779154e0aaa29e09577598bad3b9460bd3deaabf55cc8651a14880a54431e662ea3c1d90b21f1e43582358d19dc0cf306bd81b101b0c0c9a618e99e9a2cb43f687572261e19ed55e4ab2c559e2ad783e2898be55b64555842491b7c8dbf43650365c1b260e3b1cbd90bfc342ccc571d4d55b40b8ad2509cbda364d0d940e5b0807d3cc829102a9c0aa80f8a29f101d70a9b4842c1cbda36391b268d8f036501bf01c640e5b1c9dd4aa832922e18170e0eb644c382caca8d8d502177704be2ac6a3fc8ab228b23a67b07e6459393b819d7b521e0ce40f8a2ac2356181f9e8b279d690554aaf90b232a8896eda92d94cf50b20557f42aa557aaabe557a8807b4f1dcdfc2aac87eb521275b81f9219468c620319032ac0f9c07fa05e302f2c194e5568296835519097c0aab1d6e03f4916474f3e0a44055405278eb701ef48fd24339014e8a7c40ebb425f02c8caaa491e1433b233bd19dc067806bd81a681934891b0a3553b629d9b0d900d0286824677019e01a240d33034c121d12e2d4602a5a084be0339154c8212453b55d6e0403d1fa48e5b439722c8c149c4f2943650365c182e0d93071d8e5eea95436f91b7e86ca06cb8364c1c76397b217f93298d0b429381f4c07eeaa4953b55c89c2cf8651a3e28a9965503430b030b81fe407b24503953300eb88502025f019c8aa14448707e7a2c8c0c5c8d7246bba33b819ee0676068901a1261f4155021248dbe43650364c1c7642ff859d0fd7aa010e32515342ffaa6a819c8a9d885540555842491b768dbe46c781b281ba40d93071d953c48db4e54672a2c2ff059390b3ca4b61ebaa9c6c487262eb496ca8c607ae47b7a281c149f494668c454da262f94ed51d4e900f662ea396d182f0b42149e0672263d34f88a8c61d5213fe05022a6894f8875941550130e10926968b3a607534261e9f1410b00885531e7d1284722deb54c342ab02a9c91454f1672f68d8e46c9a363c0d9406fc0719036f81cb654aa42c802c9c4bea0fda277c83f5c201e53b54527819c8a956075847b7b518e3395496c75955210a90e14bf4d7d04469734a100f21c090fbda7720a4f2a4a214080a980a9a03ae01d510eb48eb359cc05e5d2e247c7aa91c875c47f5a3f8d1f9e84bea78d067219cc112993e3cd4631f44a11d07b941949170c0b879d7f0aae7975547546c721b21975a8d8f06c902aa81c4c0e32071702efd0bc085d66a398b9f8d09244c29ee42f091b1c86cc46c7836680e08071e72fd04420595814189d7e8e32438d2363c0d940d8ea7b904986a0e2307c3e3c860c060d832580d608d6246b1a33b80cf00cf30685834bc1a740d22034d01a28240654372a23a23ec1234093e4533015390a2c286e0800d43f42a201469146e850a026d2108848f410010930854e453b024f911c6091e5c08464f829d07c7918360c960358235891ac68cee033c033cc1a740d2a036301a281a4e0d8602a721261194690360533032bd27a0093e44eb0335d12d427ba3e3c86b046b1a33b819e60d0b06bd81a28240654106a032146064d412610920d406453b1a928f9083efd75b83f2e1656044228c4d3ec8651a7c790d608d634677033cc1a740d7b06c3040d83e4032be0900064221fb0714071781c681cb608d24469a403ca7d4893f04ad07e82734511a42ebe7cbe3ea61f51a7cd094a453f825c89e362abe859e86ca06d5036fa8c642cac0a0c0442276e53da83650364c0802d3d41785040145e12110820a086ca06c981ba81c160e3b86230480023a4401a62953c8876d14f24757c5c569dac2618130e3a8a0a0d4ed6141545fa9d40396e16474ed2a7864596a76b109267500dbe84430f0684430f0b83702d1d91b340e5e73530fff28d28fc29e5d3416852bb94985339dc5a651c504832553aa85b5d3ad8463a2319211c044a044b0115886a4f98c86c93bca13ac6672a692842c29b201f100ce40f2603f703f68a73f4d1a08008813a3e10aee29cda14089d634daa08028bc269c421560156c0ab7073f01da8a71eceb1692d822183c043e8d164e4eba61f9a305c0d940e0b15f753670743810010930d37a42050235811ae0e9f675830fd9149c3456677e486fa9bc111aa1fb54da9164607d2233627c790d608d6346b3233b819e60cf7034081a2819ed0efa72770fda16de3e4609250b2b1ca824d5a1f9c100517848412026201318131c073803b083c6c1e3e079a079d146940ce40f224221022180ea48ef7692d81e49888c4eaf61f9a305c0d9406ea139f0f27079314c6c0fa54d0208bc0502033914cd9a67051a50fbd0c17265204ea9dc8ae8f874743abe67631f1e9a5693d407cfd4cc9695a0eff5cae0f9fa8d283f0c0e82076c07e301f040f02d10b460b8307c3e3c87a466722358d0b200cf3052581a282c284cd125cd0f5b82ac146943e842bb8a55052d507d3149410a04067203e203f680800d303440983a6869c49f1e460b8307c0d60b9b1067703a1919f406810591ccd583e901fb809c4448725aea16401dbc0f5e5d1f0e8e875cc96141d5f320d90930860c060d87c790d608d6246b1a359919dc06780679833dc1a7406a60362034881a540d2706a58361819ec09d625ba22a28151e42d965a124f410c5008ae066322e3849f419c81d0e52cb2967d250a62f91bca62f8ebb8200a2f09156c0ab7a4bb0502025f14b090ab0076a07bf03ecc0fb8525b984f52ab03e913175182e39b107ed01fb83e3c86b046b1a359919dc0cf3067b81a040d140cf6076f1496c23c207ae65aea1641d5f41ef80f940f9aa53b09e7294ba39e80f7c0f7e03e503e68a53cccd74281529da921877e8527012f898bac40c4f8f2466c69d410010930d26a42050235811ae046c049d01da81dd607780203149100ce40ebe69290293898bacc5f060b818303e3c8e9f6167a1ac11ac48502025f01b2819dc0678277ea34e81a44069a034e02dc816de0c96026d01dc11dc6a29703b3229fa418410051784d25742ac02ad8156e0e7e07d981f70984e8672292c3496c1d5cb4bb2c9505020591812fa62b549043c043f68a48807ee0743949447834307e63d5493c72772d760a0404be2924a164016464ee00fc907d2a48f0b079dc14b5d538bb312662b424586af88c17a433523745e781e681f6607fe03250d5f1a34a0c17290c8fc3a8ff03f781e4e0fa603250d5f1182e522d2910a164267241001102c51a503c82e6c4859e86ca06df037ec0e28071a29060f12a90d2e57073a88f9f6167a1e91160f4862a416b9b1a42706ca06df037ec0e28071aa41942cf4365036f81bf60714038d01e91975b31961d0e04e228d283abd0ed80502033907c790f488d636668a33cc0d1458521e4c0fde28fa215601e3e42e01cad83e891f3e8b2272df51ef439c039f872b651a50e830f2728f4947a872b651a585f551a5984f0b0707d30e56c8c9a8c172167a1b281b540dbe0372037681bbe06f206fd838bc0e340e4607258396ca384487f452581e913e3cb6b968cb229b8113c06b053d8829cc5a04a5884677146f908e00992069782a4850f4e40094ea07a468be5196a326ae56c182e42cf667221b281b540dbe0372037680de40dfb07178392ca34a076c07a3346590a840541060d90b15689485d651654cc58577517b9a5d9eb792c4332610d940dde437503648139c86d406fd0119913ec2abe201ebe73a0530aaf45370252908b4517f42332226c09dc48a54b2e04ea8469a673112b53daa1544100f4673933c41cb69a9a85a10a9b0b0a25a08b76c2929b644daba652c3d3c1ea417aa0a82beea0c940672060f03c9819468fff28a2a18c018c40cab032b03a680e9c0778077983ce80f9c07dc03fd03ff8178c0bcb0653819501ff4d1570787a2618a2b20ebb6171a2d9c6442d1255379050202c94f67852702dcc263a29ee5f9b835ed1afc86c063f8233b819e60cf704c3819d81a0c0688075da164a633c328d1ffe51204615832b80e940e97077583bb80f340f9707d983fc80ffc0bca065503fdda25a0786452702dcca2203f474281075c848b02618a246845e2171a2d9c5334b21f67b69290a63e41d710a0405929ebb511c07ff81fb11faf442e122c0a4e05b9944401d64850202c9012f810d40e871a1607c7262dc117a62e447c8092489234473972383ef33a5c1f14500e44ff814000a040a8b02a401528a1fe0fdea1db0bc2432922f8817c606180619018680e980eef05eb817b81e1c8eba64ee33e7108800b67029538c38200a2f090ca4d092455b82ae80e800ed707bf02f6817be07806674a3d690f448eae45b3816e00a54044024de2e2600fa8cf7827bb1425ca1668b9302e502e581f468cbe42a102e9ca17250c511622252908b4048634110dbb436f236f91b1e0d92036501b681c4434a15db0216c1134d1a121a66869a4677019e00d8806c290cb0652462781779174e05d4065f229bc155e8a7e03db3426012948dbb46c781b681ba40e3f0497a30a808e004ea44c9028791a5e8cee069981b067c44227a28cc1cb11cbc8d8f06cd01b6a7bcd4040a10a5086284394221a112c2bc67b68110252e4399e82bc1cda82bc221e82bc1ce282bc100511b6046e046f82068081c0ebf43a823b2d0ec8c2a5615e3402d0a5406da46db236dd0b6c05b805950363c1b2406ca03b923b890e04071003960398c0e000e1e0398037ec201e505e454f06a65174e324f965906524557a1508197c85ca1529015b05a3c10051784d04544c7039c817b605f0077ba1d498fe0852a0220016d80b7016925a50a1e599f1c3caa08028bc2681722238111e0448073721cd11cee873a42950110008cc8da7436a236a91b1e0d920365037880e380dde037538dba3f8216e0a032b5a0263e0f06855102a9819d4100f4396239691cb6c87506c7836480d940dd2037701c841bc60d93856f0ea24753260410a54501323ff357c8cfe2364d7227333a16ce4f6e1d650f0643a203b7e804c14a8088132329f280fde07439400d0ed40f7e9f9b4fed476783c6c1f2c4ff742c902c881d548f86615e22d9c9f9ca6ea9fae0eaa67f911fc1959aa6ea16ce0b7e05bd03e2d30563e3a0800849867e6a235811b4076103bb0201c9fa84fd7074fb3d7c8fe08b7e05bd01dc11496307b601604ed57e94227f457f045e215e22d9e7d4c16487be68e9f667422d9c9f3acf6d94bb0fa627d30893916ce05b827d82117893d416a627df12b34301c87f202951324e596c100517848c4f0263026381e6c0bdb02f801e490f14852a1d31a281c0d94dd9608028bc2429513ea19f52898e079b1110a566cf9d8759a1d4a566416489f448b6727b71184879383f6c8fe0cf9a2440c88ba65721fc90b7127721fb647f067cb01100c0846be869a83aca0b200e8707ef03f6c0f880f279f130dd643650365c1b7c06dc45890fa69ee10ca34329224b94588847c06df21b810d940d9a1a50a3978134c0cbe451ba32fccf4c1b8116241bf19ee837ee1c64871a46c781b281b760db745894f5e45b3b596822f42bc8807b220569bc396e3f2c9a0e0fd0094aa7aa0325d1af68d7e4cb8233b819e6043295890b67992f4acc99610bcf02f403f0d96608c1e22c6a2d9c16e64acc0f0d0b6705b98a6f1959a3c3e16e6e5629e640a6a04cd13ca8155e8a7f279ea6a691b1c8d9346c781b280ddc0dbe06ed0252909d8089e81d504ea4d3b037491ba6894a46c783648113c06ec06ef013b207541bf11bf68d8f0365036380e3806ea0d4d4835853f1a9e94f7235ed263321129e400aaf6734229fc12948b9a9e0306524535814d81294911d05959317d088408d244590234d177c8b7b02de0b6259dcecee2458b01b210d988d8f06c9036681ba40704070301c7885fe0afe44e9a26f82bb42cac98be8bbe42de2e45a77dc47f89b81f1e8f8f24dc024843f5c849434e91a768cee0679819d81a1c11e198d70d9a038f42ff8503c2c28901a2dbc90042dbc23c2337a5f44b0de8b7ac36a81b7c040144692ee39659c23497e00b2ce1f153b6e0b028580456729f6860bcc5da76ca2aaddb7d3b5c7468ed860aacedbe1bc48de346c7836480dbd22c616e41f1e43582359919dc0cf70685833d823c204924473c39299b80d6686c728a50125c892f6453a155a457c2eed155c2eea1c648d8f06c7397b83e913ac909880762078d03c789d464e9d76c30fa69d5f04421d5d08861d7d0f8a9d5b0b6f869f0f27275203b7e752c10010930becc02492f920491c3a1e74f43b7c734c8aae1e5d21b281b26e5ee98f48aab76c90652438d0396c90ee446a9cd636fa130c3c1a16ce05c008fa933c80f100e6e05b38170023ea4e8a4735133c875fd3a219cd21cda99e40efe03c003bdc9ce84e6142aa042491b768dbe46dfa363c0d940d9706e90364c1c76397b217f9329c27542aac1d0e4e704b6bc34f8793135f82da6c7f042e043bd8365307685551d608743ce66832928f2267a43c9a1a7c403d8ff48e5b49ab33f4a71f247d49afc4e3f23f8322859c888c9e4900035ed0d7c8d7e46bfa585019dc06780679819e81a3406b0036081a301a3e0698069d81a480a542cf9261ec31ea720a170016f43efe0f0285bc0f09052a1d7f0edf02002328d1e4c47f048fa935ac9afc078145bd0585d1f7eb0620900032792c280d7b435f235f91afe8cee033c033cc0cf40680068d01a401a4c06940695834cc1aac0d5e0358035a81adc06c106c5819f019fe068c068f81a601a7e06aa03570359c1ad60d8a0683034ec0d2409d6268f937a0102ece014653031f89a504d990bd504984651a32bd9bf2093e429a017181126e87e9bd40ca366f5817a90c804dee062d219840a9c8a760eb731608300075903ad733d617865d5e0a780a670a9d0400424c2328d08044dc00657b3749126408ab02410671916464da54211021189bae853c204b4dd4432005d5c2f542d5d14ce75ae0930893e429a017186ba40cc6461b817a90ac8064002b802cdd9b8810c5761304004629858051096181209308ca34653130f49a504da802f5336c916464da226da1369c49f422ac090514fa08008ca3462f2317d87423d5f4d41819a87612842135bb04563bb51d6e05330a1a824c224c8115731d619468fff05f502fac18b48cd602a72285c14cc5b360800849847ff8205d9aee0ac6026d135f43adc4d83459193629105608321f32467182fb2314c9b0a4671453dcce58200220a8ce2c100118bebd5f45f5020a905dc164a2a8429dc33c88a3742a721428142682fa2372107a4312077690f028c5a445f022b8117e161745f5017d2696c2bb808008ca363f8247d40b8005bc03c001df13e628784583104800193c961406bda1af91afc8d7f4677019e019e6067a0340034680d200d26034a034ac1aac06b00360819f019fe068c068f81a600d540d6b0683034ec0d2409d62687a333c194c4d1f2694017a99a56907a4312029e83bb48c5a4b04022f8115c08bf05f5017d0102e94534475041a877d33490987a3bee178612b05074a2c8c61dc29f899e886ca072d8403cd4cc10012f26237d5a4385c1c1394c3c221c013441080440394212131e517d6213f08c14d0c08010ca34657a32fe6854205d2e0d19c609c44d071eeb0efb824c2194914544cf44eb701b281b7c0dfb072d8403c197c85400557a14c814dc094a450da257d16a475985abc364c72f720d223c30d360ca48d8e46c9a363c0d9406fc072d8403cce550b8c75750b8c74fc7d94200410884db42e8866bc100587e6c7f20365036dc0dd006ea071d90b3c76c0892f44e9b20d6598c1f0598be3aaa080088060405821bc87c4279c14964c1f985f4cc85ad003acd9130ca3c45c9c91c9abe0f0686c986a6a5d741100561042cf4fbd81b281b7c0dfb070b01c500e343528643fadaad1b1c894b0cf40a940175e0d8f12d821b6918cc3078613f1fc2183c47f045b9816e01d668f0742204c7ca62b877ca62b8f52822d04baa62b8f46833b233bd19e48cee033c033cc1a160d2f034d01a282e2d21d21416279a0ed885922566816e03b8467f11b269afa03650396c201e341658f3040143292236c08dc0eda4497a5f0d2c12c2b6436d216e00b6c0d8f077121dc90e590bfa94b8c8818fe1486d8fe10400440ba113008481182089811820e388e3b438f2363c0d940d9a06d3836f80d9866a2080084be19bd2d2fc24941408097d105e98c2092f5b6312cf1b5cc1b6998361b72130f0b9a09005fba90e11fc2183d22d60ce40c1e22268fbaa3a551cfc5e1531483e3c359e08f0c44483582358d1acc8cee0679833dc0d02068a067b4c3e854702a4c152e16604baf036191b0e8cf3067b833c81a2c11e1728304984651a19087bac0caf453b89a1514cc093e4483114f9174429290455a89ba61603eed88d52d76890e0f5b65d721b2888d4e98e08028bc2455b02adc1f5c07da07d1b1a143e842c1c974e8fa603a24c1786c78365c0e380dd696690fd707af32e600f48cbae4365036981b7c06e406ed01bc81bf60714071781c681c960e5b07ed92f00826d300a16d52cfa97ce8fde0200a194996bacbee0d4ca2abd0cb00a6e04ed8276872e8894a56d928b4009d48baf06e92650c863c2a780a8405411a44a25294af6cb3c5c8b04984651a19491fbc1f1e4358235891ac68d664677019e019e60cf706b9034880d340d86067b0e505978a8a7302a101504696e8cbe44a5232fc12960caf449f231fc68e244690baf8a378651a6a65977e8ccf031134bc9d10068a8200a27ed09f88aaf5656222a808500a6e04b7025c808c4892e42ef222480db4ad89516810c78fb6040186c721b311b1e0d9a06e901c7a59a4313c1eb687e203f001f400e840fc72167a1b281c2c0e5b080782cba1f9c5a94972eba3c0d031f1e5d1d0eaf90d608d6246b1a1ac91acc8cee033c033cc0cf40cf7068f034bc1a7406a606b9035ec1a540d2706a5836181a5c0cf604eb12d7196c24b741d6d81f880fc007d003a103f1e5b4c12611946cb4d42c1014f014f4093e4657a225818740b8e0b111611623511fc874c686ca06db81ba83f84ed8216ce05c005bd12cf87dfce6fe1fb41261194689d607a32170075b6cb4d429e029e8127c8caf444b030e808c484f40c5d0400424c21539968488ae022b024f90b04081744a9810591604100108c49025422546508651a7cb9ce1ca4c896688dd246eb2363c1b2e0d8e036e234785e12a7dc3b7a13aa20bf04ca53340672060f285d83f74b2b85758b62a4f503f5c959a4ad4467592c6c8fe08a071acf8a2d068ec092e4497a1fa9465c05b41fad0c17030801838183416a0656801ac11ac48d6346b3233b80cf00cf3067b833f80d020d1e06978354c1ab60d7206b781a281b0c0cf60b0a0598021a208c74463222a81946865245038f9b56b3e28331a3b0a2d0452606ca0497224bd0e280e2f038d0396c08e04ade43dc2e7e8148c0cbe51b18333c52448c4a0657a209c0c5c866132bd0401548f83f294632487f44132252c46c6844c465f96d2860f11fc191020a076af92b0814990d25da6843a1c1f140fdb252391fe894c04ab7452b8e51e561c19da441cda94726639424365037ec0e280e5b252b8c87493be36c642834a59a559a30780a5445ae6af94a5e02950e51c95504aa3460f0d4018fe08552050392a76490527f9183c350042a90281e54ec30786af88552050392a7493bf27c656102932245a28b280db48db646dba363c1b2406ca06cf0368c1b760dc30380038781c9c0730070b0d05993e4840145e121949172605de42ea02e9c129488ba065f223bc562c96741a2902d6c0b58082645f3226fc42bcac20526448b4596d236d91b6e86dc45cb023bc5a0499e806c901b281b2e089a044f08d611b96070003980375952c43cc81e6f296a183d2972172724ae0a5405066af94a529419393324f9b942836d236e91b1e0d9a038e4a4a860f1292514ae2b081499122d11b748d9a072bb595829505b5da805283d9488c9b1201f052a251cca3c9a6a328810d908d934d7d22e9e50a467f1088049f31b270b930cfe236391b268d8f0365038c80bbc85d405d3819491b7c06e2072d8e5cd12948cbe4477922f1162619fc46c72363c0db4070e688706525a6a236391b269afa46c781b2811960dc206df0396c917832fa1b2406ca04650371c21ad27d694048f32079b83cad0ce40c1e02db0fba81e46c9df42ab0339c19d5276e9400c92093df49fd24fe2c8864f7cc87e4f7d27dd0ce005560673833aa4ead277c088127c61b7c071a917b06ca0627b6a0a4f7126d47e5c307a3f8430787244c9210c08322692d4086b046b1a359919dc0cf3067b81a040d140cf693bb0b0705c9c9b08868c3bea15e0eba83293275c93aa8f1a9367065247bfc9b3a4e983e2a3fd41949085849bd42960298c0ed00f9703e703e3d183c05b624e310af0755c46943fd835bb47aba3da9115442b54cfe27d3c6f1d26c8329415601cfc0f1e03e003eb80fb40fab460f016da3f851fe9197cb4551cb74976460b926b1183d257e0e880fdb07d30307892f249a55d1a07e0a4b901d040f840f9f03b603f181f8607c103c8124ac1d5e852a1cf2a1ac11ac68cee067981a040d14161424c6911a82234c92c925f042c0cfe2eaf81b1c86c846c9a5b501eb68d8f06c901b281e8c8dc207190378c1c940dbe06ed122f86d5e177a1e44c446044339b8874383f5c0e880f8a92d10b2702f0238c90e348d8f0365036380e380e0b19fa39988200a2f099262493724af92561156c0ab7234387d085e12194918cc063407e3ae6ad164f22ca92a64955479d4951a4a8b24ec7e341310927e1e4208028bc2649d21d841e360f1f040d820780be00f22622301598223486ca070391a280ea4857686730b271cbc044690d94fa0e72f1121e0a5407de4593c2e985e1219490c300c3303f122c9df6b43f6c1e4d24b6734a19fc2f8707d2924706ca8b650b2a2170b247c0d943e8046db82a9c8b6424be1fbc32478fe105b61dc705b61f1d0b2a1a6a2a2fc2f05232491c68dbb436f236f90dc08d8f06c901b281b34070e0719037b81c440e5206c98379c1cbc05e042ef2164016540b2705d3924040a540fa6643b19fc4200a2f090ca48558055b02adc15740e7e03b503c781f6607da03ee03ee817be0eae43e822d1d168c8cbe428101250124c08f3031b016c9141e06485b6119518200a2f0991968d8f06c701c4091988ab6055b82ae8919ac8d005a3a38791c3e8d920365038cc0dc52302124c08ef0aed0b62829522c48cfe48b386e1038ca46041b691b6c8db746c7836480d940dbb06e181c68917c15da0bbd08ef8a6f15f20bbd0652432c0172872ac85d404a5214e20a042dce16d48b2990ec14a990ecfb3470f4369c1c6441021b1c8d9346c781b281b4e0dbe046931de0469c363921daec0e08028d8e06ddb41f85038f628b0b9f3187ff83f091fc48b771fd50bc24627c6dda3362d678868c2dcc7514328d0d608d6246b1a33b80cf00cf3069d01a681b0c10360cf4851a82c91221d0a540b731e0d0b73075927d8d68423c1a0d1416148a2b47fb23fd2c7986df037680de40dfb038a01c681c962db212950bbf45cb963c85951f46848f2286d11f60a6621210aee90db0590076f467283251217d13fe05021c9dc85e85550403d2cdac1da19468ccf05d3832bd0bbc8c3a3337484390b94859448b3c94a42ca24588b2cf25290a086ca06df01c681cb6100f1a0b02efd7366ce6208028bc246c98382c1c7642ff1de5816010b02b39842b402b49cbfc4786292c1640164e482322cb01fb81fb4393b538ba3b780f88466c63fe047848cb03c1a697013aa0dd40e3b0d0b30bfda5c436f81bf6071a072d82abd33d0053204a52153912be05d4029f2333dcab42aa80aac100f4396239691cb6872e472f2363c1b2406ca06cb836680db40dd206e78364c1c7606e007ed120080fdc07e463fe0e4ed1dbc4672617f84784858409d3478331d30497c2f091e7e9a16617fc73f8759b1fe875141f11acf42aa9a4842aa8201e872c472da39791b1e06ca06cd392486c9ae44e2c951a450ce00aa2055302aa80aac100f46758339c19d4072c472d2396d1cbc8d8f06c901b281b3406da06e901bb80e08072106e78378c1bdc0d93071d81b808ee4859023bd211780a040592059191e0886bc0ede07ed03c9c149607ee23dca1f1023ea179308f0914980f02892e5584093046f7e047c8f5b04e2225b047c823ea478f448b024b9561024c11bdf811f07b8e0ca352d923db91f7c8c9e49000190836f40d7b435f235f92c280cee033c033cc1e8c8690069981a301a3e0698069d8f758195e8a771342a28dd14cc09a60bf1c2b485e1314980f02bed4425f1119c1246c2ce47b7211f009b805214d3189ce821611df81e4e397b0fbd076a07bf114f08d661e028e1646ff8eef09563f3947754d4d0eb29cdf83ac985c61f7a1946c74b4631032ac0cac0778079d01f70178c0bcb065381950192e8d7b46bf233b819e606760689035b81a0c06ba23ac03aed85c642e61f8d05020b0a0c5888a4a8fc64216047841e1ec2ff0497b0b0813a6905f826b0ede8e7b0a4e025f0e5e98e46460349db0317918be8cee1c8f81ac103c4266c099cb4a61946c71f430b030b8195c079a07d9818b11ae486ba4677033cc0cec0d1206bf11c8508bc05020b0a116341f86c72303c32cfd0561024c163ab0a4e08f0c42683ae30b8e17bd1c250a000502238591c408e30c2da1d650f5b479103abd1e8c9a9a0f8cae4a91654dfc615dc470c43a92f85cb494e5ee36dc10058e082f0a08028bc2636891b548e008ab6055b83ab985c70cf68df8875261718f85dd1c51bcd0858397b237a30b688dea19fc1d450a4e85a71a9a1d5f46e9448b0ac206f7e46ec617191baa34dc3acd1496f7121656f7168dc80ea2617181e051656e6fe149c11f5236f247e0684621aa457f46dc0fbd0c0a0c4d393b737f39bf45958685985fe09d35c020ea7878d83df81d54c2e385f746c4478d83df88d94077e425f0293a250c67f0125eab081bdf8292c08e0bfba8d64466c235ca3e988d664636233911aed8d143bde72f619fc0f030fa6235985a488d688aee8d3f46368d370a4e7c41042c234903e988d4491e1433b233bd19eca13c4873033b80cf00cf706bd835bc1accd3ae8d26469b4b4911a700f048b277311446a79290f2203c0aac20498237bf07b723ef9148cf7128c764346792660aa8698450d448b01fb88a8c0fa60793c68087912eb98110ced5e1f4688860593ba48823e031ec09b80a370f6d462447ed097d48c8e0ede232b119d08ce40eaf429502c9c110d19520f8288868c99466c88d50400433b01a001a244396102f359e233122a6c2cc086c146c3a33b819ee0681068b39418651b11112c288d12468b2d20419dc0cf706b90361cfdac14a8110d19360858052a8ca717158c9b446a45839165a326c1089d0f434781a5e657a6d7ad5f20f82852a079fa28287430d5f21d648400631ca10b808640ede040ba33c919e60d8603e205980428aa25644cd0ede03e2118ac889a34f91addb17b82c28460362eda33b81a8ea10943584608854d859810d828d864677033cc19e5180e8a9845c34216117548c3608860757afba88bde1d628c028a96054b918008c2245d80cfe31110734a08861f77444d2301a33b80d6045d81a7c9176d1a8ea109467981ae818bea117109305ea834081a8a2edd17ed33f888861cd281db172443b6e8bb006720295117648aa019fc46c9a6be80d94341604430f6c07df4e694cfe410011a248d1343452345919dc06780679833dc0d440d7203508358c1b0e0af64b73831790c00084a0ae50af7628c0af6a1ac99fc8cfe22218734b103a194686160617032b81dd6075c62c68316d1f868d7246bbae5e019dc0cf707e7a19d81a240684877d052a22c9116bd0f9445ba45839103969c0392069bf0f865d31a1b281b6e092f42380292c0ce4978e172634694dbc05e0a2cac5ad85050f4f85e13165d681c459907ddacfbc74c69083036505da473ec8db7037301ca817ac092f4328314d9190e347d732d0b070b69b6bd9abe228283d242bb88b1a0a4b8af70d8e4be8a52fd1b1e04b856090ca3430b030b81dd6075c462da35c90d748d774cb4a33b819e60cf70219034481a8e068411268af7876f02f098aa4c5671f1b01d6167de3a63484181b282ed239f646db81b980e5428c24497b14d90ca08a2222ff367408d2915886d7a8a070f5d33ef1d31a1b281b6e06e6037501ca8125ec5365ccb236ed0dc08d8f06cd038c81cbc7d226af8c54f433920749a31260d00ce4327a13fe11bc429510fcd85ea06ca8a85059021c0a1b281b27150233f828356af90eb242c9453a853d82e8825b41f41110d0d7a0a540fa60793c52b822945298200a2f0969608a0a08418e7d90ca08bd60305027491074134a8a4eb3f40fbd05cc0537095e83ef2e8fcb37c35ed0d7c8d7e4677019e019e606760689035ac1a0c06ba1ca090cf8477ad0282002231d8786231a1a0c068a035b01ae00d7410b91ca0830edc8a4328d88fc85220553913dd0cac0778075db13ec787c19d919e4971c4677033cc11f60d0b034505520848419c8193cbe335db88d7b8200313890a02050202a602a6815160eaa074f83a890eb80a4f03aa307d83ac0c2ac1f1030c210842042221a48c9ea25921640870286ca06c98382c1c760f064200212611fb444cc446b0235c1276076103b503a7d8804076c45918e62076dd13001d540eae03a9019c8149e075448fa8f858855807585cc40eaf8591816488966842c08f0b0d7819e48cf306c310ee51e3607c15cc40f8683e2434d8651b12990c2c0c2e077581d710f0c8c5b623b812f81ae49319884d449e476783aa90efc84be2206234e976e31082890c448d075701d481d44867208fa8480024060a4f03aa3119d7c2c42ac021601d61890e3abe1e0c84be21a7b114123c296832cc10b2776c30400424c2235811ae0e9f475f2d0bc097d100688128590223423b7888ee07c403f744708651a1858185c075c43c3214087e7447861d64850207832478510d4359e138b87de9863040092fac45e82002126123e404924491a23f811f6081744711452876f1116c0fdd113a19468616061701d710f0c8c5b425f035c919dc0676052744268b3024aa21b84f91e21bc19d919ec8cee067b81a881ae40d664f110f22459387928651ad67888728cee0340835c872828c5f468b2d2041874493e1a2406c186e70eb24783212f8884e8b2703e210dc119dc0676068901ac00d8244260b300436486ea1f7a0f8910560d748d774679833dc1a1c0684882f0d3a469da1a7919dc0cf3033d019d81a1c0d070491b101c24950dc119dc0676068901b042cc043730fc907c15c9d0f86824c2328d14b65e8286ae07c4880704004463a2319105c565e1dbd10020b24e446149c721a87d4854a052703a891e1e078021fb81e050b24893a877a43f343650364e1e7c37ec0e34111a45dfa194972949158466f19ef85050f5283f70328d87888616061703ecc0eb887864281012f8879c43dd21eb8fc382c90316d0d749969467984eeccbad0bc10ce415de1a0b21ec90d940a07217a8e5edca8c10b023c2886a033b23f0d19dc3b6106b903f3d1646316e87783c1a0830d9aa16463802090005a642c28e50614141df2869a842c21a943b88b3011f58757019c8875e89ff07532e9c072a20eaf60fb11f888fa847e01d5ebb6103ac30e890d940e0b071d90e7d6880c2ff05698581a1c0819c87926327a08028d9303750382c1c7634ff041330bfc7db2274a0930893e444981160230410010d608d6346b32fa2519dc0cf3067b81a041a16068a067b0248d102e8498447d10de849f4e98cb37c10010930884b040ba20bc726811820800849844a7023882b2e118240beb42c6d750ca35ca0ad3ecb4cc10010930868106858231d118c84924491a2538105c0847025910d48685a343919dc0cf3068903419ca0c100517848ab6055b815f83e841b312ed65cc20ec20f1b03a923bdd85530d460ce50d420ce50d3e23ea478623ea11e17c4106727c41045e217183c9e1a1435ed0d808cee067b834cc0d1042fd4507040145e130c89156c0ab71a5d81f410a0c04422c95044102bf259290e088e0a4705a1c19154e0a0b06c7836480d940d9706dd81cb00da00daa038d044690db80bbf4497a12b0b33d0bd9154e07de4595c31b85278efb861d0299ceefc110808028bc2517ea1b281b2606ea0705838ec85fe058142c030c31083c0bfa72ff04016183013a110ac209a0800882b2e710bc2617f816050b0084e84569830585f3494d85e141728b1e4285824841401ef8d0b983e0c3d6d1f76850485c142e61f8742e60fbd0d9343650e52922b0854233eb0ca3430b030b8195c0fe343c3219c9f2ecd0590d940d9368990b2b028301109ca9c2bb80fdd0b6a1654e98e165439a5781106be433c0347c0d30c5821fb50b52151405240293027ad2c1026da8578518a69e22137509322bf83650364c0dd40e3b85850d970e5d04c104bf894a8200a22cc13ec19cd104d0daa06df0396da844274d700813aa1b2697b74365024fcce64261c856c8590059503a1dfc24dfc5c9550aadf6f429f8b2a410051b2606ea1a47a27390bfc099b0ca904da88fc3e2085838292e1544293877bc3a1c0e880edf8535052a0220092a85e130a7017cc89bb04fbae86d153ee35e187c04ce13c7415d44ff8140015340fa60200a2f09850e84c604c703c6c0f1c0f2e05ed817c00f14c28842164139a0841df285e1219491fae426b430c030c81866061a032f02f5c1ecc914c03d42db310d940d93038086a6811a686d446c9037781c2609e342c722c6d13360b9315b541f82127309910a58076802200f88077f46a690880087a06c72364d1b1e06ca06d3837081bfe0e120719036f80e100e5b21278403c84a0b52007ab3e50879fbe5087cdbe5085e12194984683e672116a3bc81f3605ec05ef032c80cb407b447a9a77c90d940d93037501c800c94040146278f88018544146429507da5a50c10050ca48a5f02980298c196c41be1eaf3f071f339035c201e3e752113106cc3cf42f090ca484500469b03a51b4e86d446d5236ad1b1e0d9203650365c1b760dc60376037881c1e071c06cd836b81b860dde06f90384c0dd406fe05831060d83320b9702e602e4c684404ec065f22529150c41c644cd847246fd689e345f322a8c0b1447ba0858064a83e10676467b233b819ee0d7b06b31f1f87ef02f090ca4c17620e281e791eae04501f838f99c81ae40e94469a369d0da88daa46c7836480d940dbb03760383c0e380dc306ef0384c0dd404ec05831060d172e05cc05c98d088197c894a4543107196fd6899b08e482a8cb014fbfa0c2c10050ca4c1b3452f814c014c60cb603d02114011a68da7436a2363c1b240d8e06f101c901bbd057e3ea63f070f8c877c90d940d930367036bc0dd40e3b0d3c2f0211b4e86d446c7836481b760dc60376037881c1e0dc306ef0384c160c07a443292114083068b9702e602e4c68440cbe44a52150808b404ba60c2a46cd13360aa304938294813cc847a2fe13f120c0d05c28200a194916348bbe42c7230fc197c8baa04a5229b812bc883b02d0c073855102a9819ce41704228105b8469c1e790f407d1a0802865246d3a1b511b1e0d9206c7037880e48072c06ef0403d14c60f5743d02dfbd6fd6683e1fae07c42093219c0155405560673833a88282842c07c51051c829e8fa6829d0fdb826d072c472f2579d1b1e0d9a06d381b81f3c43cd9d1c419490f100f0e197d07760779100f876f413f8477895e87c503e9882748f36209cba38a09c21101f2843f6c82620fde201f040144972930410a613860e588e5e4af3af0291b1e0d9a0aef0369c0db406e01c1e0f06a073a10b081d6411943b401e380f8005060339047d423f00efe429540cfa08921f681f743ed508be8141822b4234e1fb6040145e130401098c098e079d82f6c0be03a63436501ba80e400c4f028305a4909d08a5618550fde1cd28e98d67de06ca0375014180802be805e04103a50b98044e08be8209911a484281f6d819c826a840c51e0d3f4b80650a6e09e108d34af4be808325019c881a20f8a207083e9a06f4fd2c1e1c050681590f2702830f94081ae05e045c983b7a069438c91c6c8d8f06cb836adf814f9d0783424581f15032e6dc486fc46fdae34c37f43f6c0a0c40ae07d3102c80880040145e12313c208686ca06c9836dc0dd407202058a17b017bc0c2a02950ed8113a684ea4497a214da5cc3cedefacfa010a5405cc616740ac0743be82879383f781e0c8fa6020022f0916fc0b7a03f5211000a5411f507eb23b781d0e0c9e46bda35fd19dc067a035801a908100882702270205d11a68ade06d3a1b511b54857a46c7836480d940560070781c701c2606ea02f522c180bfc11aa17cd40732034a2eb8172e407a1fc308d386d3a7e4d1b1e0a9e06dd8fbf83034252a113e08d346d3a1b511b1e0d92070781c001c260b06807b04014329301397dfc8d8f06d381be00df80e320469a2ef912e4094a436f236f91b2406ca07170364c0bacae45041321960155e8428042786618f3fc100511a4bf2306d3a1b511b548d8f06c901b281b1c0dbb06d7036dc104c894a447b8242849542f090b98089f1f6c164b86bda35fd19dc067a035801a487db417aa08580e871fa6819c880580fdb802f0400424c2235811ae08da049b03af916fc0b7a03b823b8d193c8d7b435f233b80cf00d5606af01aa8681a8aef16770f2707ef03e981f140edf07eb814187f0a8b07104901fa91e0c8b7a07eb2480060c43fd31fea83d7978141f530ef921b281b6e17a6024c2328d193c852a06bda1af91afca2674677019e019e60578057901a401aac0d5e0358035a80d8206aa069d817a90c803fda4653032fc3f2c85320eb582d5d08f81d660495224f908e005c60b3d04004651a32bd3bde3f7d7ef517a609b23f7382002328d17ce11f502b005e90193cbfa746bda1af91afc98344677019e019e60578034001a401a4c06940695835581abc06c106c581a601ad60d8a069d8fe0d194c0c370a4fa20ac102e8a670210875ac198c8b5345aba2cd80c841d6e14370bc242b003c191ebcbc0a064f277c90a5406be4365019e01b2606ea071d8359c34f08be646d3a1b517efc89bb06c783648132409d346dd8383c1cc60e1302fb22c18186c3512422807a48fb18e4883f24328d195e8a7a03120f79c62d414a88e3c29dc0c08842213670ca34329277bc195ea6f042e80333cfc44126119468c9e46bda1af91afc98344677019e019e60af2068901a401a4c0694035801b041b1606aa069d81ae80bd490bb062d2fd550a780a7a049f232bd11d686ee0930936c49e6227ad2c10096204d78fba42a7419c83af6327a0f88fd26276c475e1e4c0fda7e73067219f0858191ae486ba4677033cc0cec06bc0687035f823f015f80c9d392518b70e8703f73f248200212610ce429ee498e835ed0d8093c84677033dc0cec0d1203440480c1246b6a307f722dd87c923f9a7dfa1f7a11a48da746d5a363c1b2e0dbb06e301c580e5806fe071b02ef97e28094a5722961984b9812e0b1ac10050ca48d8e06dd837180e583efe041322529197c891221ab0e2343892363c0d940daa04692234d089c089f0fbe84019f77a217c10ce0ede03e901001102e86764679233b819e60d7b06c30598064f43b780fa406721f27819c9f22c2c1df40c126119468c5303308275813dc8caf4ccd225a819ae8c06136d3e360fc904dc053f0a3e852b2359826b04e4842b0580856d217e82c74fb38f1a4227c897457787adc100511b608df03bd0fb2c7714384d2190178211ce4efa17260b7b02b302d1d2704446a08028bc24329211087d4c1df2465f21b28172e0d930375038ec104c9a784459826e81b4e86d446c7836480dd80de207078384c7d5009d704fba2a7c13a6a9f72bd90450061f981282a101005178484420ef921b281b260e3b0413269e1116609ba06d3a1b511b1e0d920376037881bbc09f7427f2275d18963076422802f9915460c3e026709e683582358d19dc0cf3068581a289de4382ddd0c1f911644e4da0bc0938f4719238d91b1e0d9706dd836ac11a488d344591228852b3e719f2787ea872da1b29b3b4d4080f3c9df243650364c0dd40e3b0fda2420c7008274e0e589f1906c79e31849916cd833b233c919dc0cf3068581a29eb8c100109308c5a59f0835c90d748cee0679819d81a240d0e02492f924491cf8a1f1bc1001093091f509df24800262488e7023912b685270f069b518923864f235ed0d8093c84677033dc0cec0d1203440480c1246b6a303f522dd87eb4292df16c2c1c16440e8772450bd205e983a680ef029ee5f0f8f0f879301f481d0e0f06476f3e2085b382dcc3ece8f0e03c403c281deed2fa08841f0a193c8d7b4360268dd19dc0cf704bb819d80d10793608843c8a36f40c9e424c2328d1af686be46bf21b0119dc06780679833dc1a240d3306c5034ec0d1012031efd032bd14ee0c7f02a722998127c88fb02482142828d4126114ce0c3a066322e39215410057bbc2f0a1db68b220ed91db74533832791af686be46bf233b80cf00cf306891dde824c2275818769dda4d3ba58201786122e44b51db984c7160d82002480c08e81d604f26a124110565ce6080084984651a329814ce1036453b024f911d605c60255228792ac6882f061b84cc9db08f3e4b37cf3e1cadc3a1c7b64bdc045b50fd6864f235ed1afebc930677019e80cec06a4076f051892222271703ef2c4f875943ffc0fd88400424c2f43508583d351ecaa235c11b4040616318c1ed1dc68d7b46bfac188457c0cee033d031790d400d56035801b040d480b564b7381800571cf5887acc0c9e4900035ed1afc8d7f43602f24c19dc0cf3033d033dc0d6006ba035201a2018bc8c5f503c0f5c17ae88441076d01d080fa00f2207dda1f080fc007e207e38e695a6a411081f7e87814901b3d99e9e81d400ebc0eae03a903aac1d6c0eba0757ae6983ac4b1e516d433954220875a9eafab1e5110cce5609308ca3464f248001af686be46bf235fd30683c930b0a033b80cf00cf3033d019d80d000d3f035501ab81a0c0d3b035d01a90118c88c7462fac4f876128932025a05e150a9c86612da50e8e439a22da83282120003a12edf4110c39ba12ec098705570261867300c9e4900035ed1afc8d7f4360233b819e6067a067b81ac00d7406a403440317918be9f1c103c0f2b87a1c3d19439a2ee207374f2e90d940d931e8903ab80ea4397b1d5f3b8803c003bdc72f61e067a161dca0e880edf7a1307505dbe8ebf9e79a60d077160c9e563ca2da8672a879607d581fd80fe80fef07c78261879288a0a1e97050679290aaa0807a58a9125c9f8a0e590fa607938f37515560ede0b928f38d79d28b6a050387b0864f24800792617284b0a0ee29da6cb1e478788a060b9423d1932823d2e7956897604c382ab80aa8098619cc0327924000d7b46bf235fd0d808cee0679819e819ee0676035801ae80d480688062f2317d3e383cae1e5d21b28797a3cb41e2e2f12de1f43fbd0ebcbb7d0f11065246df01c6821248b8605c38bba9e58aee2079601d6a1e1ce54676fa0eba72a30f8f4755aedf477f43e281fbc3c2d1e4ea3b981d6c87f445b504ed5328212001c0101f8176faec6278703c741e3faf25d1db6bc9360f73c8a45b90ce550a54ebc219468d7b46bf233b819e606b0036081ae86b14317a193c920006bf233cc0d740c5f5c0101d611f96bb7d1daf0782963c832791afc8cf3035d0317d70040758476d83f2d30d63eee74c6b9a51d8081b281b6e3b61163c832791af68d7e46bfa33b819e6067a033b01ac00d7406a4062f2317d0c443c3c476f0f1681f7ea7250eb53c4b1e1f2ef3115440aa60555033a819ce100f472d239791b240d9a06f181b81e244edf41d5e91f82d4904014497a24b9498219c111a2a209912be04b80413993f83c0a650475143d6d1d940ea74ca087b083bb03ae90fec8b6a09daa480032823b7d03f123c397004ec2e78560fdb7841065245c302e1c1ec48bbb4719238d90f4c8d8f06cb83638d73c41410d940d9307058efe858f20c9e46bda35f91afe8cee0679819e80cec06b0035d01a9018bebc0a08078f0247004f0123e323d7a1ebcbb9c4f23869e176147e0a1f768edb03d723f2d2d489f1908fc0403c0f04852a6a013bf01dfb0403c778e1f920e58b4dc06c781eb91b4e22fc0f3d3bed4807ad3707af4ef9418be861c061d03b784a628b721def3395835d2c18819e60ee306bf0ee2c0f08b959429403d793c8e05e045c50ef411ae6b064433c0362875ceb99f45492fef862fa18701874346a1fad052a72b3040145e12160567f81602160e3bc443b43b999dda8ef050a58ee66777a3bbe5d733b4d8755bb999dcca14180ca48a5f029803bf90a541140729f3a341dd923e29cd2cee650a583ba103e322dc8771692000c1a0480c1eaeb9885dc50281c0e388eab46c78369cd3c42e4c0bc08e3246c781c71ccc469e13ab49f9b22fb3b92455581558154e0a0a1d1a01ea1d1fc3f6ddb7c4398234410e37719089f0227102288f0babe85b90c9e85b9032791af68d7e5db9a33b819e608e70239019d81a0c178508f088c6915f019391af686c05db9a33b819ee067603440da8d9bd435ed27908cee033b11e183292ed91170c0b871db38e8d117768aaa75030aae02aa0ea045dd4ed850aa83a4121253b10178509860295092e83f303f4c0fd007ae4503814a8737ee5660f1c0f2e079b03cec0f248ef743c52e98d0a540a073e6d0bc243292ec6114be0530053181f301f3c0f87477f23d5d0a540a071ca8a1b281bbe06f21d8f824b9125ebb2e46c721b311b1e0d9a06e901c100e3c29f705f321851a224ec8c1f1ebb2803e3223c874c48a720802b062062f218883382ec860802890f041325f983d041b690db88d8f06cb836380e38070673113b1547fb0ebd878542f0976160f0e03c401e0974c6ba514365018480c2857c61fbcebda0b9817820930893e5a2d2224c427e85f40ac90bbf425c17d186892344d0d148cee033c033cc1ae40d7b06b78358c69d4317a1fb63aef03f301eb90a540a071cdfb4df8329214a8747e8b8605c383d8917768a0775033995733f3adb461583a5c1ddc079a07cb83ecc1fe407fe07e7a2c9dd33c19c874743a3e0b0a0eaf90858271703a202f090ca4bac31d66a17c8196eeada08028bc25d6222ad8156e07c007d701f6874903e8e1fb6eada08028823077781db9164eeada093088c6484701158127cba0d084607c78aa3c10050ca4842c1d462236c08dc08de0251025180ef4076e475fa1d911256852a050501b691b6e908a4be1a363c0d9405d805c982e5c0dec072c06fd83b89197c8ba7066f0336814960772451f82abd16d40ece4299014e80c84cdba1fbc06525d4022e18170e0f2e078521e991776852a05050e54838d4e9e10f1c0792477ba3c4d74c6852a05051f369d3401e091f0e0f4742950e6fc141439514365037ec1c5e071a08ac2e529177e8ba76d5b0f8a1cd28e98d0d940e0b74330e5b7485040145e121c110e0c8e0e46c78365c1b340d8e038e01b701bae082644972214c4a6c274e2c501b327362b9a50807a1cb11cb68d8f036501c101c76e6160afc87044705a363c0d94072c0807b97386ddae6ec6df4e695d12c1a0523448cee03581f1e83452e880871c19490f1c0f2e079da425832922e18170e0f2e07f983fd80fcc85de4593838c90e348d8f0365036380e38e886737e397359f781b281c16e62223de7c7a11d412aa080088174b9a886f84fd215404ff438edcc44d31d506634761acf8a2d00d94092e4497a1c501c5e071a46590400424c2358d1acc8cf3067b81a2819ec093e4846081783582358d1acc8cee0679833dc1a16068a067b36c8832921960172e34850bbd040145e1236dc0dd006ea071d81ca86960a2ac449722f9919448a0702fe0274910a60a3b09c30fff1ceb213101e340f2f479981e701e468ef6460f01e41164e05c00443014a9ce3ce7183e3c8fff078f83dfc1f5e8fb207db83e891dfe8c1e029503e7d164e08861cdfb9b187ff87c7973843ebe3412326a1dfe8c1e729d0aaa02ab0403d0e588e5b46c781b280e08e53e1726056602f0216052c901c6a174e05d469a30b2719f78e5cd734a06ca0705b98585c9815985a3419490ce80ce6197d397b46c9a52fd0d940dbe072d8d08888d4328d1ae486ba4677033cc0d820d7e606305660bf6a2a58529b47286b9235cd0d748d764677019e019e6067a068901a601afc069e116d064c85e12e5ec4a6c040145e1216050b008ace05678d0745f3416050b00856853ed394d08030a4e05b993a599fa22c9c1b2686ca72e70dbe6a430dbe038d0396c69aa446a0802b95b07cfae571698eb59f14198d1d80d94092e4497a36a80e28071a118c8a4891214084f119d894a860f395985958d2ad8434d37da8042938183cc85a0ca4871a072d9988882821b281c16e53e67b6100669fe685a0b803e7e10ee087f104d0a6e129534ac22b109860ba0b40e871921c691b1e06ca06dd836ddbdfc1001093088c64463a1128112c5e0616563aca1ffe078c03df0e4887c941f481e4ce49a096411621b768dbe43702363c0d940d9a0729838ec1cbcd65608028bc25c360e32c4134e488a3144c646b941b680dc0defe09c407c472250a0a1e7f06a246a3a1a9119dc0cf3033d01ac00d740d7f02f524ac462f4312862dc59b4807c3b79c87c140810d4d0ca6ce837e9421603e28721285062e2b0eb244c383b7c0ce43903429538089c4da16681fbce3d20e1c8e1e470fa363c1b2406ca06c7036ec1b6c0dfa071981c51b63410051784b8d4420802088111c088f022401d3008cc8da7436a236a91b1e0d920365037880e380dde03750292c42008500073ba1ce971ac0be644dd827e91814274e099c2d0513c70fd771990d8f03650365c1b1c0db706d587e74497ce319c04426e81166348f44e9a302827f4245816fc0fdb717905001c2d23d990f5088f21b66245d8497c10051784b89e4675833a8201eb8271bc421cb11cb48e5b472f2279c1b1e0d920365036680db40dcf0370024bd125c88ef1a34a2529103e0bda05ef8242c09c2d2861f4c37574793b80f9c04224581f4ce20219ce100f4396239691cb68e5e46c7836480d940d9a06d381b681c440e521a50a1b80125c84dc024301920129485b0444f02ecc469c19286b4c07441c1383f5c70d40fe703f90e149706a8aa606750403d0e588d8f06e901bb80e4237f107a52266c1136279a08008bc243292157815e688461c00a209c1fbc3852430c030c80c340bd702f70899d0802850007b321ea16d9886ca06c98dff9a50c1005706a900f43962396d1cbc8d8f0365036681b4e06d6036d0364c0dc008265c1e22edc125e892e524a8213c467623de080288d34469222c8109e094a44ab092a9133ad4011516054802a502de823aa07ea42002157815e688461c00a20a9871c1005178484c604c70263c1e5c0f36079d82f6c0be034a14365036f80de40e5b08078899d0a0034aa03c5225290a82045a13ef082b143d0ceb02e08d31d50663476145a0db75b2743c1923f0b59e42a537fd8200ad2bc5e14187185741001086c9735102f09ba104d11f84433819d919e4b5b04677033cc157c0cfe03530352c0b04d92e189e2d050c410c4f04fba27ed1376189a1336089b09e1369544ff814000a980a9a0545815200a94369b1bb5a2a8815540ce70675833a81f1406525b4c0def80ea00eba03af03ad80e680eae03a903a89197c91d503962396d1cbc8af746c781b281b34055e036d0364c0dc00eb34cfe02df9a70c10050ca4b7b1446d811b8128c0eef03bd03afd197c8440039628a504954deb423aa0af742af07ea87eb810051e0c8b7e02200de81111c088f03a603a7808cc900f4aec8da785e1219491fbc378845f102f8c0c300c32030d02f5c0bdc0f6643d42653d6d988a2a03650364c1b660db70fdd8d285125cb21d49b1040145e12403d0e588e5b472f2363c0d940d9a06d381b681ba4070e039301b80125e969204778d1a511e6094a455b02ae817b40f5a422d031dc11a48bb6168d376842950da607834dcf06eacb6986ec506ea0390030a84e7c3c1916fc0f8a0759211001fae0edf03a203f6c1f4c0fde0793b5009b4c0dcf96e7a0400477101fc01d160fe7079501f500f8c07f20759a475408800af7457b2d401157c0abf05bd0d6c0102e8ade1fbf0f0748eab6509b9ba17040b7c07ea5b890f06876f8db740e880fde1b8a03e986e340ea7475323ae81d5607521b21aa0d5506628b41a3b016090d940d4a46a5a1c500e340cee067981a8819e435831ae38ea287ed8dc590f1c28336dc50f271ad887a487d303c9db84c157815ee86a24352233b80cf4067606890343db5d4dbec1d4e8ea6475d03aac6c86858246a52352d19dc0cf30351033c86b06d9d6178486524d4d236391b2686cc46c781b281b3406fc07298396c0e3c36e21b73a18601864061a07b32db303d44420c6d4a065046512db7c7af4194914be0530155f34cb1b5c87a4832922e18170e0748079703eb81fe60ff6075b217791c64871a46c781b281b1c1a9a506b1a0f08cd0ddf1a4f229b8113c13ca1246b6c1092504014497224bd4632d33209b8d14e0800849844718239895b4d31d516834766c9f369e12470dbe06ed01bc81bf60714071781c681c9636ab5b56825290a827fca127e0a6e642506525a44a17790cb005421a5e8b9f86c9a59b5ae0c1001093088ff24bd0e16059734168200212616d2e124a130c0987075124755b23411c82dd24ada0800b59e1b42a59810d828d864677033cc0d440d63057ba2bd9157c0abf02f522b7c40bc10016b260af7457b22af8157e0817456f817a90d608cee06b90317d18bc8c3a423d0d933535365c1d45040042810d67821a236691ac98d6ed15ee8af6455f8212840bc2a6c2cc086c146c3a33b819ee0681035103458118e8af6444b01128881cd31d0d940dbe06fd81c500e340e5b1ae3aa2d16b82042c0759a157857bca0cc0d940714038d35c7824c2187020b290f944a90897857bad60d157cd6c209308ca347ff8d81c1d44b622057ba2bd96b068abe033b233bd19e48cf64b8e233b80cf00cf3067b835c81abe06c606c3035980bd4856e0300018080c588c3a0657a335d12ce174a080084984351235190d488cee033c019e80cec0d1206a701ab81a1e092342492d840102e88fa3525040047ff82afc2dd2082e047102c3d161c8c3a0b9104004651a24580b8234c74365036f81bf60714038d0396c6b8e8d8e436421b316b820d8f06c9036681d668dd20729839480e3c055e084182bdd0ca08ca243512351918f61f341a65833b80cf0075443ad219d81a6606b00360835381ace0d8a1ae68205d6ba205ea42ff0324d199e0caf461d1ddf82002187021f2882f0bed0907051ba2698136409cf5a4c85ea8200a67f06b3e2d0d049728c65a0fc36390d988d8f06cd0394c0e3cd6566b649614468921a2919dc0cf30351035c81ac69e2269f2231a6af63d7a0cec8cf2467b233b819e60cf706b9035ec1b0c0d666b4506a45ac9a19e80a94474e0bd4b5870c9d04401e0d05c14ff9214a461d0328d19e49750509e233cc188c893e1dbc893a0b7c1083699d0ca343512351d42128cee067981ac00d8206ba062fa1870187481da19468bff031f089443164100123f00af7457b22af8157e1375102f2d0d66db356151a60d50008b4054102332d5c10d9406ea071d8d4d5aa341b901bb406f206fd8392c1cb635344557a36390d9884ee06c7836681ba4071e3f69234c1aa00252914dc089e0233222cc6a8c86ca0371037681bbe0dfb07230396c696aa5884557a36395168899b13e209ec41b1e05be02e081b58be4410051b2606ea071d8209913367ed217848dbb46df2363c0d940dd2071d8420c3f6889d342671940884199538200ad4210a840aaf45370252908b41ff2025d21199691609db23a306525a84219600a840aaf45370b6244a6a252a08a00468422d02c1812948a6e02e6025790bc0858e458d230f80b422b6a10dc124a1784865242c722c6d172e342202fc032f917cc854222eb0652465f26a6514de05411a5a894a91a6199985050e739686b34d85e12d1010c280bfa0b030c3a1a338caf8340a34190d0896994677033cc19ee06b02d73211710848317915ec86ba4301162c85270d39c0bd48bff0c990ca345e1831290cd019320b801cda69be1cda68d224be14aed0225a1ac2220d940d9369a90401472da7c650d94087b04399381844d88269a110bbf8200a10e00878209a6958252a0ca0b4cb194506505a628ca28477b41f85e1219490c880c8b679f0d930cfe283585e12194918de063605f32321c65f423fd9be46be8d4d429b8557c894431743ab916561f421074209a66f0274e0f708a7e1ebd0401444f0962108cc899b341f06ea68d709ba04ddb3748bb987568cfc06528fcd962a8280014080f148f134b4921d4914dc089e133406ea862781ba80e4059361b7c06f204a52150408b427ee0c3809920bed0e53472ba363c1b340d8e06dd836e91a44ac20807c2f090dd40e3b0ede89ce91a60226c2334d1290a826a6609c8b4843f8704b80bad040042722580d9f14344968c08cee030e19f98329236f90dc086ca06cd0445d1cbcb3ea1b768dbe46c781b29a36c9254497c10010930848102592d0a86e90394c1c769fce16d494c63f7608ef129506844ba3233dc188c0d7718bd0a0702830ea7868921a2919dc0cf306b90358cfe2c1001118e846242100458825f091e83650364ccfe429f828f417280bbc85d404a5223bc5a10a94a1b6e0e0b6835065246df01c681cb6094a4b0d05de8567058185a3a2d6c24b42828763c100517848d9303750382c1c760be64bf4a18480b008574060b02099083c274a1d7cb42e5a1622a5d9fc4247d152c248a1a168d0e4687a33b819e6067a035801ae80d489e22149cd07267ca194a0a0c2d0d6167094a4485082682ba082689db08498a16ccfd0125e892e4477b0618329236f80e340e5b088d22efd0b940b9667c733f468110ca347ff82d5916a68cd2174d178f0bbf8cfc5125e892e4365036f80e34111a45dfa12b00970252a15cc0ae705f322b4c41342a6c2cc086c149b79f1c8200a21d810fc209a1c76072a67b10652438e238ed1b1e06ca0719036f81cb6111a45dfa1730172e111d129509aa102f0ca3465701d281dd616064b4112038439821ec41345968b7c42f0967a022fb4651216010b028c1305fb8be68b848bc285f3231ac65f412610f82076c03a0893e8200219c80c180c1b10088ce6067748ab302ad03bfd1f548f6b4240019085fe0326a0800b3a559d70ce8d13160ef64795a3c5909000642064d2460914bc1e191fd68f77425f011d009000642064d257d024841e501fc605ea4358235891acc8cee033c033dc1a160d7b034d033d99c9cce541e0e8b6f1fbf0b6a05b9078482002126167163388446b811b00ecca28114650746439e2190864d4ce0c1e0e8f7247efa12019bd4100166f684be08f08cde9092497140473881788c98c9a825f04784491c1005178489be026f08ee05f342f09133c099f5a530cf7067b11e193428c9a98440cd350b20115843650364c1b6e092f44972cd71153c096f19aba25290b240b2308b90fbb99ac82abd301a6a3e3f0c11840fbd0a9e04b7825291b76917206c78369c33460eaf4591075883390c57d65b4334643c601f0565b63e3a1e4c321c590f8c88465ba32c14280014080a9805480c082c2cc666485b603b601d041f768f5b47a32698599641d181dc60fcb43d823d2d61ee332042a0825291b7686de43702363c1b240d9a0719038b81cbcbeea663c2daa26c1040145378cc1412948dbb436f236f91b7e8d8f06c901b281b2e06da06e9036c81bc60d9306ed824bd125c88f217ff8209949b0084f239f0401424c2328d12be1fbb422d01b281b5406e406ed01bc81c961ff20d4ca94d508cc9943066782e281124089b04ed8c918104c89fb46c7218881b1e062c436d030e8125e8caf423801b051b0e8cee067b8345c1a2c58da1f3e85b61f5505b66439040143292a4c8561022ca190ea1b691b6e8d8f0365036ec1b8c07100731838580e34115844a5212180ba8199202ef212e90b943255197d04015937825291b7686de46df236fd0dc08d8f06c901b281b2e0d9a06d381b681ba406fc0385038c81b640de306fb838b81b260ddb072f024bd125cb21d04790c87c64421048041329360109e3290585982e4c302085de42f02b914155ea00403ef216d80e8c0ee3651107de42db01d181dc60fcb593c8ca1c5eaa2abe2f421ec20ca48c4f193c82abd64e20a6f0233032f9165c181045dfa5e840cdc04fe0f612fba0543ab914199e05de56b522e2814ceb5c2155e84ee139d0401432927eed0d9406e4070b01c681cb60e6608ac2c8f85b548a9e19242a4c84594048602ea0c875097485de436d217281b1e0cbe43880c93c3fec88b202320209911e4c92e17848646066fa18205b342f0917cc8ad7411507de42db0fd68651a35c91ae68cee033c01b041b142fef195f040145e1219491726316517a28942d4a6a85de4497229bc0cc805d4036d236d90db88d8f06c90365c0e18071c06e5838781bac0b3305a32b5951076056a3fa70fc642db0fee87e1a16d87f5c41e0200c1fb81496321542808c8580f889802616e10020fbc87d203e2321197228aaf9902223cc125e86da46dba363c0d940dbb04a52c59517262daa453507a498b1a14000a040a8b18fb2c2cc17260ea658e1025293f76a50b4365029bd29ac10051946b1d358e7a1858185c0f4f43d9218b10d748cf306bf0c77012948dbb46df2363c0d9406da06c9824bd125c88f2041324120121ec7563f76adaa422d01b2814de2293115c03ddd30523fae0a00050205458c68c23788ea658e1025293f769feb0365037680de40e16038d0392c3fea456208028bc246dda36f91b1e06ca036d037481b260e3b0497a24b911e4047c041324120107e090f042981d510eb489ce4c14a1908099c0d7b45f3233b80bfc06900699a00b98c2a7eed5b549feb0365036a81bb406f206f981c681c963193053921e790b941ff20bbd1a99466783d791946845a023324b3013b609fb4311018b136f40caf461d07e48200a25291b7686de46df21b811b1e0d920365036681b3e0da7036d01bf01c640de307170364c1cbc092f4497223c8104c890f04278214c08cc845447af2bee813ee89db155f2535429b250b876f22678281042e51a34c1dc2004100119468ede189e22f4817a60c620631819581d340fc647f32a6f0192e8d7b435f235fd19dc0678033d019d80d5406a4189f03aed61660fd242af02ced15e68af74423020a840bc140849b265c214960f26185e214000a020502054581520617e07c403ef2c4010b4c2b081896216e188b410051d668f4a47afac2cc34c2309e46c78369c0dac06da06e901bb81c4c0e320497ac0bd11ee8a6f041b020e8201c273a14240c9e46bda1af919dc067803540347c0d3006aa02cc0c2791b1e06d6036d024bd08e008f7459da2879104e056009992c79187e0c3e161663aca19468616061704b303164c3d43f543d2d34c21ec20930b0e3464f211c011d60d7b46bfa24bd19dc067a036d234480d60067e03520363c61880dbb34f50c9e46bda1af91afe8cee033c019e80cec0d2b069981aa00d6006980355019f80d480a1e450da2839618830cb07e5a16600abc2cee080096a44321020ac102e842102110a3782002201810160746421b16a487cfa3e9d0b707622080087c418568b1e44bfe8ab2055983e7d23aa2bce165411585052a58a922fa8d96187494c60800b09e46c781b68125e84701850a2ac80ab40f9f47d3a16e132f497fd0fbc85b80fd50dbb06e30252908028bc2424301750125ca4cf436d2363c0e04070c038801ca016640b6246098c22910a42bae097490d65b6b0aee076f3078859588bf52c54a0a543650364c1b6e19a34fc30369d301a456e1dc6ac63115f064e83f730718f928a1a85e121ba81c761a1654fb9dbd981f845610d940d9306d7836cc1b6e070107038382c125e892e5830b05787b923dcd16d44b32080288f20fdd820991294842a06dda15f91b1e05a23c65040158272c124104c88f744850252922e48a1f342d30490200a2f09104c842a58d304014206020ec2fd2057e42bb212180910232e4dbc17c18200a1640164e0b2b171f824bd125cb02d42430243c12948dbe43650364d1d2432bd18fe19320ca48b9f33cb2f6257dcabfa860221faf1809869840802865257fe225bc121424ff5285a2abd199406fc46fd2363c1b240d8e0368036b8104c9fb3041d09e68485829f89b042a7814d4040157ff8bff10970090a17f92363c1b1c0dbb0413220e8342c86ca06fd81c500e348c66121604dc0d14894a8200a25291b7686de46c7836480dac0db2047ba1030245438981c64b6be2bd62d5a1874331a1f1c8f8b433902da92f1c100511e42fd544850bd15104c85a206c721b210d988d8f06c9036681ba40704070301c781784a9f705f3215d94f2c100512948dbb436f236f91b7e86e046c7836480d940d9706cd037480df80e3206d90378c1c5c0d9308240376c1cbc0826526c0213c5f7411cf155f2fa90ca5065257d3abd545b54094a46dda1b790dc08d8f06c9036680df80e32071703978155e85421722998885e121949189e2f84425c025bc12dc2f8d57ac817791c648e3346c7836481b1c06ec06f101c901be4199604eb827dd14e489fb46090196031342f090ca48c4f0557a93fd0df8865806c781bb0fab41005189e094a46dda1b791b7e8d8f06c90365c1ba406fc0713038c80da40db206f1837dc1c5c0e4a06ed8275c5ece0aaf453f015080914884f12982a7dc31341949153c2d891656259482ef446f00fa40f26173ba2a785e860f3f033903d3d759cb9f55b129996481d0e268329223cc5e9a9fbb57a2a1b280ccc0df314e5094a46dda1b791b1e0d92037c038c81c5cba72097022823f770a6a05378bbbd11e42f25179d025293f7686ca4a6b040145e1236ed1b7c8dbf46c781b281b2e0704038701c981b260e1a071d820991666042a169682bfd168c8bef18ef0401432922ebc0b442f0904a5236ed0dbc8dbe43702363c1b2406ca06cd01c101c940e5203990364c20900e5e0413232f908542ef4057fa337d22ea324a08028bc24485824283f7688264365036390d908e4b073306a651b1e0d920382039485de80cdf46492304c22ea2bfe17848c4f0627245d40c102bfe08028bc246278bb4d5b128e264713a1c511c548d8f06c901b281b2e0dbb037601c081c140daf06d101bc01c8e094a4276023dd3f66090a041d020ed75dc100517848c4f175ba12e01214253542ef21b281c648e3346c98381c1c160d8f06c9020990dd80dde0391020d81074083b02760278d0c408bd605f72d7284a5236ed1b1e06d64a7b0652574b825291b7686de46df2363c1b2406ca037c038981c640e2e174e0b1845b1205de42eb2333c0cb00a72481a0b6b565b4194911e60a72432c01728b3fc12e012142e8e4fdda23cc0d940df3038d0661c5394ba15332c853606c72364d1b1e06ca07130b62529ac10055cfa05de471921c691b1e06ca06c72e6b8329219985b128a724715a366837d410053f5e2e6a0557a1bf11bf68d8f0365036381b76094a448508e684134194912de094a46dda1b791b7c8dbf43702363c1b2406ca06cb836681b3e06d60713038c80e420df707170376c1cbc04ec17228177917142d0f07a783cfc5c8885ca065f2333c0ce42d7145338b5a87a3c8c7c32941949173e86580543a40d129ec19490db48db646dba1b711b1e0d9203650365c1b1c0da306dd837180dd80de206f301bd80e04070c038801c700e48072803960398c1b3606d006ef037a81be40e1e0713838f80e440e4e06fd81c681bac070604a52257c5be60b3316d08b82c49fe8aaf5285a1504199404ec168cae05829902a785c062d89129aa29bc1ce60f265b692da803e903c980930adb4424f01d281d0c867216b1039cd5aca1a99529aa333c1714b5c208028bc24329212180ba805de56df2b6a90b941992065f28b4d5ba699430413223c815a42ddb05f328229239808a756eca2fbc275445d415cc2bfe17848be650452268813be061417f7040145e1213b008b8840c11be22b9c114c0646064702d8917cc8508059f81680167c0aff45f902fb8144e09e314e5065245990933d5b120b9f45b122abd0cb00ae6053f864885998b6856d7415043fe40aaf56c485de83e92dac82920f3e87ed0292d6cac93fd0b94942e0ca485410ff90650c155e85de43332d9183292140823788ea642a087fc832861a994557a17790cb02d915b132d28429902a780f88b63a0802882644792d7c83390b6205b122535453787a4918786528200a19495ac42d65065f294d5199e0baa05c50b5c532860826456902d295aea0c77453501440114e20fa17848bd605f7815d857fc1f915ad48c3a062fa35cd0cf00d8a198d0ca34657a802917862bef1ebd06524332019982d241005178486524479823c8141e082644850b4f014e48658065f819900ccc187a02ef22d190ba01ff202b402f990bfc2d434651ab51540140caf453b829e83d543dbd0a741eba0fc88ca35005032bd3c6024d643120f5e8200a313c14de1a994d04294d5175408b60429010a00b440aff428f045d41924900217848ad2057d015a050ea2f9a0ca4a4ff4557a942d197e0a7304b9866480a820cca02760b4640f882c6103392d158200a9f2913c48837114d04984d47024f9193c8a6613428eb293e525f98453424fc1296067259e708c65080846284ab812b812b4b40a17848bee05fb04ea8497a36d91b6e8d9203650370c0e3419e812bd0c6e197d2911516da5e4c09ac09ca426505ea832923ffc58fa8a9e04ab812b814d60a6e029c09574125e86da46db236dd0db88dba46c7836480d940d9706cd037880e18071c03960370c0e000e1e072701c681bac0e57065f2333c595e8aee1665214081e9c8ea64595a51e87ff8b3190b20251e0fd90f5203e2019495968a51e4cf40177916660cda118f01f4859640f2607ed0b1841496225045e1a53c87ff8f4e82ca08d385a3a16910ad031de1ffe2cab4cf40f4e8ff3840187ff82ccc1e9c84984329294790bbc859003370b1f858f22c8c428002a2c0a940f3f07a5a39cc1d8e079e4900013f109b8093e464f226981e7c890606bda1908230228de0800849843d08b20d08100812024f03a6844ce1d061e7e0f52078903b78449c1f7a4fe6ac5a521aa90c162f8b1d4a314b1d81f7e85b81fbf05b62fcb2c7316330fd6847782e58125e86da46dba363c0d940716038d08f151ac416010afc85f815b70b6a0fd50feb45b50fe383b822da8771c3d2916d43d2e0b4c293215840ae9d121e048816170b0cc155e8a730a3121949587084760497a36d91b6e8d9203650370c1c3c071a161e2b10d17340b96065f2336d6134100512bc85de420e02d7c16b60b47584d065255f62aea419b632fa0ca4a989156ca32f91734abf61bf6a9874365011d81b6e24be0e148e1646c781b281b1c0dbb06db88cb8497c6769164e2c0403292313c197caad945cd011d8125e86da46db236dd0db88d8f06c901b281b2e0de606e181c881c9c0730038d01c180a10095e42ef222882c440b5e14f6018840c78333a0ca4865802a10a62508ec092f436d236dd0db88d8f03650365c1b9c070c038808d611bac16774573015f009c2274e19468caf49e81a6583292aef90cb0054214c4a11d8125e86da46db236dd1b1e0d9203650368c0dd80dde0391036a809d82bc8529628d610b20095b05cb017304f9429ba14cd0a6f05644850014730a6f853b8180e1e8d0fff07fb83fe81d240774079783e481f5e0fc2558a8f63832923ffc197caad9423b024bd1b6c8db7436e236480d940d9706e1838780e600e1606eb0aea41f84ab1102dc0fe2929622e68b40c1949189e092e436d236d91b6e86dc46c7836480d940d9706c7036781b4606ec06f1037981bec0e0f038601c400e500dc303800384c1c3c0e4e0398037ec1c2c071a06eb01c18155e8a730a31294b10b202b5615bb832f955b28b9a023b025791146089a15b88b2e83292196019bc235845b1a2e585994100517848652465f2ab651734040c023b022dc12bc841c0451020dc13ae2b5702d92a7b015fe8b3245f322d2d181c0c0a0639827e8141ea0a20af813aa08028bc243292313c18f60cdb065f232fc173405de42e802d680b5c2b40423b025791146089a020e02cb915fea9ec34c5040144132ac0c1784ab1614dd0a66853782b2044ab0ab7117848ca3462782f5823c6298a032422cb914fc2b2242800ac8d0c4811114623832bd0fa40f264015257e19470f5f42dc0f5b85e122579562e8bd60324229f814740857423208ba956e0bc284779fd18280046e41d6e889a51cd040145e121949197caad942e70257954a408372c05072c517c2363c121e06da125d0b9a15738abf4125c8db64f242afa8200a243c16bea30608028bc2436d236d90db8a52c46c7836481b2e0b2706c701c000e0c082645738a7b017cc8adb06058aff85e1223bc125e8db6436e236481b2e0e1e03980375854a40be64605818284e9c10050ca4aa25049721b691b6c8db7436e2363c1b2406ca06cb836381b3c0da30376037881bcc0df6070781c400e2c072403960370c1b960dea03800384c1c3c073006d5038581bac07060413232f9197e2ab003e901fb95504328d1ffe0616061703fdd4a58aa7b42c802bb815ce062c549ca1ae90b340cf306ad05ba879302f091ffe2a8847c922e684a58aa7b42c802bb815ce29ec059582c9c52728be6475523e190b3405fe0281016e90d5891631ab50bc247ff8a93454f60fc242dc03f8911de05ce152902f9915d40bab16cd040145e12313c1734252c55360257911de293945750214817cc846608f18a6285974100517848c4f04ab0a94013ae2a58149ca2ba810a4085605f32189813f40a875210a283d18e40cce45fb0514952907f5118e60b4b466722c5c2b64478c0c702d2e189e0452044f0b2e87ff82bb815ce293945b32166811de05ce02dd225790d588d5a4677033cc0d8206ba0651a32bd54548fff053f0a8d41ec68500545d0bc24fd2aa7b016560be6445d0138042bc3ffc1ec6907a42c826778543a2f091756a9ec14fb8be68200a2f090ca48fff048781220104ca2f806c721b211b26a2ca065f2363c1b2406ca065f8369c0db40dca06e9037fc0e080e12071901c840e4c0e5f06fb81c20125e8a874238023b80958095614fa83f890b700fc254fb82f990c2804ea45fb017f0667426ec82bc2b985f341779223485d005af0164053c08b2753cf0ca34631064c85e12478c15fe8bef05f71e2d94f22478c0c282bfe17848be6456d8184857fca668537429bc14ed23e9d0b703e7e537c29b84281015300a90054a14e501db00e820fbe47a323abd4b608b2a07dda15892c9416e00ee00e8a0759a3d291654258852d823f291324061c055f258283ca216e03c843f990b703f1a1f1685b80f830bc254d002f990c781e2d461b0317d1ae48d734677019e053208d6714d4a45f8fe94313c523a862152c4226480fd485b802fb215887ddc2f9c23c6298a14cc2a47513ec119a1f8685b81fc70bc254c8233b81ae40c5f461b078b50bf8273a194686b00360817a9195e8c464de1061e2d270652466da9848200a1bf120ac37ee0802865254ac824b90db48db746c781b281b1c070c0388036a81bf60e16038d02099155e8542066f02d8d16cc8b32442902b9c52d48b960bbd0fff062783fdc1ff40e9203ba03cbc1f240faf07b1a3f090a0011b9075ba119911a4889f0b2d040147ff8243c104c8d8e51650363c529686da071902d78125e84ac02ef07ec8200a194952728d8f036d01bf0125c8aaf448783378104c86c846cb28b281b240d9707110386cb3ac10051b1c070c0388020991664090f0b65071c471da1c791b1e06ca06cd01b681b7c06cc46910ca3469981b041b160a374657a180466bc1005104ca2e9505d0fca42da0fcb8200a313c165c870a470ba363c1b2e0d8e038b038d8104c9fbc0bbd04004bc98205d1326272a4fda94624200aa35d081804760497a1b691b6c8db746dd2363c1b2406ca06cd0368c0e2c071c03960370c0e600daa06fd838580e340e570557a94b151c88652432c0a10d190e054211ac28c7812b605cc1472a22ec2334313c59742f090ca48cbe45cd025792c4e28dc146d0be686358437466748f151916231e2ce90652542d0a33d0cb0284346438947111dc9ff650e0a89043292a315209084880365038bc0e340e5b2d0b28a8145722e6945f4444c5e1420990bbc90ed1b1d28b64487843b01846287542ef2365c0e30175a0802882646c721b311b1e0d9a06e90394d414c1949502e8cbe447781cb1452824be0ca488ee0497a1b691b6c8d8f06c9037980e580dea0284032f918dc289a09308ca3468901a801aac06c1049f232bd17440ae316af0cee1aa704014329224b90db48db746dd2363c0d940d9a06c701c300e200716039601c681cae0826465f22e680bbc85d646458a1dd193e863616650c8b057505b28200a36581bac082644df89d385e122f99501a871c471d238ed0e3c8b9a06c7836480d940d9a036d038c81c5c0dbe0366024bd49b424ba179e0fc34cc0075c85e122f585086280d463582e6850a424e8193f2823086e833392cfc0e5f4398239891b1e0d920365036ec0e500db612608a094497c19490cb024ed466d83368155e8dfb46ff21b281b340db7071b824bd0958177a0dd40e3b504d06fc46fda363c0d94071c504f0d8e43662363c1b340dd2038f27f392108a87837501ca93f9c24b9465c324e08028e53472ba363c1b340d8e0394036e8104c892e448782438649c2f090ca48cbe5406a1cb11cb68bd606c781b280e4c604608028652465f21cb11cb48e5b46c7836480d9406da07290364c209022ac449728af0649c24bd0db486dc46dd2363c1b2e0d9a038e037581cae0bc2484188a1c0ca089d343050be69337024bd0db48db646dba1b711b1e0d9203650365c1b1c06ec038601c580e38072c06e18372c1bbc0700070f01c881c9c073006d5037ec1c2c071a06eb02abd14e60a4b079303ffc4f861fb2178486524627813c909e08cca2f8b04fa09d9252c42c809e310a000502135ea9bfc4e060b0713c809ec412bca7b313d5a3aa9113c3cfe1ce6889e1ccf065245cd032f90a8404ec13b0079e84af2177946b0889202e8032fc193c8fff06bda1af91afc8cee033c033cc1a940d4e035701ae84f24062c4ef7a1608161e858842b105c8830e018a937841eb10eac87a1480ea75a83e90328d4ea007c44f0f16b718bf0fda032929e0517340cbe4667a7118329225790bbca358444903378197e253145e184ed823e68cee0350035284ec807e44200a2c9c114605d6441321698107e0c9e46bfa19e80ae407de43520af38200212610c3826c24ead0bc2462782e6812b627324be284f0933f09acd4a5887d24ea70c5f4587a50746b9c328d4e1e272c4319019581d3407780fb0a3279186c0d7b46bf233b819e606760689034181ea484004200a9cc812bc8892045102278104c8ebb441f85850102e88c74415020acce2c19491734095b065f213c90a8413b21fb4271604af2177946b08cbf03e227248868a0789298a327917ce0d7e467981ae818be8c36030e058603c5a863c4ff222c9c3f24194917340cbe466781f1044a08bc34c5d06524280014080a9026bd458389bfc4e0626f9475523cfd4df63d5a0ca48f6747a929bec75dc19491e9e87b243ae21508113c59ae4dc226eb44ad8177946b085d0065f877bc23e80ca3435801b041b1612ed0bd5065244af22e2817340cbe46678150809d8079e4bf784f285e12194917ce061c05f3232791af686be4677019e01a940d4e035709b3c12bc8b8a05cd069ecab1c100109308fff04490256c46b08cbf1360878b50c78859a02e401621088c160a189e0621444f027788e049ae012bc914a03ac2114875341949173405cc065f215083d7419491ffe0ff707fd03e481f5e26a04280014081ec68f4e475ba1508113c0466465f2257909f40cca09e5065247ff832791af68d7e4677033cc0d6006ba062fa31794d168bc3030e089411f9c8f4e466781148197c8b9e12bd065247ff894c521760cbf08978f6386bda35f919dc0cf30689034ec2c28153a0b20252c28c50fff0280014081ec699a81d6f0f4e47ff899c01f9c8b23075ba2278469c11481736257a08e004760256023bc12ac266728c506ca4b110400531d0292c4c8c265c131ba2ac80ab40fa7464f2461459dc328d1ffe0c6303190329c1fcc8c9e435f235f90cf00cf3034c01aa80d5c06ba050da2ced1674854805c9216101614317e194686160617032791afc8cf3035d058190c58850202c807e6c3ae410011314098b33b925de1302211783f368b2b05258978c4c2e262c076f0899d29e414000a980a8b02a4010051dbc0e8703d223d794b608c9e436501af91b2606ea033c020990d3009ba050f226484e742f0c4be88548064f235ed0d7c8cee033c0352819fe069806a70287917d40997074381f790b0425df22230a4b12f1897f84bea0ede113387de8577097dc4bea0ede126983a1c4a78955e178625f442810eb28651a3ffc276c22504653032790d7c8d7e433c033cc0fd486aa035701ae80b3c8c5f430e0b92824c2328d14b4052e3b3b089721f3040142c8094902fa205e0488d27e6c155e88264719238cd0d94252c06c7836480e020e0b071d84120125c8e0f07098243c085425b805e1259bd160c25b342c7217e817cc85fe02f521ac119dc0d7b08c89d7785e122f9c17cc94b3056d04660b37c3efd0b241d6a0802849845e1236a80e342588423321779099c08aa045981740104c8d8e43662363c1b3406da038f024b917cc847c02ff017a91ac48d63433c033cc1a36068a41170bc245f3818704b04899212c421b281b2606ea071d936e86d50377c1bf604664278213e8557c17d9143c86b4433d0d32862f29358297235ca080286524497a1b691b6c8db746c7836480d940d8e06cf01bb00e2c072c06e1837ec0e3404ec4557a150809f404f8065f22e68478a895e44510209915ce090f10af09570537024bd13ae86da46c786ec824c2328d4a3c25240ebba2abd1af68d7e4539894b019dc0cf30497a34480d6006c1035d07e6c127c85ea462f23ac909780c460525866f8657c8ed447bc1f79164e07e44525894c518747d760c2857720ca4871a072d844742ef483a515fc1005121c085304fd0a87832921b691b6e908a46c781b2819bc072c33ef0dfb46ff21b281b340db7071b9fa684ab812b8be1c94410d942358425602e58125e8db646dd236481b340e4e072b9f3886db8393c0e54092f52630c9f9281a1b281b6e092e44b7812e0155e98050bbd0dfb038d02abd12e6177a224a24f04365036dc3f76092e44b782abd1bf48dfe46c9036681c4e0e3705cf85de8329237ec1cb66a464558a33a0365024bd09588d621ca6872a472ba363c0d940d9a06c7036ec0e2c071a06dd024bd125c84ac1197167f886896ea8200a214c2454317919ae965e1ae50c7b029508c141fb69316125c86da46c7836ec0e18071004a522cc80ba82d8e11de31ea48968aa205530916d25fc24bd48ce24ba0ca4a4b245c381710488623c303dd284890c8007f44244024b9452a2d8e08028bc247ff89295131c04c803cc2403d1cb4a3c306c903c5d1bdc28fa48cc24904807a1cb11cb68e5e46c781b281b3406da06c981b80125e892e51970919d249c665811dc252a4786212243200f7387ff88f0c1eeca1224200a2f091946865247ff817f80c80063e07f5232bd09100cbf049721b691b6c8d8f06c9036381bcc06f6038601c400e38072c06f5028fd0a428be6465f2283d0cd80b6345b322cc910ac063a0479967191979048909122ffc0c0406401084851890b800b7a07dfa1d18444c2bda1784865247ff831a81ff6a3c307bda914516f424221fdf2122432003fbd0910092e4b060a3f87ef091011ffe07ec42e002de844ce24221f7f0fff03fc22de9219419491ffe243145c302e1c0ff085de438d21b281b6e092e51e181ee9091024220fe9040145e12907d131c04c8121408f0c78bc24f914ec40da4842848812110796865f21cb11b1e7c4214968afa125c960c0a410bc24651a3ffc47920e92119988f0c1eeca3fd049721b690db88d8f06cb81c701bac23ff5091217f817fe063e05f323179195e8d7246b9a33b80cf00d2b034c028391bd43138d7ec3ffc47f23f0a1ffe048807f521901091410010802892e436d236d91b6e8d8f06c901b281b1c0dbb06f301bd80e380d9b06fd88f3c1294a12251a908f89102e847632a504004200a2f091ffe05fe05ff8180846a40be6508482bcd467e0817455d83add107e162704132134041f43ffc14fe0a3f4557a283d14d43d3a4784848a0d940dfb072d961c832921960b4241491168c17f817fe0c5e46b9235cd19dc0678069581a600c828ede09a0209a141c2267476923a308030bc24651a19000c7c0caf465f88ddd470ca3aa11c2092e8200a8e6447400f7344870242c104c883a023b045e0d0b41005465c890f06df220990d94083a342d065246c72364d1b1e06ca037e038c81b7c0e5b065f28e281ee68ba7024305cc82ef4242c0a80094a44ab8aaf85e1224bd0db486dc46c78365c0e380dd611bd0be6829322db85d382b9c5b34185009d48992333d0401432923db91f7e8488049721b691b1e06f6038101c400e580cbe45d38150016cc8521442b0aeb83650364ccd1c100510a6090a04a5212b012ae2358436501ba81c76108313a7065246fd81c681cb60aaf489305de820022ffc0c0421090579a105857b4369d3ef68d8f038e10838497a8cb84974312862f410051294848a423b036c93e9e209a1ffe0e9207e12434457b4255823342f090db48dba46c7836680e380e5745530cf6509e233dc17fe5bba12168baa0802890f45d90401432928bf9164e2319041322428121e094a42560255c0bbc8aaf466f05d686dd28c391b340c22072b86508329224bd125c88f2023b0252912de04b80557a17790ccc2e7e178486da46dd2363c1b34071c072b82f99184c19420d828d864677033cc1ae40d630cb88c5e8bc7a2bb8595905082ca1999839508ab1184419420802872c472da39791b1e06ca06cd01b681b2606e00497a24b9104c8486023b094a8200a394d1cac8e5746c78365c1b340d8e038e037581b7408264fda220e8497c5e4c2724126114ce10364517029d8143688eb127d0dbb0aed10f18320a2bf847902b481336092f441f253006db436391b268d8f036501b681b7c092f4497223bc090c252a08942c3a44d2328e0c800c7e44a1090f104d092f488d212b08ac419491b7c06e406fd81c681cb60cbe42a102e9c21ac0aaf4cf4094a85e1238ec0e540be6432822fbc64fc363c38e42e4c0acc05e04719238cd1b1e0d9207078384c9ac410050acc08f202bf210a841341471151428da0e208d8f0db50a7e026e041390d940dda0379037ec13ee8aaf44eba29b8205a473e17849fb44841817f06514291c519444782ef42a280a8c7c7219468d7b435f235f91afe8cee033c033cc0cf406c1069f81aa80d7406a4062f231180c000caf4579a30e80cc00b3a15972250465320e28743a24e8200219d919de8cf2467b2657519dc06780679833dc108c0d7b0350836181acc20910bd50676509e233b817fe0d7b192f0c3a195f1b7a415b0d86195f0fda449304004b0a065a50830231e08008ca3509d019c8430ca1ac511421b051b0c8cee067981a881aa60d7206bd833c81aa40d63062f2889c0bd49b7a42fa0149015e68c9744230852c0cd00817504ea20a832e81faa44028bc3020021261149620e948f9a47d442009a85067705e9025980c9e4689034ac1a660c5e435f235fd0c00060105ff819e00cf40d1f034c01a9015e68416040ba13300842199e450f2283911d60a37453b093e8200287c842120c5e46b921ae919dc0cf3035001ac01afc05ea42fa02bcd108c8246080084984651a3ffc0fd4a1d142b0030dc0c380caf504d819a019ac0af3464ba21181af686be46bf233b80cf00cf3033b01aa80d5c0d3b040ba20a80b3c8b9242530254c1496153a080085ea4358235891ac68d664677019e019e60cf703510354c1a540d6f0693833d843728aef04230205d1054211e4651a19802cf4100115e68416040ba10800844211e4651a329823e689d60545027a86254849843481faa422e2109062f22bd90d7486024217219a057b21a890d48a1094677019e80d600d7f10b285ea82002864d15be06001084884f02d4e2bde0bd486b0467701a881ae40d7b0b6603179423c8ca34653047cd0a48828e42940c5f46b9235cd0d748cee033c033cc1a240d1a0354035780d600d6a036081aa81ace0d8a06a3835f8426ea10242002855415e6856102b00205d0bd4842002108108842c88bff192f04984651a3ffc0c08863e0320032bd3eba8ba3054b02a28151e0cc6425b0171849f4100115de0846040ba20a8105605f602f5215b80b302cee169c16620cec8cf24677033cc1ae4850221a284320679265a419e6176c18bf049844a9025382cf419d9423a33ca0b3421021094819c818be95f04a16a35c90d748cee067981ac01afc212a02f52292c9db41808ebbc84640ce42122461b817d015eea09b421305ea4358233b8149647ce149677be19dc0cf306b903619081c844518a40bff030002bd90d48867a06bf8c97908482bd90c040672062f21ae919e60d7e3aef06a246a3a33b819e606c1035d0598062f4292d0804105040bc10010ce420e845e1883a541d4860005ff819390d7c8d7e46bfa19e019e6067a069f81ae80d480c5f4579a30e8082c2b2e2598317a254e7d8a19469b7a1056a3298351c20df02f5277bc34c81ac208008ca349db082e917d40c9e46bda1af91afc8d7f4677019e019e6067a033b034ac0d4006a806ab01a600d7406a405978317915e6866a033402118102e85724415016a9143c8498505da2418d49c28382874100118be8d72435d233b819e606a006a3835f815e6864e4423031f82b94328d195e91f3467701ac00bd48c9e48cd107c8821a45d8497482740bd48d62433c035e8190c325e186e14b8192f0ca3435121a9119dc067a0360835fc195e8668192f0b7e1e0d0ca345e1830dc0ae48caf463f0c97825b093e8200a2f09125e86da46db236dd1b1e0d920365036380e380d9b06f9037ec104c8be64557a473041f42bdd2d682bda0bd48c46195f20124219047cd19dc0d120b0a01ac023ac840049db010600bd488c7468321a1119e60cf706a3835dc15ec860018bd0400424c2328d097c086a100d065a418be8c5e5020080ad19dc0676069b81ac00d8216c6440ba24c8408685f409ba817a915ec8c4606a3a32bd0a7c66e6080091c4442391de901b02bdd15ec85f4030004dd4404297550677034f8565c1a891a8e86a44677033cc0cf406760b63234181a1e1772118f0498467f01a041a1606a20463a124915ee894e0585844c8200219d80d60081742f5223f80be8477a27760af743512351d19dc0cf30b6323418846465c064f429380a483bee178486524619018684fd4136851bc1b051b0c8cee0679835c81ac6457e08028bc243292313c104c99c144298213c186409f744eba29bc197c866e3fe70c4f3fe70c4f0ff907fa02ef42f09189e0baa04b906a6413ae69fa30d660a612e6199242a08f6685c98b2e84fda13f1085022de0ca48c4f0fe8a2ccd174e19e80b3a032f912bc8b2e422902c4c16968638063985a4817848be6426911c78200a2f090b488b4745fb87f2012bc841c0589856c83292199014d631de0bd48c4618bd09ab0bd50401460b813a913a6899b04298826848785d68200a364c1b6e092e4497a242883ac7e1c657c420c27541005106c08f745c988a68377237791b1e0d9206dd836d81bf4094a4bff092e882c092f84ab0256c125e85e0488f0db783292196017345932334624ba12dc252a12ac762a11a488d34be202278811419493e32112f3eb9065246d3a36ad1b1e0d9706dd81cb00dfc1a9112950d8f06d399a38b050bbe861d0c5f8b15224b912ae19a34329236ad227a8d970333117986c7036ec8114100517848da746d52363c0d940d8e038e01ba813a684ea42670266c17cc89bf104d0d9303750274d09d489ba33ed0b7302db0784855902acc579c2c883f2477bc62f4328d18c40c9b433913b4833913b58d0702abd2dc286fe44598365cec64275c1bc4072434fd0e32481d1e47871727d391b241b220e2c8e2e46c7836481b4e06de335105e04bc80bbf8200a2f09189e0aa206738403d1cb49f1946c902638131e05f006f183928b29c31e864fc15d857f41b280dd45a4a0ca48a7e06451a9683c0a2dec783c120051bc100114ce0c9e464d2307c183606420507066791436883209990fa745bd8f9f8f8d8fbf863f8c9a864f2306c0c1817aa3a383afa35fe0b7b1fbf072c472da39791b1e06ca06cd0369c1b2606e033510dd22d250ca34ef0079f5194c0cbf0533832791af686be46bf21b0119dc06780679833dc0cec0d12069581ac01adc0d1f034c034fc0d540d3b06a781ae80d101da10f710328d1ffe0f0647af23a1c24061e4d48fc02c9820f80c5f42f5230d80cc005fe3d990400424c230e818b49563462522e3817860f0647438480c3c9a893e42a72759814ec049045070239814348817442f04cc8901879350a9c8a730f4f07adc3d60900f43962396d1cbc8d8f0365036681b4e0d9303700234d3c6c99a842280f138200a2f09156c0ab703e821f5116f6592a08028bc24f53a77c93d3286ca0263026380dd4273a0f240fbb47a3a3f2916f616450d7c22abd14dc6bda08008474050f216791056159217849df243650364c1c761a7845f32369d0da88dab46c7836481b2e0e0f06f90384c0dfc0b060557a79fc0b1c8b1b45c982aec159c11941f7d0450044f8a728f1703d793c82100f0651a19491ffe0f06476f03c9c1f4c0e8708f9a33b80cec0d1203608327924060caf46bf21b01199e0cf3067b832f90d7406880f26a47e03c360c5e462d22c990c3807a44537868382f6e1a1246d3a36ad1b1e0d9706dd838d81294894b3c59040049e42248d346e88e62cb70d920e610e32471b2363c1b2e0dbb06d599a883962396d1cbc8d8f0365036681b4e0d93037003c9c1f4c66a20f240fa33351056605c9858c871905e08915079e863f031fc7b9c4b2c6a7c14e0d51c126119468652468901ac00d820d8b049f217a9195e8a7b0667818f819ae8cbe42e802e685df4126119468c9e46bda35f919dc0cf3068901b041a7612030657a333c19ac054e4533024f912be0fa6032921e911ebc8f2703ef25edc34248da746d5a363c1b2e0dbb038b01cb01c6c094a4807832f917340bbe42f0216f02eb436a83398889f11a70ca34ef2832bd0d828d864677033cc1af60d630cb8864e8651a31180cd005ea4ebb064e88fa9ddb85c58cc6869581a601a7677161d0e7752194686940360832bd0c480a7a13dd1dbc4533832791af686be46bf233b80cf00cf30689034ac0d300d3b0ed083c190930920302a7214e80a780a0e049f2238c50dc13385f343b783b6e9d8b1e0d09b6463f8cd78ecd84f40193c84984651a35ed19dc0680069301a500d6006c106c5817a9195e8a7a031f0335d13ac13cc4b04025a8457c1001093088d602360a1b864f2670c50dc328d1ffe0c9e46bda35f919dc0cf303608353c0d740caf483d21890164c861c18b50dab11a511f82bbd04ac0ccc08d3820022ac81566080a040783e7d14960c9e46bfa19e80cfc06a4021b057a86bf233cc0d1c0d3b3aeb0a4b0c9d11830d6104984651a3ffc14b6049a024e025f8bd0412611946852e141d049847ff82e9912c6096b0a9d0498425812c9824c2328d14b40a67195f0400454f82a8c38ac9d54476995ac8d3c21b5122fa8d9202e60227ccf7432791af686be46bf235fd0d808cee033c033cc0cf40cf7033b01a001a2406900693034ac0d500d5606af01ac00d820d8b034601a601ace0d6b069d8353c0d74067e0344074b10e940eeb05e5058192406050002809c698e8a874603a380a0e0e9306de4e92414000a02718608009d1d0e30a671511cc15a8421108178e3b1c8582002126111ac08d709210a920e370283850d4722839608bc30300826ac180c0c0704d7826c8399e0c5a462f2164039dc8a92025f0480d0e700e7e073b2399d143c8e734238011d0122e0b2f074522d580e8c8b760d7d06a68342486d44d7b23648172c089e33dd04004651a3ffc39c008174e5c220a809208a2f047d812000a9c86610da68caf82002126119468fff0403024dc39a20caf453b8335d18768b230591021b82f2e174a206c8a2b3391050202a602a2c0a900e8702002126119468fff040ba72e1105411f80248223ec127c9b754e5c832bd0cc00b8e0593062c8e5a0cd7824c24f21124688e226af040047ff820a838d412420bd49cab4280014040a9871a608008ca342710726024061c6944d70515d2b5084160431020a80bec8490461b8275811f60caf445792308200212611946888a04458202c09b49230029d05779195e903645338123850f41001093088d6023619c588f904908200272010844084b0b6b09ca8e3e233b81a46164720710400433b01a40102e89b7443315d282002301823ea04d603272205d1afe88662e850400424c2235808d8143211f6715e08008d7b4360233b819ee069003440716426d410011af686c04677033dc0d20068804d9a10881096248e0900174a080084984e26211b01dd619c8052781d9935b81b7a20ff0400424c26dd11026044404450222c088c0738073f01d28100c080b0499824dc36f28ca34dbb06ddc36f41bd146530672114ce0c9e46bda1af91afc8d7f4360233b80cf00cf3033d033dc1a6606a00358035b80d300d3f06a701ab81b140d06069d81ae80cfc06a403440287908e00474074526fd10a000a8b0e082190437f617aa146e8480024606fec0bd49c044315030e818ae1393456582bdc57144f4d37fe8c56059102b889c9c18b1161e8600057b0aca85e1830dc293e956349e9a1610189418b237dc8c37083e2527d2ac6858427a705ea432086f4c0a9c85160491a6f8c18be93d3459102c8c437430e815960e8645c986f6918a60600023102bcc437431792726859002bc01d052ab285a615c50546048b8a378651a32bd18fe1adc453b819391af686be46bf235fd0d808cee033c033cc0cf40cf7034a034cc0d4006a806af01ac01b160698069f835380d5406ae0683034ec0d74067e035201a20204a0a37473b212000e8c85980dd322a48122e287a36a08bc30dc4015390a1404924739a10b03720861c02fa03a1926b80e8a45bb02e4c37260e6745951aed87ff8118918a66d361ffe149f462fa2bc810dc8b2305c902ce8563c3ffc0a900a1e423a012300b901b7b431503158293e858802b902bd8563c3ffcda6c47d0360c293c39e443b46ddc14044e3c475034946bc020041388149e1af247ed01261240012030db02142814cc0c9e449f235ed0d808cee067b834ac0d100a0e447d8490824c26d3136968c7f08f9a29dc0c9c8cee035f234cc0cf00a37434c023ec127c88e3143d0fff02f5231180ba4335e36920a0e48fa0d2b820021261194691f34677019d81a340d33035801b04195e8cbf064f21af91afc8d7f4360219e019e6067a067b81a600d5c0d8a069d81ae80cfc06a403440287911c608e6023a024f914ec08fb081b228dd12468502063d819080c821b16455902acc101e086e4579a2c8818ae4f4e0800881748fc017a908400c370a4fa12d92ac693d342e802e280b08062c431106bf51b1e0e3205df2177935fe0fbf4595875a85bb016f07df419490e580e63341517af42ea14bf8821a4d58d09436ad227a8d9702e511798d7121520d7342388095484140925104342f021b281c6c8d9306cb836acd09432790d7c8678034c0a1a8651a6b64359e8ca60d6e07b8821004b6853b831fc20c267b62c0c8f7746b9235cd19dc06780d5121a6014cc08e30a190ca34d65233b80d8219c8195f0d0b0697834e81af6064e4ce40126119468caf4361236191b0e86780679833dc0d340696068b0480c3548093e4d5806a9514cc08e30810054e8d5706a542a7414e809309aa4049f26a95352a054e428c0238c24842998d1945dd43dc42e68667412611a240d330bba893e8557a69210df8903a087d84018329237ec1cb619fd155f054408fa19ed8533093e8471893e865f22a18557c456c37e4328d1a248d164677033dc1ae40d7b06c38494462f4328d0cc24ed619468cd3066b019392334317a13f689f74609062686678cbe84a52257c49f469a0200c69ac651c36ed1b7c8dbf46c781b281b2e0dd20377038ec1bb604ec34d306940360999c8d098bc284692234d1166577e0d8293c918bd0bf206058be685e12194914d4099a0d24215040a840a7e04a5236ed1b7c86e046c781b281b340dd2037a0379c1c760e5e08e381420197c8be64639051285e122abd2aae06fc46fda363c0d940de6038e01ba8139c91c702752137017cc850805f78512824c235ed27908cee047197338651a32bd0d8286c24677019e01a74069c029f054e85e1236ed0dbc8dbe46c7836480d940dd206f1837b81bce0e3b04e72283c099c09da051f22f99181e13f2178486ea071d95ee84cd18038200a23492f8808b3104d0541022d02abd3000234a19be32fa18fc32be0ca486da46dba363c0d940dc60396037ec09748aaf45d5029bc65f41005087c043a104d0d7218bf0e5b0b0d111a84cd882686c72364d1b1e06ca037e04469095c2abe1b86257a19468d330360828cd18fe32be0ca484ae029c058f02ef4328d0c84182946bda33b81a6606c10bc00a3382380292cce2c10050ca48b7a0bd78209908ec092f4be1a1b6921148b9a06c782e9cb364266c4e7436a81b7c5946155e8536197d199e4ce18c9e8cdb19be864f214390d7c86780d31040144298213c27f4328d193c92cc06bf2317d19e60661069d854e824c22a2809680c9e496601af91afc8c5f433c033cc18740cff0683011302314100511a488d3445981168b124100511a488d34427820d84134292c14ce286a333432be1714331a0c48436a08a0234e1b5695ea0bc104014497224bd121440ba0ca4896f0543024b90db48db746c781b280e58071a065f217282ef41b681ba406fc049522739143e2abe19468cae03a503bac2c0c8fe3435d265a519e6043202b08351c57bc2ced192e856023330bff0bd5040046bda35f91afe8cee0679819e8c2ac10011ae486ba46bba33b819e60cf7033b034481a8e068430a304cc143d0676467b233b819ee06a206b90359815e68c5f42fa05ea84dd09d3841f882687bf05e847ad42f090ca48c4f06190186817ae05ee03de2137009f88de246c7964f8485022d825d4609c64f426ec5f34646432308bc243292313c0a040a8b02a501d780eb48ea6465f2266c0e588e5a46c7836481ba406ee071f8371c1bc604ea44e72471c185484dc05f701d51193c89e24321035ed13e609f20677012e91a6663a61cde611608008ca34c82231881d340778075da3f191fdc8c9742c9035ed1afe8cee033d019d80d480817486882b7857b4194930980cbe4aab81cb11cb48e5b46c7836480d9406da06e901c981bdc0e5206f3860c8141e187a0c75a58191fd68f77435d246e8c14c63941d0e630608f8096e051ba269827f41001093088d6046b811b012760406074fa3b8d0ed887664525816480c84182946bda1af91afc8d7f4677019e019e6067a0348034cc0d6006c1034c01ae80d480a364287231792dce89c6030084da824c2328d313a07c10757a3efd1f7c8f6e4525860a51af686be46bf233b80cf00cf3068901b040d300d3f0355036281a76093e4b0a023ac14cc054e450f229dc195e85c606632167917d40c3a0ac90400424c23ffc30f60eaa0759a1d690ea88a4b0321060a51af686be4677019e00cec0d120699835581abc0698040ba24f9120e0ade04758299816ae8a1e44c902e9914ee0a3744d309ce82c9187585e12242c147e851e43050c8f85258617c1f160fdf4c35860a40c9c8f72463d8242c51fc35ed1afc8d7f4677033cc0cf40676035801b040d7406a4086896e78200232791af68d7e46bfa609c19dc0cf3033d03e380cec0d12068301a90102e90d10b0a02bd91094231a1d360ef203ff03fbd1f8e8fe74c16075e8200212611314098b03b001e300f288a4b064f235ed0d7c8cee033c034480d30093e4475850e86bda47a46bf411e01254890b0284040312f44289a0b24182705258c9e829201908327435ed1afe8cee033d019d80d6006a4086896a483d425f11113606d4486704f28200a23491b4e8d8f06c703718104c890a09750b060b1d0c7a222f0eaf42db075a82dc169d88ac21b281b6e092e425c025bc177e8aaf471ba36686ff4471c09d497ea13c506fe46cb8dab84b78aaf8329237681bbe0dfb038d0396c09d809e24557a25cc150c0bbe46650cbe82c5083e861b156383210b5685e1216052fd20bee17cd0bc242bf218182c0c5ee4200c3ef916d43efe09308ca346bda35f919dc0cf30689034980d2806c1069d85850127c89d6081b022b8195e862413dd0d8e46c9a363c0d9406da0719036f8125e97320bc104f044af2266847b42fd83104226c469c24bd22ec446a080285c00497a24b9177e883b024522d782bf420d8107413c21b1c8d9346c781b281b4e0dbe0469a22784a5419491b2694bf436502e9c1b7c0e5b088d258684a5410d00860515e080084342e7509a318ed0c1e234b04984651a29680ce4153a16ce0f5b4339016f00f60848003210248d2be8193a0800885b043188178841963b836d236dd1b748d8f0365036680e38072c038d0395cb874100109308676068905a7840bc29dc657c1c111c16870646c781b281b2e071c039601c681cac5c3a11f60a76146505921f3f0400424c24230129c0817447f091e86c3166086cd01c78841c37490dd48dd646c781b281b2e072c038d044691cac5cc617fc136a0d028d074677019e80d82069e0b30054e8625030dc62d410012e8c08c742250205d0cec8cf2467b233b819e60cf706b9036181acc166022bf06814b4ca33b80c3846d62314272a178486cc4b9823668184c0c22038f0be6821808178210881782002205d10dc867646770cfa8689093e8256094a8b1d8bbf86c72364d297e8d8f03650394c1cb6163b22351725075322818753c141014161e7a080088fe047d8205d21a8867644bd1710833b233c919dc0cf3068581a289884246828d42828753423fc11fc3dce0d6096f54677011c8af7c2f0916fe05e045dfa58ed18440c2617cd16fd09c90400424c21008105e09b742302301c180c096a16af0400426a043240bd49603102f09234249211f8b2b412610d608d634677033cc1a16068a2db50d660bd50ca3430b030b83174158457bc239c0ac259662d401660057ba2bd918be85f42d430aaf437e21bf91b1e0d970b13836ac469c24f92406047e12470a0a1e2506924b2b892385038f5b85050f46820023ffc08940418041702e482cf4100115ee8af64b522158415bc419209308676068901ac00d82093e4b3005ac91a0c86844b4ca33cc19ee0d4706bb82bdd15ec8c5e42fa018002f541001093091974463a22ac09640817420c020b815ee91d9123f0561102f11a54b4716a0857ba2bd90ac0056e0bd5060e060d05ea8455893e83b803a281ebe91a51d6706814342233b819ee06c106bb966e85830b1e8200a2f09098c098e139d06b046b1a359919dc0cf3067b81a040d140cf621730cbe45cd167f88690d8689e48d1284af22268b3a417582ef419491b1c8d9346c781b281cbe0e5b2a9f0b9605d782cc82d84313c12bc88a3165d082644d185148b0a87e48b300c5f83650e5b83960cbe8b0d095e836c01bd81226147a0ca4894a44b902ea8119c8cbe45cb84548651a338885e433b86c5c274d1b1e374a11f4205e08e4124a15ee91d90925067a1a1f08ff047390d4826e09f7831304fc833705d684a521168469437481c7e0c2a13a705d6177d089f1635105042bf21b28705c219810bc515e0df886fe46ff2363c1b2e0d9a06dd836ac1c6e4102174e32fa0ca48ca243282331c19b432fa095424fa0ca488d2425d236ad17540d97065f21bf80a6c2abe19e60d7e0c9d092f48bb105086cd071e8200a36381b760826444d094a8200a1b201bd40826441b820d8511c2abd0a8032fa173432fa14d62abe0c38452a0b800b7e1f7d0b231d65049844bd812f049f43e181f76875842c910b982951110836d2363c37b42e5c65f442284974100126da27ba1946861606170c5a84cb09ca88e38be687ff819391af68cee0354035581abc059845d30b5782002248d092493802bd106c0467b868885cb094a871d8be688b30c5f8685849282752471c0c282f9a20cc35ee1b2e38da0b9845f611cc205e0802872c472da363c0d940da706c98234d089c209a2bb08e872bb7061217cd1200240705d412950d8f0e5904004ae921010101c05e405e7155a8651a56b42b7215bf0ad4230b8185e05e205e5031692b2c8d72435d233b819e60d0e0491a124911c45632080088060405855142ab48c47259b0400424c2328d0c2c15a844450222c100c080b0aa285569188e4d1a0800880a040782f1c0bcc553a080091f20491a12492b2a88e20aa285659188e11f5040ba212c108e1549467701a5026ba13da108e205e2b0a515e080084984900024f911f411f34677019d82964205e09308d12034a01ac0127c90bb029e128182002328d101c080f0ab9a1858185c0caa062d235c90d748cee067981af01a1c0d7e0491a4e00327410010bd491f203582358912468cee033c0212c11fe08fe0423835ec1a540d7a0812137f8651a32791af686be4677019e00d820d8a06630caf8793154e85bd81598a56c1bd11bd48d8f06c9036ec0e580dfa0849135586670cbe8200255291026074a246b07d228af0d0b0471849282002439840bc2f0c0bc40bc605e381790278411f208fa8248d0924847c0a73054d828bc14782a5714c5464f235ed0d7c8d7e4677019e019e606c106c5034ec8ffc100109308fff040ba5178295c844404450222c088c0e6a039c039ec1d1e0e92474b03a6c126e0741422f0261c24600ca347ff832791af686be46bf233b80cf00cf3068501a800d500d5606af01ac00d820d4e069d8353c0d7410c54657a30dc15c60b2645d302c4917140b8b033102cbc1d14854e450902dec14e6053a088d212110e7886ca05a92293c1bce0def063d8283c51fc100109308ca347ff817d0276c8c9e46bda1af91afc8cee033c033cc0d8206ae06c5034181a760d4f035d047fc18b486240657a5314102e8444044501180298c0b2642b013d382c213d182002202c11f4514e0d940dbe21250d921b370d8e46c9a363c0d940e32072d908489540caf8651a32bd190c86c2433c0d7a83090580864f21b0119ee068829191480294114a70849044690d940e1a070f94a186dda36f91b1e06ca03870386816662d1e29363aca193c85f6435f219e06b3c100109308ca3425f0522d14b40a5b02a7234e91a768cee0679819d81a1c08174473049282002126123e411f50491a1249102e882e04710514d096451ea080084984222022281cce84be023024b2c6834164028c8147449d98e678a3121f79164e040043e201f911d64920008fa8480c0c380817462fa11281aee91ca118f1462459587de87ff87ec87ff81d0516563a4a0930944c0a2d21278a064512928a214550200247d440bc23880f8804984900093e824c21270240011f508f91226859101870a16c1001285608174a22225dc23e4124a09308ca3464f235ed1afe86c04677019e819ee0680034801a500d4006a4034402bdd0924892242c902a4812f41422452f124d857ba459462fc19d919de8cee033c0342c0d440d7b035084f8049141b0128388cf702a301a20249419e06a7435fd0d80867a067b81a480d48068802bd22489115e05724812a4df4090009b644cb118e82002126119468fff08fa8480023e4122644450222c10160933091804f7809248922454904f9c195e8c9e461b835ed0d7c8d7f4677019e00cf406a0035501ab81b1406a40663215e9171e857245a78b3b8360a1b0919dc06780351035ec0d42057a48f2064e88fa0328d0d820caf464f230dc0d7c867803570362808e80fff05c78299c6634328d0c4810bb48798caf834a01ac0217627ba19dc35ca1af686c04677033dc1a24068827790400424c2235811ae4c4e240011f2090184928200220cc0830049248c788c782fa032792334317e0800849844450222c093c10f8491801a050d088cee067b81ac00d820d77219b0400424c2471115ee888a06a32351d0d4886780679819e819fe0d0606878231d0924894e0417044c8327218111af68cee1ad50401488d21b281b26082642270234d1b4e8dab46c78365c0e580e36223106ca1c3f0d93104d08fe26fd0c860c9d08ff190d04004321016a01246892242a3020c822ba409608008adf0213017a9124686b046770d0b88da0be6821209eb834001a500d6005ea485d827b913d684d8115f0c9e44eb235ed19dc349a12948aaf488f8dbb869309d687ff81aa80d5c0b920b390b060b1908fb127d06ca1b27100f155f0f26020021261253c133342040222811160e76474d0201824668c4705e1832791af68cee034a013d909a80d7b435f233b80cf0069406958347c0d3009ee42a2014e8141c04cc14350400424c24c6110be131d0940247d423f088d6046b824d81d9491f20623812410a8c0c9e46bda33b80d000d26034a122e83bc0327923f08d7b4677067689878100109309312446b047c84914480023e4120312470400424c2235c25d61280496aa2f0c23e80676068901b041b1612030964047c809248c9e424c2328d0d7c8d7e46bfa19e019e6067a069f834ec0d481209049f2259812ce054e4330832bd0c7c335e08008bc605e5832791af686be46bfa1b0119dc0678033d033dc0cec0d120350034fc0d4806880901812492412120e2121128045e184ad119dc067606890480c25900c5a435d233cc1afc327a12cc153a08008498430002ffc0c9c86be46bfa1b010cf0067a067b834fc0d48068802bd2124910661209040ba23e849f435c81af60c5a45ff864e8651a4a9c18b48bff062301939195e8d7b467706c18651a35c90d748cee067981b041afc0caf431f064e824c2328d0c2c0c2e061781d281dd605e203d9231691ae48d73435d233b80cf00cf3033b034480d280d3f06870351c23f012030491a12492412093e44b3012c84f7448cc1cec0eca091aa32791af68d7e46bfa1b0119dc0cf3033d033dc0cec0d120350035b81a7606ba035201a2023f012030491a124924ca925b18950400424c231690be8057a4213015c9102e847e0471093e82002126119468cd602a72253c127c88fa040ba20cc921419390cd032be195e8cf71b0f0498468901a802406093e44b3011f80a9c8d3b46798351c9054126119468d120350035b8127c8c4a423f019a00ae4064e42bd247606bfc17a923e81ac2240011f208fa922d853d01890916422bc86543a1c913c27b923e81a5208a00da711a7089f12950ede020021261240611f80491a124923e68cee035001ac00d8205ea464f21af91afc8d7f433c033cc0cf40d8a069d81a9023fe093e423f023e8102e883302b9057a82002238808e408174565810982bd4126112f40977127d11f41a2504984651a253c0950054e453d044f8657c100110be0867102f06764677035ec64f41a2119ee06c0193d0cf31ac70aaf48e3a46e0133c099b14e50cee067981ac00d8206ba21b305a80ae50bc242fd11d282002216810c4205e097c059204350248d15ee8d0f433d06a482dc02bdd0d48867a06bf8c9e85fb8cce84132214c4fbc273913ee89da13af09a304d10a72867b8684861f026884f1c2f0909d48c0e139d059204350465d230e2bde0a0005020753a26ec4e7414000a043a9e19e635fa0b2446960ca48b9706658b1f835805ea882f89ce85e1246a817cc89bb04e72274d13360c0a04eb84fc85e122b5809a00b1b45f704ea8851042c0217286814342233b819ee06b00360835dc86cc33b8358445706bf419002f542c1858d412f810d40592118d04740b3d0efb4321078483dc219087eb4461868742dcc10d6064e48c489ca833d06928349219e86bfc351d19e6341a23001afa0b243aca19dc35ee1af68cee1a6706780d55060a13a50c3f199d0dab489ea365c172e0e360bc106ca06df094a83650db785e12302c1814337e0ca48dbb43702363c1b3406fc071903978155e85e045dfa2e5c89342bd90d748cf31a8f0cee067981ac00d7405ea430e0c5f84e509b6867986ba8832894a87d1a11403d1419491b7c0dfb038d0396c2234894a45dfa25cc17540aaf43330cbe83d4211403f442278113e3d1e226408d346d3a36ad1b1e0d9706dd838d888e41b281bf62abe186e331a0ca48da746d5a363c1b2e0dbb0396038d812948cbe45d50bbf8200a213887d41b286d54150865f4100517848ab602ae03e8d0b9805e0487a0b1a866f0cbe832922ea812e60cbe4557a1cb11b1e1bf20d941c6a175432fa12948972177f071a072d8403c2f042f091c76072a05f32327d1816328a16541f9208028bc24263039c81d8c078e079703bdd0a0c04400828227390d941baa08008498440ba24f9109404bc118d053a0523851a8439021e841342af8587c1001093084440445046188640e1386b1a33cc6c3419491b760dc6039610d886c78e328200a38c920e88d8f021d010f88634328d0cec90e021610ca346892428919dc06160617103985e122fb817e6328a14f427ae20f4431612948cbe424302a1825d41001200a126219e633ca0800842e20cf0c3b18bf0d921bbd0400440903a68862c27584f74269c27243648719c363c1b1c209a194690c04617042ed20f832be19468c5b462f2185819c632be19468c2e21270400424c24298102e8456021702319211c097b127d0ca3433b233c919ec8cee0679833dc1ae40d8606b31098824c210c82118108e127d0ca3468921a291a2c8cee0679833dc1ae40d6306c3841e8195e8ce3083e03179188e17aa098004c21295049848400ca3825e022b8463425ec1126231e0db48db746c781b280e58071a08078bbf85e12309c18462f9a0cac24fa09308ca3449d8caf8671830dc62fc33880c48317a125c892f4487823c841342f091c64871a46c781b281b1c071c06db81ba817cc892f46118417c4e9c10c840bc33b86ab4363c6ddc205d1acc8cf719ed0cee06bd864e8200a2f09137e0c0e0413220e8275418702c3412b02f0418484e9c363c0d940d8e06db82099121e24ba1cb6100f2087040146db81ba82090892f441d09ce8200a364c1b6e08264487092e86d5036f80e3408d3446922efd0bc0897204ad894a86c78d8e86b90c5b82930307c4e54299c148c153a08028d9306db824b9125e890e023c082686e9237591b1e0d9706dd81b701294890b125d050013d50a7a031209ef84a5222c8413414e815140a0e0a19065246df01b881bf60e5b080782abd0a82054204a5232f9113c08ee05cd095e880206528233227c8278410051b260de706f5820990a10047814471002102f0ce706750cbe8679233cc0d1424fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19769 23864 == pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19769 23864 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b58 : f 58 = false) (b60 : f 60 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 78, 90, 99, 113, 116, 121, 155, 169, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 116/2=58 by decide, show 116%2=0 by decide] at ek; simp [b58] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b58 : CertH5.Sinz.extAssign p w 58 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (58 : Nat) = CertH5.slot 57 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (57, true, false) (by decide)).mp ⟨i, (coord (q i) 57 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b45 b49 b56 b58 b60 b77 b84 b96 b103
