import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 4496351235)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))))) (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 26939175854089)))) (.fork (.fork (leaf 44533509398543) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291364786691915910) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 101716168335497)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 33538124849165) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 91277957943850287122169870)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460773)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 97926681079912863791333380)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (leaf 127007486173319)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 113813212455051)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439695047) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 132506252353741) (.fork (leaf 102158438020456222074355730) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (leaf 105785658228184424664186958)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212065) (.fork (leaf 123710025179297) (leaf 123709890961569))) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 132507192074449) (leaf 149916247450678124873580752)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4292907) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4227397)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4211023) (leaf 4260175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4227409)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317)))) (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 16308863020)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 131953475846196) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 117661435084876)))))) (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 131955086458956) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 14362042454) (leaf 14698594390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffc0fff26c496be98ea407f103f903f991fce07f4038f038f80e820742075f03afc0f5007a907bb81ef00fcc0fceb5a907fe07ff16bc0b5d0850e073301d481e7c07a96cd487ad83ff03ff81cfc0eba07a701ee41f9cd9a91faf07fe07ff03ffc9b125ad203f881fc81fcc8fe703fa01c781c7c074103a103af81d7e07a807bb81ef00fcc07d25e9687f5852b21ff81ffe59af2ce916aa8a88c588d47fb039181c8e0746074701d900f580f7f03e003f580fec0fee03ea36a99b3368569246e815f01f2e87dc47e335bcc3b76da3d290981400141c1f25478323bb90ba209cfafaf0fff0757b666d0af9687214ac87fe07ff95118b11a8ff603b201eb01efe07c007eb01fd80fa8d99b42be03e5d1f8cda3d2bd683bb90a1a57f242d221ff80ba2061c05dd02ed816de86e646e72373d1a7c06a0035101b340dc40701035801bf053885a6b42b501f71b4f04758b4e35a750b28a2cba2a0429590c4a8b2f029518a9852b218950a78a5050637a2cb8c72c29590ffc5a461075076ed1e6c8505078f36934b4aa867a467ba327c194c0c9e065d81161115ec9360783213980a4cd1ba08008b47455322a9d152c0a97054381510c9743319198e8c9f0653019700cf4065290370cbe433021985193e0ca6032a032781976067c90370a5642d2218950ffc09c602720139414be0f064777276ed0a1a577a6b79818780c380bba05db01f7116de86e646e72373d1a7c06a0035101bf80e0206fc2c93031bd165c052931cb0400452b22d1d0ffc0fff26c481268126c0937038201c180e520e5603a881d480ea80eaf43ae03ae80ec20ec7440381da10adc4c4203ab21d650ad459e92cf501d310a1a0bbb027482f9d14ac8ddf4378234f80d4006d40369036bc1bfc0aae26840a7690a2a053213cdb02f8272d9e3852b229d8093029f5459d05944e30c3ffc141c04c0532c2335d0cd8866d426601944194c0654032c832ec0cc204584239222fc443c2198b34059b56cd4215f095e046f403ff163650adc59a226c4966f88f48850e038701ea80f62aa0545ddcb81852b336240e220f3e07bd01f114d0e8bbb0274c2ab87ff83e980e740eaf03d101ed23d141ff80e90076607af01f081feec7a4a88d599b443316680b1ba8e7e075d03d380f731e92177c0e8703b083d581ef71e8a0ffc599743b0951187f7429590ffc4d892cc1a12680e0c0e5603a901d501d740ec743b4362b00adc352e208295ce038c20c47429c0be7852b216910c4a87fe2a23162351fec0e46072381d181d1c076403d601eb41efe07c007eb03f5c0fec58ac2c92215a491ba0f9743ee36529138c04e402728297c1e0c8eee428695c9917740bb605b7a1b991b9e8d3e035101b341bde06fe035801bf00c44d92614e2031bd0c880fc6429e22be8146e0f1e6b799b0f852b22d1d0ffc1f190f5695f30b2728500028681430142c0eee478f23cd93d5c37d16c01c7d083ff03f190a9059304373234f81bde0c47457d4cb182d221ff815f42ee21325a3bb90b880b6f452b22eeabf942959163d06d66a5c5738052b21ff8b22a8500028681430142c0eee478f23cd909ca07fe1dac0f97852b216910c4a87fe0623a18890ba205ca07cba2dbd17740eee4272963e514dc29c446af21ac9141c0d3e035201bf81bf647d10637a18401e6cc5161f8d0a5643ff163a9163c1ba5428e828f81e3c8f064282012800984866d432a01984d87c18950ffc58df4d1fa1b891a7c0df60637a18401e6cd7841f8d07fe2be687dc83ff1635c0e8c0ec703d603dfe3d2415b8b16c58bd2c6016320b19a58ca4287039981e7d1e9208b20e67073747a49a9710416c62c29e80e6c079e8f494d89158b162e81d2c07b18f490e07070f8389a3d241ca81d4c07558f490a564e3082f9d09d2a81a9b12049a0383039580ea4075403b42d4b838c24d40561107fe07ff13624b13e849a0383039580ea40754075f23b1d0ed0856e9b190ffe2c46b6245a88c07f107f381c781c7c074103a103afc0f5007a907bbd87d83ff03fd81efe07f6b11107fe07ff136240ff8d4460feb07fe07ff161ec1fcc871e071f01d040e840ebf03d401ea40f7807e67a5b05a443ff151181c8c0e4703a303a380ec807ac03d681f001fac57da6c0121744186c0b7e061f1617509ca0a5f077722ed816deb52e646e81f710ffc0fc6457d572782d221ff8b0a20eee45db02dbd6a5c8569246e81f713e321f3b1f8d0a5642d23602016de85c402e482e5cb06e8534053b0126053888d5f450701a800d5c06c20365010050ffc0fc6628b03cd913fe846c421684e2852b218950ffc581f4344a7ab4193e07dc465f12374347e86e2469f037d81f8c8afa0edda14100a040f1e479b218088fec8a4f18df0b4742d6a1ff8af9a07dc646e868fd0dc48d3e06fb03f1915f4580e4336a19500cc20a0e3b770a564312a1ff8b0060f1e430154ef83ff0d4b991ba07dc63e78fc682822e1683ff15f6caff2c8dd03ee35fed09cb5f3e14ac87feafe90a5643ff15ce06a5c57f107772143409cd5dea14ac87fe027295fa10a00050c050b03c7976b03cda0c4a87fe062323f198f9e07dc4d1fa1b891a7c0df62bc0816910ffd5e1eafb2295a0ffc3e5e0a720a7603ff15de81ddc84e507cba1ff8af5a57ca1f8d1ead0f570160a3dbc335935671f4e0b48862543ff15ed5af62a9c446af21ac10d648a0e228b034f80d4406a4079b237bc1b9e0dfb0623218400c235c8e0ffc0c476b9c32376bd7c1ff8af5c47cf0fb948ddaf25040043ff015f01f8c8a0e228b076ed197c866157770327c0ca80c9e033501a240cda067c0f570df45af2c8a96025b0ef702a942d1d0b5a896f454398cc82d221ff8ae701a3f5a97031190dc48fc6469f037d8af060b6f430883cd90a05145a0c4a87fe0603018041e3c8c6f4282018408a2c3cda0b48862543ff025fcadd20f976b930d4b8ae700c47462335cd80fb8d7530cfd268fd0d440fc64371235bc1aec0afa069f037d8aeba85b8030081708ace231be0b48862545b7a1710183e0b9e0637a263d6f600638ad8b0a5642d2218950ffc049814e2235790d648d3e035201ae41bf60fc6457f95cec18de8638058f0180416de85c405cf0263dad875a4e0c4a8c87064316c286f7aac3037cc16910ffc570054e2235791a7c0def062335c181f8c8b6f457f830181e3c85052b799dbb83ff12374ae441f72768a2dbe080285a4422915c015388859e06af21ac10d628d3e0351035181a9e06b906d7037bc1b9e06d60623a3119155c570605b7a17040b84098f42653215c55d41ff80c220f3647e3283ad15ff5bce0ffc0fc6457f81ff8ade61dbb50750297c0a0a0f36690983c79940e3c1a197c8661464f81950193c0cfb067f01a240cf82b12a89f07fe02be03e5d1f8cd51f2b6c32374167c07dc690986c341e0c9dbb5075014141e6cca071e3d0a5643ff15b1da4261b0d0783276ed41d40505079b212e01e3cca0744a701260167418e2131f07fe2b5607dcab6181808258c2d1d0ffc0ffe07ff825381e3c85050231076ed197c8cbf464f819440d12067403420343c0b5ad4ee454381800145c058e15dd05a444d7156e4ace8568d458f158950b5c04ba02f681005ad268d3e034f01af00d820997242d213810ac8089f211e210510d4006ba6f610a56435b01ae40dfc52fc428e9f268200a1895acee84ba02f69549c18de8df646fba1bf11bf48d3e035001a881a8c06b9036101a841af637b004cb9134820a41691a8d0566d16df0b3b2ac2a17baad9c29590ffc052902f755a18473a29590c4ad6550637a14a40bdc0b2e0bb7223e808a05593469f01ae41b2e06cd0375014f10a408c06025502e1d131e85462ffd08e7452b237d91bee86fc46fd237ed1a7c06a00351035180d4806b906cb81b341b5c06e2037501b081b4e0db60350835ec0d6436ec04cb958c1166e0b1f0487214a008a0053c42b321481155e0c068ead040142d231c2121ca098f5bd801325170c0414421511520270410050b488625431682c78ab6655ec2b0202dbd0c0255c945979583d1a7c069e035e01b04ab9e899704ab010510973134a08a40d4f035481ae41b5c06ea037f06828170e898f6ae884ca8200a239d0dcc8dce46e7a1ba51a7c06a0035101a901acc0dae037101b080d600d7a06a3816854a0a09971bf9a2cbc097237ed121d474342d221804ab928b2f056395769170c055a46d7236bd0db08d3e0350035181abc0dc606ffc53282291573d1a7c0d4f035c836b8131e84ca42ad212e40a8c10e611ce8a5646af01bd4121c8a3fa96118b002d0a1b891b8c8dc7469f01a800d4406f50355036bc1bfc06f90d05018854026263eab0455ac42f7156c1163c558a54e222ce82cd7531a0b48d46805b7a12a2a4bc29590b4887fe2ac295628a8d00b6f42dc012a0a92e8529059705db9092004502ac9a34f80d72098f4259012e02ffc8f36420a82818c1ec1ab40d6806c106fb11fd9125e92794308012e4236c29590c4a862d051f02c7aa5c4295909300b3a2d8508e7452b216910c4a85c402d7012e80bda54c62a939550818de8a3e058f155451a7c069e06af01b040dd81279048722238aad0098f4fa284d68200a29590ffc094e04a783c79082885050d87a211c113e054d065f213890ba08c9f029081498181e066a033a83cd912dcfd361acc06cd0368836b80dc406fe241332fd10b428c7b46afa2b18186e06a0037685d08473a29591bec8df746fd237ed1a7c06a006a301a901aae0d66035c81b340d840d7b03590263d6f60485a493c848d9129c0465059b824390a6444de14ac852905970307c90b48c8f46c3a351838142959168e862543ff0271c09c805300296014b814be0f064edda32f9197e8661464f819440ca80c9e06630199819f60cfe034481a400d30069d0332819d01a3c069c033e0ac48a89e07dc646e9530d0b8804ba02f6816b5179e54e92a770263d0d728d3e06fb0413d27f41ff8127e094e078f21801172429590c4887fe031c028f8163c062c6a6c234f80d7206fe04c7a31ed127e094e05fb08b9078f4239911ce8d5e036081bb090b492790593824390c84890f0607811f10ba08468024922a3c08a8ebfa14ac8498059d493b852b21895a942862d051f02c78a970849814e222ce82cd724ee0b48d4ab469f01b980dea0b6f42540180494080c7b430a837f9478618860b488d66036681b441b5c06fe063da180416deba96904d05a443ff03ffca8d00b6f42dc012a00bc8549742f7547c8200a239d14ac86254637a37d91bee8dfb469f01a800d4806b9035f01ab80d64098f42652e64053880857025c024398e10846d0597814a008a11d2e11cc8a56431221ff80c7c05290597018b12edc8490024c011f1117e058d048ba31d908800bff0c25228dc78f429590c4a86e646e72373d1a7c06a0035101ae40d9a06c206d3836d80d600d7a037e0dbb053880c6f4294817b8165c1236642e226d82b441001168e856a02a401541154cbafe02a2149d82d6c100114ac8b4743ff03ffc9b1250cb44bf813a4a6e4856902b7015b40fa007d107d303e9c0faa07d6038b038b80e740e7603ac01e881e8c07b403da83eb90f8c8f9e428682eeca820857c059f03e7d0a905419452f876ed197c8661464f8195294043ffca4261b0d077d276ed41d4050503cab281c3c4d4fa5a7e80a564312a17a8a7ee0c6f5e19a377d0de286f2469f01a881a8c0d5e037081be41b3e06e414e20311d786a8c77029402cd82d0437d91a7c0ddf0be10a56460f831191bde86f9469f01a881abc0d9e14e2014a5e1ac29590b48862569e92377d0de286f2469f01a881a8c0d5e0373037d80df20d9f14e202dbd188e8c464300831bd0c8829040a7953a729e794ee82f8429590c4a9f5829df8311d1bde86f9469f01a881abc0df606cf0a71018de9f4b429935a087ff830180f1285050d869f37852b216910c4a8b6f4cdf21b991b9c86a2069f01a800d600d9e06f781bd853880c465ad0232180a4c18560b488fff0272014b814be0efa69be234f80d7206be0366837bc188e8bf629c202dbd1b9e86a2035801bf0538805f0452b218951ffe0bd70637a28f80c04053c43c4a7d5d08c41b0f449f92bf852b212a00be0898f426f026dc134e8a6e520905a44312a1b981bec0b6f4254017c1771c0bd71da28c478473a3ffc9b1252a929b194d5d0874048502430381c1c5c8721039103938a57a1ca211ce8fff26c481164120e04840703039d90e88074503a514af474bc3ffc9b12534b299c21c480e6c0f3f03daa3dd80f7c0f87295e87c5852b216910c4acd8902da016c40c6207fa63aaa143417760ddf4378a34f80d4406f5037c920792df8311a11ce8a564312b3624a56ad2e3428701448144c0a27028a038781ccc0ea7079f03d3c1eae0f5f03d8018c00c6407b2428682eec6d4c07a1697c865dc3216d2fe4d19210050b488ddf437821bc51a7c06a0035101a780d8206da0373036bc1aec06f905b7a311d461005c104c7a132910ae0414441b02aed0b3805ec2e6707a442c152fa9bd8012c44c7d4bb43d341710a5ec37b30f4905a442f482f9924ec06f1435101be4188c8b9e22930b474f8c815a80a90264b4553217100b8a519528880ef6852b218959b1252c842fa0319c0e4a074807af01f080fda0fef07fda14341776199546f7a34f81abc29c403f2343590f9ac809027203eed0b05484ea58852c24395039fa55ac1c141c6f2ad69b1252bc43af01d880ed28bbb58d94d89295ba2eec204487f06a5d4ab54ccb4ae087ff81f400fa20fa603ea81f580e2c073a03ac01e881e8c07b439230400452b22d1d0ffc0fff26c4815f0a46207d003e883e981f4e07d503eb01c581c5c073a073b01d600f440f4603da01ed41f5c850d05dd86e691f3ed27342720297c1df49dbb6931032f90cc28f9e464f819500ad40548064f033ec19fc067c034702a9975fc055055890ef7c5d7c1714101e844a0ac10fff292583be9a4c40f9e42b506c3475e4a0ea028281e550f1284b804a71281d131e98d7372f055e0808829591ffe498942f60331917cc9276064f8377d0de28cbe069f01a8841d406bc036281b240dcc0d7603caa149a460c29591ffe521307cf326250bd80cc645f3249d8193e0ddf4378a1bc9197c0d3e03510351841d40d5e035e035d81b3e07954dcb81498097048da11ce862566c4947e10b0c058a058b02c5c18dc0e37038e839f80e80075e07a701ee41eec07e903f501fb81fbc07f045dd81f211f7ed208290783bfda42636060fb30b475325a9fc50b8b4442334eb5e5037821f650d40204846d7a96582720297c1dfe9dbb4cd3ad7940cc286f043eca19500d40056a02a4019f01b5e29650aa108e766c4947c5090a072103910393a257429590b48862566c4946cd0b6805b502f0817880c6c0720074381d141eac0f7b03f402d780b620c5e031881fe98eaad07c028682eec1bbe86f04378a1bc91f2c87e2469f01a800d440d4606af036980db406f506b381b481b5e0de706bb01be41b3e36ec2068a2cdc0aca0fb768daa1390903c878244f7920990c2a0a37060706218d86883aa40f4239d14ac862566c4945f10a1c0512028a038781ccc0734075383cf81e7e0f4f07ab83d7c0f60048203d921e850a1a0bbb1b5301e99a31807a44cbb8642d167507fe0b4899a746efa1bc11a7c06a00373035f86ba42dbe168e856a1325a6c3475e49f255075014140b8a0f2643c33444009700ef64cd3a2538b7dd3624a2e88459070301d100e940e9745ddb5d4820022399168ed156440701168116c08b7039501cd81d0c0e8f03a412b8d0e708e7a42b50152011bc8cbe4330a327c0ca806850344819f015ecbafe0553217182d6c100111cc8b47687b144e9080c0877043d01c140e240e3f039201c948ee48714438ca15a80a901910432e232ed4b5a8c9f0653033f819ee056042e28aa6a6c494428a24a07c403d883f7c0f8a0ffb07fd01da48ebc8b4766c481f398900856a0f8c87ab40ba227f10c5f8aa7852b216910c4a850d05dd94359855685f802fc83d780f8407ed03e6a1f910c4286f9435101bc417cc85e510ed2100175ee056a1024215207558ef72168e862443ff1362416ae062a062b01d880f7c0fef02d3016a098840fb643e521f850ad41f1902a40c0c8553429590b48cd890272143aca1bc876203df03fbc0ff2d0e30f030a5642d2336240e0a071203928393d0e12cc42028682eec334ebd7878414d89286db43583b4d3624a1ac07c507fd932fe240429590b488625428682eec6ba885f802fc83c1d0c429a85334f0fff26dc142a1138c04e5052f81cb00eea0eef03bb03b9c0e5a077803b821d341c1e0ede03b681c200edc076c02b7120350af80772662103b7d8556877142e8902810ad405480330a638c553429590b48862547ff941d1177c05e105e3018d40c6c0720039103a1c0e8a0f5607bd81fe01f4e877642b7141f90af80f9643f1228383b76aee2228b032f90cc28fb743cd2327c0ca805260344819b4139c48605be8a377d09652046915c50791f6f0a56453b0467d4e243e590ad41ead0f5707c943f14100514ac8fff28272209c0e0a0e0e03950395c1d4c0ea703aa81d610ebc0762076703b3c0e9a856e0507141586b3285d107573416875fa1d6a0b040a5666c48273a3e7429590af80eae475bb15045dc4075a44e7452a8473a29590b48862547ff936249ffc85f402fc017e40bf40c67031a01c941c9c074803a503d780f840fef03eb23fed0ef0856e0507140390af807cd43f2314585dc41dbb43ce23eed197c8661450b0327c0ca80c9e0344819b4139c05ec029307ab86fa284c24259024fc3d6e09fb43c821b250d948d96469f01a800d440d8f06af8361813ce92794a1f0a5643e6b401d0a7229c44311266386af429599ffec809031121430142c07905dac079c9d7e8fbb87ff93fc00fa20fa603ea81c581c5c073a073b01e881e8c07b403da87c8c3b8536240adc4ee227f3211641c0e0e66039b039f89b183a5a9b124fde453d038981cdc0f3e03dc936303e2429599fa40775077783b9c0e5a0e0f076f01db40e10076c04e7480da6c493f140f6207f0072781ca01d2e07b22082828380f9cc8601d7e87dea7dd83d9c0e2807ca03d081f200e72359a4e30a1c55a9753ee40b053ed208740e06070f01c481c6f36329f5c850e070f8399c0f3c0f4e9b194fa8439081d101eae07be03f4cd8c82002100511cc88e747ff93bf09f10881f0208812140e4c0a0e27cb01c613e321ead02b50e5ee787429590abc4efd4e30a1b991b9e8d3e035101b880df84f40453b114a917ad14c69e38cf8343a483d7c1f0d3cf2080288e7452b218959e9a85120513014500e680f3f050713d44139c05ec05f32377d0de08d3e035001a780d820d7e08a4a138509640448044f81051082a4f621be8a130135551f1a080088e6466b219b10cda8c9f065301950193c0cc6065d81984101e84564239211c5119c7d9e38c286e6469f0377e430429599e5a4efd4e30a1b991b9e8d3e035101b881bbe06fc27a0229d8e15c1895168c85a2458f119e852b304146a5c1c611a5e229d814ce05380cfd268fd901206a20371234f81bed1ff208028a5642d2218950a80054102a1039bc8f64c850053b0a7118f0606b248cfa1a9017ad1d129e304f0347c30c1a07b74100111cc8fff07af81e9151ce0a0e0f8c87ab40ad41b0d0f570b49d08e48aa74653010600cb40cbb022c21220443d38b89dfa85d10e30ad4b98f6e1cf29c46295a11ce85a44312a1628162e071d07bb023fc95c086e246e321b911a7c06a006a301b980d540daf037907184334e1c744229015690ab88546111f08e7452b218959b12057c2762a1628162c0b170637038dc0e3a0e7e03a003d380f720f7603f481fb80fe08ee743e423efd5dc407d944e70d85d176e41f038c30400447333ac9101c0459022d0381c1ccc0736074303a3c0e58cae3439c239e9141c056a02a4099a823942d1d0c48cea745ab831581c7e072103a203d5c0f7c47d40eeb04014473a29599d2a881f0208810e8090a0e1f071301c980e108715438d2bb880e3089ce02f6452a852b339ed14f4071203cf03cfc1f0c0ede47b3a3dbd141c2ee20edda3db9197c8661464f81950209206890336827386fa284b2095d22cde104c29599cda072d070781db40edc076c03b9331081dbe877142b507c950ba3388e080288e7452b336249c96845c045d0241c1c0c0e67073701d241d2e8a0e039ca39ed8a2c1dbb4398a32f90cc28a16064f819500d12066d04e7014986fa2b5d442590718513f4cae21b9d04006708138e5080c0e1e0392064418ee4865c465da1c510e328c9f0653015a80a900689067ba488a71b029590f43388e14acce3342874e23852b338c11e7d388e9c424e2c47dd22839d7ec28389c4a9eae4344a7ab4193e1e3b1f5f0a56671102739a5e51edc3d24295998848f5f05070dee5197c8661464f819500d12066d04e7017b03d5c04c145f3212c9bdb4239d0c4acd8902e8937d5144c0a27070f03cf81ebe048203d9271850c40061c050701e850f4c8dce628b01a801e4c86ae0365027ed09fc897a08d94c4226f5264418ee48cbb438a21c65194c056a02a4033dc5535379c14ac89ce9b97040045a3a29ec0a7c0f3b020202d3c0f6c8f664507015490cf48cf6467ba19f119f48c9f0328832980ca806560663019a419760661033706abc361e78ea9b124dc603d881f398f6a1f7a0c4a9c6145db81b991b9ec545069f01a880da20dae03710377c0d6006d598410fff26c4816181c6c071c039f039fc1d760f4f03dc01ee81f9e07e803f601fb40fa08fdf4773215b809ca4d8c42be131081f1e8fbe43ec228380ad405480d590d7510ba20aa6433d219f119f48c9f032a01958193c06890330819b880c8df466a5c41050e309ab1852b218910ffc0ffe07ff818589ac48586062b838d80e38073e073f81d701d760f4f03dc01ee80fcc8fcf03f403f590fda07d063d2019380adc4d6944e3013a41dcc8b068b9935d466b2a1394997e3b9a1f1eccbf23db0ee6820022959168e87fe07ff03ffc99f0849a049b024dc0e0807060394839580ea2075203aa03abd1d740ebe43b001d841d8e876503b3019380adc4d311a97104149a78cd4015842408a69f4295909d2074c421c07568d58a40880e98875642728283c356405810e1581d650ad534160af84c4203acb34818de80a5643ab215a89a4e89c69a1905082691a1394997e1d320c4acd052616874c83ab221bc0c4acd0e44e3013900e9c9ab146efa1bc11a7c06a0036a037d80da40daf06ff02aba663c29593bfa84e9027401d31141e99620b488b1e12e3ccc1826022eb819ac866c4336a327c194c0654034c034b8326e061a42fe1e35852b22d1d0c4887fe07ff03ffc995e8b5605ab82ef818ac0e3f039083a180e88076207ab81ef80fd207f647f7816980fe28fa663d2019380adc0508265f2271809c804e503c0a1dd5997e1ab146efa1bc1820a8d3e0350131080da80df60369036bc1bfc0aae0312b3314631c31be14ac85a4458f028f897e8c34e8f074c2d0c4b4cb31a9710414356285d1081101dd50f949ab20e1591fcc7db5310899603eda0ba22a9a75fa1f2a14ac8b47431221ff81ffc0fff2632216b00be805f502fb02fbc0c520724039303a3c0e920ece07af83e180fdc07f807fb23f9d0faac7a40327015b898d20508052b22738990a857c07e3a76ed0cc486560697830bd0a5a0a5e98e304005a970b67195f207cc42e883bbd160e0618434a234b91a5e8c9f032a01958193c066d03310621d9066130a14ac857c1a1d317594c1605d1078fa1425b7241895138c04e50777b30b5aea4239914ac862443ff03ff81ffe4b7f428702878143e0510028881c381c3e0732073383a981e76079e03d123d380f508f5603d623d78189c064e02b712e0098704c410d590b6710af930f20af9203a14ac850005078dba109d21db214ac9ab21b7432e183d2c1744970407a0452b218959768c80e07a3a15a8983884e90811217700dcc8dcf469f01a880da20dae03710377c0d6006d5037e0a7108ed80c6f45ebc89082d221db109ca0a0f0f1ca329819760cdf068f86ac897e68ddf4378234f80d4006d40373036bc155c4c0745bfbcec82d222dbd0b8807a542a402a990cf48cfa464f81958193c066a0344819b8098484c15aa387934319c25be163d034697c686e646e7a34f80d440dae037701b540df80aae02f9216910c4a85c902ef22dfe06c416910ffc0fff02f92172416de85b805bf82f5c178e4bca03bd32f509778844008b10a564312a36b90db08d3e06a3037d81bfe0c6f451f47d18312a267909a084a0022001e1597788dae436c234f81a8c0df606ff8d674637c189515768ab7458f02ab918de86d646a30dfa852b2d4b8820a4af903b621394141e09ce052b21895973e8a6e14e2235790d648d3e035201bf81bf64b890e160c6f8e1583d1d0ad41e394653019f80d002b1202f9216910bca05c905b7a2dfc8ffe8df6469f01b880b448b2703d2a152055f416918fa248510be5260b1a3601e150a121e4a0b021e828f2aa81610de1e8208008a5645a3a1ff81ffc0fff257b229e814f6053e0388838980e6a0e6e03aa83cf80f6887b907bba3dec1efe87c2020201014169e05aa0327015b89660857c158b03d9914ac850825aa8d2f1138c04e9027401db91dee8bae965505d102a9219e919ec867c467d2327c0ca20654032b01a600cd206610697019b8326e0472430d32cf80edc84e5026132caa57d440890bb806e646e7a34f80d4406d106d701b880dfc06b0036a81bf053891d9e6a5c2b16257c81db909ca0a0f96330552433d233dd19f4c70a464f832980cac0cc60335019c00d300cbb033c019b8326e45ed310f0f66458382eb80aa4867a467b233dd0cf88cfa63852327c0ca20ca6032a01958198c066a033801a600cd20cbb033c019841a5c066e0c9b811c9310e84c2430d317b409da129a14ac84e908112c6c82002239995c2845a045b12bbd10de1ce20a10046e465f21989193e0656034481a601a5e1937039c26516407d1d3073bc1a803654142256e4239d0c4a858a058b0b3f85830100111cc8a5643ff03ff81ffe4aa4421d021d810ee0e060382838780e240716471b81c790e400e46439291e900c9c056e038a32acc1c1e84e9255ab1dc90ad408ae432e232ed193e0ca6034481a600d2cfe866a5c102256110b47427282eb83220865c465db0d2d193e0ca6034481a600cd806960c9b92138260c1ff81ffc0fff242f1271494f607f207f321fd01c7c0742075f81ea40f780fce03e921f6908028ffe03e4b2969138c04e40272814c00f00877460168fec07fd8489146fb21bf17f500d3e0351010510d720dcf04a7840882654295994ee864e03ff494083ff128381fee0e47074701d900f5a07c007eb83fb80fb8ca5e07772139468f004714239303e932bc8d16468ba32980cac0cc7032ac87883ff03e5d94b489c694b31f9a83990a5643ff015a87c5284e40783329450a1528f211cc87fe251890734839899454344a345994320c9f065303cd9197c0cc70238a11c9940e0f1e5d1d822f8947611f294363cda08008fff044b82338101e8c9e464f819600cb80887115d0a5643ff014d053888d5e46afa1ac10d628d3e035001a881a8c06b9036101b280d4206c606e7835ec94360f3660e6c8c1a50c865160e641a251a2c8d17464f832980cac0cbe06638195408e2ca0b08e549fe0f11b2210dcd4100111cc88cf0234c71d852b22538146e0a56425c01498131e853c63c68d76852b215b893c449ee4274923b49210496724fa307303e4507300e2a07a1075703d9c83610aae839849e324769259c92cc0ede038401d340eda0ee720d9c1a6a4b3077882e89241c14acc9cc44bf813a493b0872203a292401b724295993a441a9438801cd0924adede11ce862542c502c580e3a074083d948eb24e4b2718773d271d938c1db6834cc88332bd04014473a29590ffc0ffe07ff8157893488410020881214090c0e2e471f21c881c8e8e4e0240923740c9c49ac03842139481f48bae924d0a5642748af54934c85da02f642888312ab5355ebc29590ffc0ffe07ff925ec0fa207d247d381f510fac0e7603ac03d180f6a056d0327072451f3e9dbb5a3c8788d197c877042e88327c09d20cc60473217b02632122105f3211f11bbe890f069f035780da8105942ab02cbcbd1c239d14ac87fe07ff1237492ca8907024201d090e8a0e8e43a5019380e72c1cc452b21744175c34bc4274872d8f108e7b8272c0fa852b21ff81ffc4951479f83dd80f788f7e03e023e1c0c9c0a5647b3b254909d2427123e22a7112092467e32cb073214ac87fe07ff125091d4e075e075fa3b180ec88ecf032703add9286c2821d5d34790e9b48e9649a493787e3278858e6807fe0ca28f9782d2259442d8485ed16df07fe910d0400645d08e6852b2193892508fde03e43073114ac85d10cb3a13a46f6285394f4b490a43d8491fa439195e850b814280f0c8f2643d32b16d07542959168e87a64eddad1e4197c86625fdba1db5193e065602e8813a40ce4067506978dedd142e050a1a34b23bc79352419920e41cc0f9b48840f9b48d963a626ac891d836e86476a2959168e87e25a3c876ed0eec8cbe43312285c0a140c9f032b0d1a50f348672033a834bc182c0b8e8eaf1e210fc505d1911307e25a3c877683ff03ff80fe40fe643fa01ea41f9c48df42e883ffa42fcfc980bd922560ffc0ffe056b815b07f3429590ffc48b424663234d0c9d230a0ffc0ffe07f321f81919085d1242587c983ff03ff8918a48551fcd3f9f5f930139644dc1ff8915a4860245e8fc6825c120bd7e28bc6313af07fe07cbb1cd645b41108110c080f4224847c83ff1212c7cbc29590ffc0ffe07f721fc90c9c48604473a377d0de4c8a2469f03518165e0d5e037202439538865ca1bbe86f2469f035181abc06e414e205a287ff122200ee885ec2448040880be28ddf469f037d8743d017e0dcc8dcf469f01a881bbe06fc1d0f05f2a0e60f96852b2193a0cfc3e5d90e899454344a34591a2e8c9f065301958197c0cc7032a811c908e284004473222fc08c2d85a0ffc41cc1f2f08e643ff03ff81ffe0689468b2327c194c065c065f01a04198e0ad60457a116108e4847142443a4b9e5e8a56a0e607c9843311e89073c5db908a01386097405ed093c976e842b820d821cc2959139c405f4efe0df682e48b6f86d7264d608141869171e34950b5b483d1e94810018e22471c2415211c508e48c9f0234011a80cf406942396080f864f219490caa8c9f0653019580d28069a068b864de3aec11c508e4884e0417880f825c026390992894e22e541038238a11c908d0046a8e4308e7452b214f10a50090e458f822385bc4553e14ac879a42934819822c2f2f0457c16910c4a85e105e311d550f348ddf425c034f80d8226fe0b02ccde0abd1d328f7a2d9c5a97071843bcc239d1bde86f9469f01a881abc0dc702d122d19165e661a0c4a8bd7086347cd82d22311d33ce28540d12a93f8d384189518de8b2e310b056a0f8c81604154e8aa642a401528080088e647ff81510101e8c9e4653a327c0ca80658032e019a019ac0d0706830130915bc04585d7b8221d094c88c6024502ff82ba51e9c3e5419b1194c7c2a163c54de096a16b615f4bb8a0bd91462168c86e246e3234f80d4006d406d7b59e877b224fc4d3c10050b48854002a0815081c4e47b21edd072d03bc03b780eda07080773419f93f8a64982c0c5cc82b507c643d5ac67e0c4a9a3f4371237191a7c06a0036d037d81b5e4783142a11a082be093e88e983eda10cc46f3052b28a948f22134823c90853035c2aa0663cb219388f0037b28f2b07fe2a1b0a564274815b958ac21bc38a41744540c87fe23c6150d83510d9e852b23ffc0c9c05da02ee02eec8f08856e35c129038f050b1e0ab5478010a6477f84378f96a3bea21bc38ac3ffc35c0a9ee02d222dbd269037b21a97215f010de07148ee3474c1c5f0400443781f301f1e475c0f9d0b1e2068a17c90b428ac7155d06244312a2fd80bf829e8458f1034518f6a505155d474c0fbd474e0c33043504338142081ec203e09cc295a11ac635609542e1e0b48862542f085f2852b21ff80c9a064e0ff90b4761bb90238d5947018473a1895163c0b1f0637a2439318637de1bf631be0b48862545b7a1b991b9e8d3e035101b441b5c06e2037e031bd163c454781a319454344a3459193e0ca6065f0331c08e2bfca08e5040044732106008bc0552423e22bbc0cc88619432b034d8c9bc100111cc8c9e06630e9a0407c2d1d197c86624f0ca327c0cac064a034481a601a5e43770b5b0c160edda19893c3286560325034bc30cc19e96e0619f211ce8df646fda34f80d4806e20359250082f611bc98dec37c11be00a8148dee46b022a483b9a313421b83a651bcc8d68886f0ead086f0f95040045a3b1af1126c0937038201ca40ea2075c040391afd262e131908d082f9953ea192008088377d0de086f14379234f80d4006a206a3035780dcc06ec06fb01aa81ace0daf06ff036f81b3e05854200a29590a1a4655214004e516e6c37bf4248010510a2a37b055012261cc41423990e9884e54bdb468e4272013948d6e45c10ed51317098c849da3574100111ccc6b02316461f8200318c4473417c920220ddf437821bc50de48d3e035001a881a8c0d5e06d301b980dd80df6038001aa81ace0daf06eb037f81aec0dbe06cf8a7102044174e452b214348caa43c961403330852b22d1d0b4886244312b18788c6a8b5705df817800c540c56071f83a180eea9317098c849d823420be654fa8648020220ddf437821bc91a7c06a006a3035781b4c06e60376037d80e0006aa06b3836bc1bac0dfe06cf85d390a1a07e16325076ed8caa428009ca2defd18de8490028a814c84f36458f17e48b6f8473a29590b488625459782cb8121c8c6f451f8dce86fba2dbe11ce8a564312a1414140c078e43ccb18f1165e0b2e059b8243918de8a3f3e4d0a564312b0a0027288c6f45270184191ac100111ccc62e2314a203808f004798bb5040044732101808f408f68bc1461f077301db08c4042ab630f911551dde43861dbf076e48d0c2ab820022d1d12fe45e6453d814f80e220735079d81ee01ef407c1020201014169e05aa22e701f11141e42ab47b3217440aa4867a467b233dd0cf88cfa464f81944194c0654032b033180cd40670034c019a4197606780697019b8326e18874261218650c34c5ed05ff04a6a2f4025bd32848a47026c17f58305013e2176423998bbc45d8423d023d81c7e0724229507148473211e008f20e860747914a839c517248b9c73a6168e862442fa817d80c520ffa47e3b173430c4e532155c4c30eddc189118af152e27e61692168e862445df817800c540c5605071167d0be48ddf4378234f80d400d5e06fb0359c1adc0d7e06ff0a7108b4a08e7452b216910c4ac235459782cb8121c8c6f5cc821478111c0c7b42e104eb5ba342959163c0b372117a11400a51167a8b241e06080285a4435a01ae00d8206da0c42a24bd24f28568421802e79d0fd16248b1e1dbb0fc308e6465f21981193e0ca60663454f8248108bc0b48c56642d7109fd165c0b3a22bf235791a7d08ea11ce890e4200a18950be4c23a437821bc91a7c06a006a301a780d7806c106fb0359c1b5e06e404cb831bd4a0a37f356f1012f820a509fd165c0b3a02d2218950be48ddf437821bc50de48d3e035001a881a8c0d5e0373037d81bfc0dbe037202dbd18dec5465b771f0b04732331c19be68c61fbe8a0f6ad104385359055a456385a192829537837e2af590d440dcf38c32eef1d6f062543732373d6a5c8d3e0351018780dc406fe035801bf053880c6f458f0941463dc10050c4a8410021d0381c8556c21038c304014473b0e18881244b04272810e08a308410021d010f810fe0e07039430aad38c28dce435042b5a27eb1456148ced5d075c10050b48919d0e30a1274093c093e038281ca80be4c105452b218700c400eb74507076ed76ae07504293026fd13f68d8643510d96820022d1d17cc8ddf469f01af00d8206e6037611201141c44ca2155a1c14100c07194c882197119748cbb464f81944194c06890334819800cd80cf71be8a6c3c41d404c24259038590e18893f2268816b5094c85c402660e52d132e089f09c105a442dc02a1c16de8552430882a3c2e84100111cc8b47422d022d8116e0e7a61da232f9197e8661464f819440ca80685034481a100cda37d16259816b5692a0a870aeb0b47454b02e3c57b512b810df12a608740e07039421c2117770aae88aa0be6614aa377d0de086f14379304151a7c06a00351035180d3c0d5e035e01b041b4c06d4036d01b980dd80df6038001aa81ace0d6e06bf01b300da40daf06eb037f80d500d7606df01be41b3e06e414e2063a088fc0e4f074b42ab82002239914ac8ffe0286911a8889ac2ab452f81168116c08b7023b039e911bc8cbe464f81a140d100689882b0719620510ea80b489910432e232ed193e0ca603448198019ee44104d8781710152c0e1645b7a1549180c04aa6323445203bca1d35ca641691177605da02ee01da6141c100111cc8a5647ff02f99852ac2ab46efa1bc10de286f261da30415116c08b70395011d81d2c8d3e035001a881a8c0cbe4c900a7d4262e1319093b040440a1a0d5e06d301b500dcc06ec06fb01c000d540d6706b7035f80d9806d206d7837581bfc06a806df01be41b3e0c9f073d21a140d100689220511041152c0af642bca18342cb42d1d0b4885ad42dc02dbd8796ccfa87a0169214ac85d105f32377d0de086f14379234f80d4006a206a301a781abc06bc0360836980da806da037301bb01bec070003550359c1adc0d7e036601b481b5e0dd606ff01aa01aec0dbe037c8367c0dc843b221de863a087b642ab439623a590a1a086f874d0a5642d2210e81c1e8e4f6082aa7100a1a0719443790f0d09c843c942e2016b866608b1e1707c28082d22189516deafc90637a2c796dd4644119768ca6033006c3c41d50ea209ca1eae421c01a25193e065c065f10ed032210aae0800c29711cd050004378283831d0429561d310aad08740a06028281c3178c8385a080088e645a3a1ff808b408b6045b83a591cf488de465f232fd0cc28c9f0328819500d0a0684034710e31181e05c60310a2ebd17ec0b760aeb0b4743ff02bd931f28a9602dd0baf830b10a85164e0b2f059710ac08582428b21bc21744175c429543960383cc9a421be1b9c18910c32861a4304c1b48473a29590b488625618d90d151c1e871942728283c869a43430384b0cc40be4a9f512392377d0de08b37069f01a801abc0df606b3835f80da40daf06ff0243918deb990444701478275a154f455da170463dc30583220865c465da327c194c0698034b1d23a155b0a3a17c4100111cc862461722695185c486090653073f019be069a0261218b1718c8519031c821d80878134211ce8a5642d2217c91bbe86f06082a34f80d400b3a059b835781ace0d7e0369036bc121cb9904447014780b8013ad2a9f040044732239d116c08b70396239e909ca0a0f2180a30580c121cfc0261224fc8604072e42f92377d0de08d3e0350035781afc3990121d42fa85c5057a4342a1a19193e0651034a01a64e91d0b910c130ba60c4ac2e00637a37d91bf68d3e0352036ec0dc406b214e201614d1fc18910cf0069a31b50b474312217f017f619470c591d2113fc9a548e90873bcd2a4239d0b488b1e02f92377d0de086f26082a34f80d400d46059d01a781abc06bc036081b981ace06d206d7837f80dc8090e52828dcec2a6e0b6f4aa7a2e5c111c09976fe704014473a18950874043e043f8381c8556c2b54350036bc1bef082a0b488da706db0bcf5172c2b3a8554843a070390aad0bb50a225630d2f210de42822151240890dccb52e469f036b88d6d0a405f350a4c17cc8ddf4378a34f80d4406da06df041800b0b041608b408b608e1072c0707b5d4a143215540be486f14ba6410582d2216c016ce177a1bbc86a2037885f28200a10408cc509f120c0919c0db5119d16df07050395427e858f108d42f9425fc84e3067e0be48ddf611aa34f8163e08e746af036980db4090e4e14b6c5852b213a483fc855e213523cfc1eed073a11ce8a564312b09650b140b16058b81c740e80075e212d214e44f4a85a1481126e6c371507c9b744100514ac85a4610c908ad0938049d049f0395c1d4e0816020702d9c84068b2f059703add0a10367d03a82142884808d3e0356811b211fc114a0b041b240dea0c2613fd06d206d7c0d18368836b81bbe40d1456385f286efa1bc91a7c0d4606af01b921164239d163e119f121d29c40b4308e7610e21cd0090441ff459d01e99843e36e84c85a408937361b3614ac85000285367e9a18a40893bf81b9a080288e74312a1040090a04811a18aaf54204486e646e7a34f80d440dae037e0431a0dcc10050b48854002a104124323817ca080285a4424e8412895dc17b0bb74239d0c4ac1e820e721628162c0b17038e81d000ebc0f7620f621770204486e6469f01b441b5d034614acb6e045f3a14e4913c239d0c4a85120513814500e200734075383cfc0f488a5650a8a139014be36a6477b217442044bfb7037326c3c08e48d3e03c3222ec1b1f06ea686285d10200223990a1040f61fdb811c508e48461045f8203d109e08ce023e2331964b48c9f02b9019e82a94285d6f94100511ce887b043f855c851f0c7b85fb862ca0d801dc90a10788614ac84e908112373d0d4406fc028440fb852b3069909d2d2f20ee28edf42b50d751138c1f190f56b1958473ad4b8820a417046fb237dd1bf68d3e035001a900dc406c203590a710331a9a3f02d121240125c04960200a29590b48c183424e812780e9a84e9137d417b05efa17c90ba2416b48110271882d83b7e14ac85ea04e702f9d207c05d10823a1dc9160e05081fdb97e6852b30408828441696b33058182b3077143ad1022852b2169182ba8b6703a6a411d09d205f258dec15e86a781ae48f94f8a43ad4295920440edf44e7415893f8a2f082d2218950be485c905b7a2dfc82948bd60637a2c780ab48ac70b3d8a7120a4cf8a43b8c2d190ab486e2469f01b50155c855e209105a444e3013900a600a5f16ce217440be4c13802e49047852b216910c4a85f242e49047c82548e9e45eb831bd163c0a3e05a326e9a085429590b488625481102dbd0ed48b7e05eb831bd163c0a3e374b0a564312a29b853888d5e4358a34f81a8c06be037f01b58821410220824217b017ae056a058382ab818de8b1e8067040142d221270093c09a71d3d0ddf5502102084eb89fb86d7236bd1a7c06a006af03718538840661ecf03b67f6e3ff30260b0191193c8652432aa327c194c0656034a01a681a2efe8281b484e50312ad7511dbe902242ee01b991b9e8d3e035101b441b5c0ddf036a817c9155c0bd7086340d1a050a2c1a06b41569163c69020b48b5d442e48fedc7fe7034280f8100614ac86254239211880f10c0c10823a373d0d4406b014e202f5c18de8b1e028ec0bb85a3a25fc09829b9f6032216e20534239d14ac8edf4823a1770142e06e646e7a34f80d440d66036681b441b5c06e2035801b540a7885a14557024b9b60c1955317a865605c78345c2d6c2c1a04fc76ec3b9410050b48862542f92377d0de086f2469f01a801a8c0d5606af01af00d8206d4037301c000da40daf03720a710155c10195aea240887f6e3ff3076fa130580e61b9f42e5101e418de8b1e02ad21571107e2a3a11ce8a564312a18b4636c130a61b508e7452b216910c4a8b7f02ad22c78163e0b370637a24390a540c8f4607862f4080084724238a1184109c203e1ffc07f107f381c780e820ebe03d403ddc0f7807e61e9681fd541ce05080583101347f3e85d17f730ffe0272013940a60078043ba21f25805a3f0b42e8840890dcc8d3e06ef900e10ad807da47ff100797f6e094e6e09062542f922f5c18de86387063055a463da2a1817ec0aa74c72061a852b23ff80a140a1703cc21e356f9e8cbe43312327c0cac0689034c034bc328afc421ffc3e2a47ff013940a60077447ff100187e16bfb01ff6017442044bfb70373211c908e28d3e045f811840d7237cb04c7212e03cc42959168e8ffe050b814280f1a879845ff0df3d197c86625fdba327c0cac06820344834bc185ebf4c2dd90cd64336a327c0ca80689034c034b9fd043ff80f928b071fdca100108028ffe02e8865157f3ebf0b4344a345d09c83a1e464f819580f008df6465f019541a7c06b91fe721070129c041443c6a211c7476203e0802bfc744c7a1118bebc23994db0846874d10a5647ff029bc743c8df6437e234f80d4406be06e7840887f3e84e4026b078087ff0e125197c8662464f819580d1206980697bfa08350a351d0d4406a4037e01ba420443a1e7e170df6437e234f80d4406b906e784089101c6514326eccde7e4c20e7052b23ff87e8e853a05330fc201ffc3f5b03e4a16041ffc3f6d03ba2e3f87438a7f103ed22f9d1bbe86f05f75a34f80d40069e06af01af00d820d7e1fbe8621d096405ec7d4d0a5647ff033590cda8c9f032a01a240d300d2e0c9b818690c328c17157b01e610a121e3614ac862447ff0285c0a14078d43cc2fc8d6f9e852d0523032f90cc48c9f032b01a601a5e1ea10c590a5647ff08f5d175c194543ba21a25142e050a064f81e350f308cbe0583b7cf846b09f785a3ad0f516ec060c056f25f39f85a1920743c8df6469f0377c7e74bf3b11eba3ff8328a9ead7e550ffe7e1d0b4747ff02c187e56856902b601f250fb49ead0f8c878984fe20aa7430d22de82d6cfca51ebcfc9c3ed43ff87c6c85ec0be30a56453b814e1f85c18916f9e8cbe433021989193e0ca6032b01a600cf00d2f0c9b8df840a628a2f0c5904014264adec06e6827ea0c34aaf60c33056c03e4a7e683ed42959139c3e287e0f056c7c5705a447ff026b87d34077445078fbc50d3c8d47469f01a901bbe06e91f20a3ff80b700be742b601f250fb4843805d73e9c87ff01f2508700bae1f6f0f8e50b488ffe06efa1bc11a7c06a00373035f816de85c41c2a215b079ba1f6a080288e745a3a16911ffc05ae02dc0fa700fb4856c02f6064807ce60be746efa1bc11a7c06a006af01ae00d7806c106bf036bc1bac3ea642590621d19ac866c464f83298196c0689065d816b57d5409970270a112008a0089f022b224390828897e422001518157685910246024794f54169173628b860583ba348200a239d24f209bf427122439132e889f1cc8212b420a42d1d3d5af94e11ce8a5642d223ff87ca488661f3201f250a103e2903ed215b00bd81920093b02f991bbe86f04379234f80d400d4606af01af00dcc0daf06cf8f9c50b5c3d5204cb8f9cc09c289bf42280243921ca848c048f053c852b214c9d104100514ac85a445b7a17106faa04ba1bd80f5486fbe841444cb814d10fa416911ffc069e46a3a40451a7c06a402b60377c0dd207c943ed27ab4328a3e4145a3a16e06e6616b61ffc3e4c434f234f81bbe3e390f9305a447ff0f8d40f92be40435ca35d91a7c06a2037301bc478662dbe0b4884c9425d02dbd0dcc8d3e06ef83ff817ce856c1f1487da8200af8b40be086f14351035d80992bd2a09950ffe02f601f690f92886f42a304014473a29590b48862547ff0139009ca0a5f03c021dd10f92bd5242b60f5e07bde3df605b7a12a0099486b9435d235d91a7c06a0035101a781a9c0d5e06d3037d81afc0d9e03788e6400be0890e45eb814a018de8a3e04d3a13590a7889b704dd01118124c041442a704328200a1b990dd28d3e035201ae41a8ef05e08028a5642d2218951ffc08661ec2817c117ae3dbc05b7a1b991b9c8dcf437421ba51a7c06a00351035180d4806be06f301bf83f4486ca035801bf01b1c0d47058382538129e09870637a1e3513ae0414451f021587b8209fa03cc2d9f40c0c31bf18f708e7452b214a009b81a29121d04a81edc21a791a7c7e8a11ce8a564312a3ff83f448b07069f035780d8a06c9036a037d8155c0c6f451f0dcbc7b2a098f435d235d90d4006a206bf037581b3c3990026b214f1121c8559049302e1d180e09d704fd3d2f8200a189510ae09b7020a2269d0a8c044606bfa1b010d4406a406eb81b64170e8c77157505a447ff0377d0de28d3e035101b981aec0b6f425402c1c131e84b87a5f04014473a29590b48862542d7017a809743c3346efa1bc10de28d3e035001a880d3c0d5e036081b501bec06d206d7835d8155c04c944c7adec00828842a027021389134c05290294031bd121c859105470aba8200a29590b4890110c9002f9d1bbe86f2469f035180d8206e606cf8f4e10b8805ae1bea817a8097404c95bd8021980828b7df4215014d0271416911ffc0b6f425401329131e8866025c02c1c0f30b67d0fc10a5643260839de9342559e0ac1001086c0434101f0ffe1e5ba17440bb21c6145dd81f250dcc8dce46e7a1dd11a7c06a00351013940d7c0dae06ef81b080daa3ce54d59029591ffc3ceb5e7da15a40ad80bde03ed27ab40a4c0a0e1693a329819761f0a4457a327908900c9f027123359bf143ff8141c3cf70e1587da82af015a83d5a1f1902a487b21155c0551465302a181976384b08b10a0e07ff0f3740fb4856c02c13a1c87ff01e610a043cc90d590f3740fb4856c38570b4747ff015a83d5a1ec842d6a329819760cc70f8521161355e0c9e422001e01193e0cd60261224fc47ba135a14ac8ffe025a8130519ac866c464f83298193c1f0a03ed215b0139c70ae08008aa64553a1098105c203e14ac8ffe1e182140014be3c37427481f257886856902b601f69361a1ead0f8c8f168787084014473a2959168e85a44312a3ff80a0a078d5e3802dbd0b8806111bea825dc0b5abc800f9127c2078f28def437c2dec0416405e8069f01a8018de869e06af01b241bfc0602063da16440828890e4527361482be0ebf9151e05ea1e19a174170b0377e08029f224f84037bd6f600d3e034f01bb06ecc10520dcc8dce46e7a1ba51a7c06a0035101a900d7206c206bd0351c32248401452b214980970098f5bd8025380828899743e90b4747ff016e00b5a85490503014140f30878d425c012a8180c098f435d235dd0d400d4606eb01be8170e9f224543015f02a843ff863580be74378a1a880df20a0603cc214140f1a85843e450a060f310ffe05070774852b2df5429e42959139c05ea0be10ffe03e4a29591ffc3b6644e30271c09c804e50296014b80f00877442868f064783aeb921bbea083469f3aad87ff015a40ad83c140fb50ffe02293c1182652a7d8264c12e420a43ff808a43bf642e2017a8097405f046efa1bc51a7c06a2037601aa01aec04c95bd8010e5108e3766460788d350c220cbe43f021e61193e08d60335019d412dc27de08008b4742d22eed90af83bdb05b7a16e070948cbe4330a327c0ca80c9e067d833f80d12067c1589016b50a9205504553217140ac0844a02a2080f8200a3ff80dcc8dce4374a34f80d4006a406ef837bc0dec0d4702f822f5c3f44893f04a7825380828878d442386c3d08008cbe465fa327c0ca20c9e0339019d0101e84600278213b917ec09d64b7e062182d223ff876f48cbe465fa1985193e0651032a01a240cd20674033e0ee7016de86e6469f0377c1bde05f04623a7e8917ec093f04a708b903c6c2d1d1ffc05b80254016b50a923b8e0623a2fd8180c078d42c1011885fa6154214ac862546f7a1be10df286fa469f01a800d440d4606fb035f80de20d7702f82263d17ae09b70637a28f84d3c29590b4886255d7882dbd09503b4f02f8282c817ae0c6f4300828f8188e86f84350035f81bac04d642ac8b8787ff0eca00ee8bb440d590ebec14ac8ffe18d60ed49142c050c03cc21e35361e86615be4a1950174e04b53b6b05841d4aa2e9dd52c18951bbe86f1469f01a881bec06f906232311d41de060118df05c402f506ac81ffc37d51c2a215a40ad807da4f568b49d51ce1eae065301e0119761f0a422c232790be08440064f81bc119ac06a00261235f8127e135a11ce8a5642d223ff809d2050d1d7e0648020223afd03ed2ec016faa05e905f324c641bbe86f04378a1bc91a7c06a00351035181abc06e106b3836bc0df20d9f13b38b16058b48c4645cf01738131eb7fd4ba42249c2cd465dc57aceb824b4a2d1e0ad4ebe21ffc056902b601f69361aebca193c8652464f832980cb88f960b04cdae0c4a8ffe03732373d1a7c06a206f781bf0188c8c475077831bd0c04dc123240197715eb04044080288e7452b216910c4a8be746efa1bc11a7c06a00373036bc0dc00dd605b7aeb0c131e84ca442b810510a8c083605c3a2aed0c020c6f42c921230123c425a0800840147ff024fc09500956025501e010828878d442386c3d08c40cbe465fa327c0ca20c9e06570203d08840544083506e6246f18ce422501971193e0cfb067f0ac482b0416911ffc1ab2118882dbd17ce86f1435101be4188e85c103f022be84fe23a910fb519361b9f380f07ff0e88915f41f8274ec8401452b23ff8096404b503cc21498139c05ec05f3a377d0de08d3e035001a780d7806c106bf036bc0dc00dd604dfa1389132e889f1d1d0414852b2130519ac866c4336a327c194c0654064f032d8198c0cbb033082739d33c117823e41001080288e647ff02f9d1bbe86f0469f01a800d3c0d7e06d781b801bac3a4703c02e924170eba4a425701051108e080f42210115908e48471422f0124423e43ff9b8243ff8180cdc12080084015d1d01051108e080f47ff026b80bd839b1425601e3508c011ca095a044605c3ae640157686010b250cd65a19818911ffc0cd64336a327c0ca806980697018650c34860805fb018b1170e8bfa0256078d87ff0e8703e4c14d1ba2c13f04bf4295970ac189614ac8ffe1cc101e0109d039d31d062e60c3d5c04c2466b219b1193e0ca6064f07c29cbe41005168e85a447ff0e78d1bbe86f05cee234f80d40069e06af01b040dcc0df606d782dbd0b7004ad05c3016b5082886894f568327c0fb48cd60260212c811ce8a564312a227c24f204e24270224390a5209a60637a164455dc2959168e85f242f8a19300ba23964373f0b4742d223ff81bbe8d3e037302dbd0b7039c30b5b093f052b22d1d0b48b98d1ce2016b50b700b6f4373234f81bbe05f242f8a1930dcfc3ff80d12868a4f568327c0ca207da432e03358196e09ae052b23ff87362864c03faa2eb8310e84b2715508e7452b218950be48ddf4378234f80d40069e06af01b041b4c06da06fb035f87320090e42480114024f2b996026b228f818de859902b4257c454f4100508800446022b21051108e113614ac851e044704d69cc182d1d1ffc05ad4f57016f80bd807da4f8c815a8553c3ff9cbfc133072ee397e72c11ead72f90ffe1cbd817b03ed47ab40ad41eae11f39e39852b22d1d0b48862547ff019200c980c97064b01fd518de8bae037e274840d44061a46e78e31816de84c242dc03359328c16b608008a5645a3a3ff8722607f55c9ea24fc094404a00250816b50f1a8d17432b01954101e884704e70e52d233a7186080285a445f32377d0de08d3e035001a780dcc0dd6020a22dbd0a8c0c06170f0a564312a3ff8723e04c24260217443d5c84b20f5681f69139c0be655eb0377d0de08d3e035001a781abc06bc03608359c1b5e099704dfa14c80a6805291bf98c6f85a3a169119ac8c9f0344816b50b700b6f4373234f81bbe1ab20be50a5645a3a16910c2c0bae0d3527484194c069a04e7064dc0c34b8c6026123359193e068902d6a16e016de9b9f63210400447322d1d0b48862447ff0171070ba85d105cb817640b9207f543e4a99900fb4b8b01c5a269a93a42361006530333c19bc0cdf033c01a68132c1937030ca1869718c04c2466b219b939f88c9f032b031fc0c800c9e0344833e80a6285ad428c016f016f4047c44cfad6600aa48aa744530203d109e124a08008b474251012840b5a8689468ba327c0cac0cd6033d019540982880f42140154915be05716b2f0a5647ff01e0109d0e2aa168e8cc74d24ac969194c0b7b349508e64473a2959168e86245c3f017c91bbe86f0469f01a801abc06c106bf049e4121c890f028f0223809ac893f02612692419ac8cd74336219b539f8847c464f81944194c06540313019240a4a0689034c033b80cf00d2e0298a16b54ec428da080288e7452b218951ffc0648029a829bc192e0c960637a37d91bee86fc46fda34f80d4006a2035201af80d8406a10359049e409c4890e444f82238082884d644ab81e356904ac360bd40ffe03e4a2959139ce15e1a7c1bb270a6e152192e0c9618df37d570910a564312a325c192c0c6f46fb234f81bbe17c608802ade1ffc1dbb0fc10ffe1bf18dfb0701e07f545d7017a817cc8ddf4378234f80d400d5e035e01b041bec070006bf085440fb4b82f431c02c1c1ffc1e1a0fc108e74312a3ff818de863e1c1021f81160e367d0e7e01e6109849902449f81665be1418911ffc078044cb869a9194c0678034d064dc0c5885190298a14840fc08afe1b3e8d9d83cc429591ffc38084286028580f1ab7d00f310ffe05f3a1bc50d4406f90623218440fc087985be482be90754100511ce8a56429e2dfd0121c859a1b9d855442b44dbec473c100511ce9279027022439113e373b08290ffe02800283c0a04050403faa1e610f1aa1793e45276517cf04b20983064903050619852b2debc29e4100511ce890e42c88dcec18f68414461bade1852b214540a6c0a6e56331eae098337c9361f04724238a22f808c008cf02349034865f21985193e06540344819b43d5cd51e6372135a10dc383e10dc1dd611ce8a564312aa7d418deb3e80a79057c0edd87a69b7207b286efa34f80d824526575e1e9a10de1e866dc81fc22da0100611ce8a564312a3ff817ce8ddf4378234f80d40069e06af01af00d8206da06fb0359c0da40daf03e4ade3d09c804e503c021dd10a5005290faba243918de894f02c882238aa7c239d0b488ffe1bb101dd16f00090e4497012540b0222eb03ed217a40ad08b9f6ecf04014312a3ff86ede0c6f42c88dcec0828954f425e02238099289970215085440fb485e909c1062547ff01918191c0581117581f6909741748131f0401425e017410858132611ce8a564312a283c175c188604872413d08028ffe02c88dcec082888470c65a32981976154f42200223808b0845644cb815a8089007da42f4812f82704a7dc48fc169157ac0be746efa34f80dcc0b6f5b9783ff86e641f260b22b78a0802859116f106828c7544e682be2132610ac10520b029fc61ffc07e0457f372a87ff0139009ca07804fad077487ff0dc9c3f361f6a0b488be746efa1bc11a7c06a0034f035781b4c06da037081b980d540d6706d7837f816de85080473a29590c4a8ffe02f60dbfc0ee88bae0c4302439209e8ffe031c016443c320c7b460386c3c3c6c327c0ca8069806971d238473adbb06df2090e4497012542b44239d14ac8625447d0413d080286254316816440b342de20d0505bac20a41005153c842c021884c99b72214381e9c0f566ba936e047af81fb80ff0d7520b4886255aebadad50b6a05e2031a818d81ef60b5e02d8866456b600ddf437821bc50de48d3e035001a881a8c0d5e06b381b481b5e0dbe06cfb6c0859781595159e889e153d36ba121d08e7452b2dae10a6436ba0294090e858f8b7888f3c29590a788585521708e74312ad93d0a240a260513814501d4e0f3e079f83d3c11fc048203180da41080285a44272013941dec876d4cd3a40441bbe86f0469f01a800d8206e606bf0269d129e04a8020a22dbd097c05ea22933651428402c1c42a207a45b3aa17a417cc8ddf4378a34f80d4406ad0364835d80f4cb5aa5b3d83c990c181fd841d5040144bb827e90992885608d9097b137f36731ae8876d9b3401e1917fc1b0f465f21989193e0656034481a601a5ec9460802b65b425502f9d0de086f1435001a880d5835b646bb0231d106e132a0b488b6f4373234f81aae0d8f06f3018102dd284a913cf0a564cbb853c8473a18956ba8858a058b02c5c0ebc0f76047f8d910332c2cfe08028a565b11a139009ca0eff4773a669d20220ddf437821bc50de48d3e035001a881a8c06c1037301aa81b5e0d760372015710b428446029a01051212a84b902150263d134c26fa11ce862545838d2f10b0c058a058b02c5c0ebc07b910a881f656bcad81a101e88ce08f9040144bb0132510ac27fe175c1a610d352329819760cdf0338819e00d3419376be70a5642d2217b017cc8ddf4379234f81a8c06bc036081b680dc809971aec815950b429347429a02e7c4dfc23990c489a9b030ca186932848a5705238149008f897f5431622218135e7892080299a746efa1bc11a7c06a0034f01b681b5e055c4223010510bd8089f159f07c807cb01e846978857c5b3904a8134f040044732d1e008e48471445d81184117e0462023301e196b6c86a0036501bc0334e0ef64d3086aa808f8995e0467823381e4c880f427f2303cc5ec16910d900de704f3213d10b8418120c4a8635031b0664553889c2a1bbf35a25ad323cf80f72a7d66b4629f55a3c87a69a3c8fbf83b683b9d4fac2959514414f2155c156a14ac851d058f18eb852b227396ce411084cfc2d1d6b12355d4c9ba19240d30869a4e7e0327c194c04c24683834583d102b9a08008b47431222fec17fc05fc02d6a1a251a2c8d17464f832980cac065c03340335819de0d07034a01a680caa04c14261264dc0c58b54f430ca1900080404250298a1299099c115a11cc8624458702c3c0b100e3607e781fb008ea08ef0314354385a3a18690d28869546972327c0ca20654034481a100cda05ad4573216f8261410016a96080f44178ae7820022d1d083205be325d0b47464f01a24692c16b6168eb50745fd82ff86a1a05ad4caf0d4c9096a04c1466b219b5193e06540c2aa198408c211ca6a3c8c9f03428d4a87df4373d207686a2035829c485a3a30580af4846a02bc240190b9004610260a11c90cda86540cc3040045a3a32f819ac047142392130508c20b8f02e4012d8101e86504328819780d0c057811af0689464f832f808e48461136c0fbe87ff8d3e90baa195e45d701a25193e0cbe033c8341c08e48ae6423085459a6e83cb969e88c17025a8c6b5a42cd24c690ab4ec464f832f819ac0471427c84c185a3a32780d1205ad5a4b2335d0cda8651032a01a100cc205744238a118408d2401a13de34ca1a5d8130919ac8cd74336a327c0ca20654069301a100cc20d2e02ba211c5690a8461136c8c1e85a3ad305193e068507df230580af0b48542e431ad85a3a33580d2804c145c7b4859a18ad9c85a3ad2a0695e05ad42df02b991a0e8684464f819441a4c06956953068943452327c0ca20694069383079a42c2d1d694205ad4344a9b61193e04612aa10b4742df0129015cc8d0743422327c0ca21006465f811a8238cd22020042d1d0b749a0208008b47434a234b9193e0654064f01a240cda05ad4caf01305098484b43c910c2f430c2656ccaf42d1d0d288d2e464f819500d12066d02d6a657970b476ed197c866252f02327c0cac0689034c034bc32bc193755f70a5642849c929075223580c18c786168eb456078b22ff808c40472465f21989193e0656034101a240d300d2f056f016b5326e061a45bb25f385a3a18913b768cbe465fa1989193e0651032b019c80d120698033a034bc0b5a99371a1ea18300c1209d603c2218b117fc0462051789df85a3a18650b7430be168e862442fb02fbc1f8e8f3758f11dbb8c9ba327c34c416915cbe2ed8196b22d9816ce05c402d709a383240331b19980d0300e2a06255686a17a017cc8ddf437821bc51a7c06a00351035780da80daf06df02ab852a207ce460f8239d14ac852913032c6f1730c239911ce8a564312acf1511ee0e1f03d7011d01e8ea9f502b50cf5867c0076c4d4ea377d0de086f2469f01a801a8c0d5e036a037d81b5e06e40557031bd0bd007a542a4096b467ce07b153432323999ac2959183e04584220014a45cc28b370ab906255686a29590bd00be64378a1a881b7c06f90830b33e8312a139009ca1a9d43b62377d0de086f142f5034f80d4006a206fb0379c1b7c06f919d70c6f8312ace6509c804e5052f86a751bbe86f04378a1bc91a7c06a00351035181bec0de706df01be41b3e0c6f42f40ceb86736ce9214ac858542868307c0c42ae640607268d453b485324e0d0a56438401de51dcc29f5060f814a4668825d80a7906160ba69a9d99caa1c700e4c27420e3108e643122a7d466f28b0f02c481fb00c5007d842b5029590c4a8fbe42a4096b4115e84480d4ea17a81bbe8d3e0360837d818de8529027129ba409743b9a168e87fe19b122d381f74856a19b683f1d361a1f254edda283981941420361a047142392100111ccb1ab423081244119c1dfe101f062559aa214005a1a85e805f321bc50d4406f9199f0cd58141c1dc60ad40a0e4ac33339599d217a0183e0be64378a1bc90d440d46037c8367c6688333e19a0215a84c92958614ac8a66028681431844cccf866681dc614ac897f14ed214c92d7cb434312c1895666cb43655f618660bd05d3a0a5452e214ac852913032990c29e4239d14ac862553a0817a417cc8ddf4378a1bc91a7c06a206a3035781bec0dbe0372031bd165c130a0487214a92874100111ce8a5645a3a16910c4a8a7b029f029f814fe0e26079d81ee008080f66597da17a417cc8ddf4379234f81a8c0d5e0360837d80dc80c6f459704c28121c852a1217b058847323ffc0f6c856a02a8219e919ec8cf7464f81944194c0cc6067f01a400cb20684065d899bd14ac862543ff0271c09ca076e4d4ea17a809740ddf493b034f81bec0c6f431f014a4179c04e242240560820022959168e85a44312ac9cd14f40a7b029f029fc1c4c0755079d81ee008080f6655eb0a7d463580c6f594d2139009ca0a5f077ba1db90a520bd70cd3a4044262e1319093b0377d0de48d3e06a301ad00dcc0d9f05b7a12a0654c302f58e30285c0f88a5f31e1d040142af02cb824421065095daaf5563a604b20beb05e153104105211cc8fff194501ed90ad40550433d233d919ee8c9f032883298198c06590342032ed337c169117ac315545f32377d0de086f2469f01a801a8c0d5e035e01b041b4c06da037301c001bac0d9f037202dbd0b0a861d5f21040142d2218956412854002a0815081c4e079e03dd03e18102e081e07b3ac91032400c6f46fb234f81a9e0ddf05f32669c0ef884e464a10cc64663a1991193e0ca6032b01a501a2c0d360ca29b8c8229010e41edeb24a0edda6c34824c1400141c0a06076f23c9d0970132614acb20f07b72c8ad0a000a5f15b6a28180a0a0f274787a293c0c200bd717320239d14ac8be65730a377d53d48598069f014701abc243a11ce8be746efa1bc11a7c06a006af036bc0ab48ab742c602c7c0880090e4248023991ede9dbb465f232fd361a8c9f0328814b8198c0665023e222fc48bc2f58165c0be642b2a377d1a7c1b6a11cc85a4431221895637c8a1f02880387c1d4c2bd614fa8c6b018dea95103d8a1e95638a0be746efa1bc11a7c06a0034f035581abc06b4035c01af00d8206d40373036bc16deb1df58aaa303c0c200792507522358197c913609f504014473a2959155c31c605eb814a4639c899758dc0105163780401576e21138125e885f09c504014d6b226fd09c2859802170b9850c2025fa6246295a0a000a0603c92184062aa0bd762dd058c2a07318d3bfb055e20950b3702cc01571111c243a088c0546156f08e74312a2cdc0c8a0c8e02cc01571121c888e35af1db61a5d191f1b7d0400447321184117e047c46632331d193e0ca6032e01948319c203e168eb19842d483fe91dde8a0f05d7266498ca81de55dc41f96328a27f10553a99692b0c2a185c3c1b9932e02f9a17ae5d3a11cc8a5643122189562628b0f02c401c701d760f8f47df2a7d457ac0c6f58a783b99141c315118aa81f610a900bd718b721430142c0f17479726c3d11ac0cbe4d7e05798473a29590b488be646efa1bc10de28d3e035001a881abc06d40373036bc0df20aae05b7a18850b820ab742ad21238166e090e42952e61852b22cb860b0852a5db90c0f030826c3852b216910a1a302f45eb02cb857aa8be6498c84c5c0b42930a02950466d0de0a9da582c234f80d400c3706d301b980d540daf06eb037f824fe8b6f45578a5905c3c29590c4ab092075701c540f980f8e55eb0a7d418de863e18618c4881dbe850d605f0400452b2189109ca0a0e0edda32f9197e8661464f819440ca80c9e0663019c80cea0689034c019d00d08066d031622f5c17ccb0f946efa29980a18061d069f0b9850f1086d4059b8118817fe0a2f027822ab8268e894654ed08e7452b22d1d0b488be646efa1bc10de286f2469f01a800d440d4606af01b500dcc0daf06eb01be40dc80aae05b7a16e00b5ab0d90310a1704156e855a424702cdc343a243a11cc862546078321c186e0610176e216850f28849002c602358096a047c4260227d9117e093f027522e1d17fe0a8615dd08e7452b22d1d0b488bd6059702f995db88ddf437821bc911f4052a069f01a801a8c305846d301b680dcc0dd606cf81b900c3a0c370308049fd16de85a1429e21e51155e05b805c3a281841d4893f1155032f90cc28edf464f8195009ca06890336816b509808b8e09850a564312ac1590a000a660286014340c3a2bd74312218f860b0306c077781dc51dac877242b5011885dbe85480239213900a5c0cbe465fa1985193e0651032a01a600cd20674033e018b10aa08bff0543afd382728c1981f8e0faf5324a2e9d3f8c89641f74078a4edda32f90cc28c9f032a032780d12066d0f57013053d6e130a17ac0b2e5cc30a5645a3a18910c4a8ffe1811217d817dc072607670313c1f8ea9f515eb031bd606c855e05eb02cb85db8849002950b9850c200f37446b083a9197c8c9f034281a200b2c15ea1f74b0334272a4f998178eef85d7a1a3136161a360b488be746efa1bc11a7c06a0036a01b980d540daf06ff02ab85fa22dbe080288e7452b216910c4aaee305f32377d0de086f14379234f80d4006a206a301a781abc06bc0360836980da806da0373037d80e0006aa06bf036bc1bac0dfe0354035d80df20d9f0372031bd0c7c2fa54272013940a5c0a5f177202dbd0b702fb757e48bfbd087c087e029484e1852b2189153880aae17e6215a80a902fd103b5276ed0a520cbe465fa19850a788c9f032881950146e06980334819d00cf80ed643162154117fe046202a2012942784169153b4a08354b222e1888f41dc51df684a841070a5642af02cb85e7a130a176e2a7100a5405a1429e2323d186e127f455782e1d52c8076a42691a308200a239d14ac871a03bf21dc953880529091b2a769535684a8042b844ec41068a9e048722cb8bf3c2d1d0b48af80075b81c6816dea9c402dc0be40155c0faf42b507ab43e3205ad42a489fc50aa09eae05430be103b942959165c05a1576e214a8191e853c461b849fd155e0b87482d1a3082ad2a76941068b1f52c908e7452b216915e100b6f42dc0bc6c5e9e20ea17b2a157840908a8616528a710155c055a458f82cdc121c852a0647a14f1186e061005c3aa59076bc76ed5e7a050514e20bd740ee2a0834255078a852b22cb8261405a1576e214a8191e853c461b8184024fe8ed7455788aa85c3c2d1d0c488cbe465fa6c34193e0651064f033180d0a0688034481a600cca05ad431622a585e6e84014473a10f810fe040c08c6871882d22189553882f2e464382cb80c42877142e1208382002239914ac8ffe02d0abb710b1804900295011f10b2c0c8f445f81468122e844106078203d08d42bde08008b474507076ed197c8661464f81950193c06890336819f03d5c05ad426121305152c04b60f5c05528200a239d0b48849c024f03838081c18e854e202a785dc40a0e03ad276ed165c130a02d0a15a10aca890e422401560092017f1026a0e9e9771104a865f21985193e0654064f01a240cda1eae026127934260c1394c924bb14312c7ab44c969eae4fe30771476b2141512cc239d3728090e4ccb130a8200a239d0c4a84120413024181cce0e6e073f81d240814040d047d812000e72ab220c900ba185d88abd634810a5642d22189517cc8ddf437821bc50de48d3e035001a881a8c069e06af01b040da806da0373037d80d540daf06df0367c0dc80b6f4637a16e05d3e8a6602c2a29590c3a050d073dab9850e5a84e552d50b474e7e8ba215cc8ae8a02c2a18401cf68731507522818197c86614d868327c0ca8073c4d1401a240cda2ca80e5b04e5091a872d852b2b6d429e429590c4a85c402f502f991bbe8d3e06fb01c0018de85291736039ed4c96073c5386893f8165c072d474ba6408191e8a0f0398a303c4bc083aa09ca072d4d4ea17a824ec0ddf5611234f86ab429590a680b3a05f3265c0c42c100514ac8b4742d222c785a9a192005f3a377d0de086f14379234f80d4006a206a301a781abc06c1036a01b980dd80df603550359c1adc0d7e036601b481b5e0dfe0354036f81b3e06e416ef8b76d16ce05c402d70b85509300a6e059d0a71118f68e670737039fc0e92040a039ca2a3853da8aae42f484e500e5a84e50507016150c040e7b472fa76ed197c8661464f819500d12066d0f57016b5128e130a14ac85a15707a14d818f68c3f0b0b04014473a29595be2840a0206823ec5c0a851502992786852b2114818f6853c45470a7b51576a9cd055722b1c111eadf302c2a30dc0c0405d04258013684d3c114896f425384f34100511ce8a5652e3831ed0a78892e04872b78808288a8e14f6a2ab9158e11385bc3145b0803054d025f05d08200a16910a80054253db05a456eaa39b80eaa29c416dd0b6f82d22b73d1cce0ea614e20b6ec5b7c10050b48adc0424e812781cae081602d80a7100b428a8e14f6a2ab90ac80ac709c105a445b7ab6ed538887495b692db912e39112852b2b6d90a6c444a2224ab1414ad0401452b2169108a40a6e029c8a71118f68e7f0205010340e728bf60603817080c020439072fa3a5d099405050396a6c3d175c6e4a080288e7452b2169158d82d4b431c02c7840848be7424c012640a680a6e029c8377d0de086f14379234f80d4006a206a3035780d8206c9036a01b980da40dfe037c81b9018f68b3f56a68243908240826022e022e81cce0e7f03a4810280e5a8a0e039cab58c16de8c0703008397d1d2e85810d87a2eb83c3239ee0b4885ae16a7a17a41cf68aff16aa83a5d175c1e19107501cc513f48b9e09fd05a4462322a38173c29ed42b204e2855702a394f6c100553f2239e14acad264280014e40a6c08e7452b2b4c4497c8e670737039fc0e9208fb024001cb50e729b9402728af4c209ca1510d8683a5d0a181b0f1cbf0e1f071301c700e4c0708438aa668909ca2bd3147387188f571ec8968a229e81c4e0e6f03cf01ee81f0c0ede427283d9d5a34ab7c5389247248100a150334e0f6e5473877c9688a38381caeac2259b4ac5a0312ab42c18dea7721bed0a5642f402f991bbe8d3e06af01c0059d42cf3424c0126414dc29f54cd12387c1c4c071c039301c210e50a741038aa13904ffa413a33f09020470f838980e380726038aa1c6915f4ac8611ce8a564733839b81cfe0749047d812000e5a8e97439ca139442a22c804827214d125142d1d0b488625563721a881b9e06f90dca02dbd0b700be746efa1bc10de48d3e0350035180db40df60380036bc1b3e06e40637ab28559328c474623218400b822ca514faa399c1cdc0e7f03a481cb50e728e7b4398a1394141c05820edda32f90cc28c9f032a01a240cda05ad4f57012d4260c100511ce887b043f8ab7852b218950b448c8e029e2a4ed1c4c0e6e204104014473a295909300499029a029b8590029f5443d821fc1c3e0e26038e01c980e1087284cd121c550ab884e513fe81670209c8bd620c10e670737039fc0e92072d474ba1ce509ca0a0f0583885440e788b2e05eb0323d181e25e00edd8e7b8312a1bc54dd4100511ce897f15e8a1048104c09060733839b81cfe074902050103411f604800c900b15839cc2ff95dbc189557ae85e8060fac0a852b2169108a42c1d074ba1420160e2bf2427203979334e8ddf4378a1bc91a7c06a206a3035581abc06c10373037d80e0006a8037c81b9008722c355021214e4099484c9425416f2852b216910c4a8c6f45eb814a458440b6f42540132909908539028504b7557a60731459384139360439ee08a404ba1386a13890abc114614ac85a44312a11480a1a2c081591010e4099484c95184083dc18deab00469f01b9816de85e805cf02f99350a311a14ac85a4422902c7840848be745370377d0de086f1469f01a800d4406e606ff01aa00df20c7b421c831190c021f0d09930a5642d22114842a2073c55ea8af61163c204245f3a14e41bbe86f04378a34f80d4006a2037301aa81b5e0dfe0354010e4099484c94d0516f28312a31bd372637da17ac0b2e27290625524f8be78200a239d14acabae4280014e40a1a050a050b892f910f6087f070f838980e380726039421c351c2e996242c602c1817fc04620a81a11c90c180cbe43312327c0cac06980697864dc617c2bfd325c10050b48992415b6229e80a800542071381e780f740f86040b8207816be29ed0c9003d9d14ac862542290adf05388191e5239240800d4428540cd381aa01ade06f907b721df1087204e4026527ab442a204b1543aa1f150c8a0c474637a13c41bec998d469f062180d9a14f20c4a8d5e4359234f80d480ddf06fd82f99334e0c6f45eb01df156000f6e4272085443e2c6480569820420c8f2ac880d440dcf125f2100511ce85a4443d821fc1c3e0e26038e01c980812040c023f08b95160c2b5305b7aac8438ac11480e2a8439159d2132909c822aa334504014473a295914dc29f54cd1221ec10fe0e1f071301c700e4c0409020601390320c2b22038aa169108a404390265213255658a74102e682e780e308be650a881bc5343e1ca20b488be746efa1bc11a7c06a00373036bc16de8b86156f191f0d510a5642e2092880e30a2eb4272014b8334485324f370866158aa21bc7b348a95589c14c94d24abc5587423990c488fff02c485548437ab0785ff061a869f01a881abc29c433f529f5497d0a56557e21260093208e7438a86e50487418951bbe0def10490be6838aa4be830d22d1d0c4885fc05fdaaf285a3a18914ec40bfa0f8b85ad852b215f053e8850005330a81912fe0a1702868142855ae086f04732ab6d08e808ee03c2a1e49086a086708032a9e03d2cab311f0c0f0f555087c58473211d411de0f2e478ba10d410ce1006464f83ef9197ca8960800862455400aac01e3e0e9f03c221e45086a0867153aa3c59101e86380306023580ca086524653a1944194c0654033b01a6819cc062c42750291827d4100155528f37421a8219c1f8eaa79101f0400421a8219c101e8c9e464f832f854508bfe020022399168e862443ff03ff81ffe0435043381188101e8c9e43292327c194c0ce70683834380d180694034d064dc185e861a42e30176116ec0b770577213c10c7409160b1d0400470ba1c35086a08670407a1c69193c8462046b113d8423880f820022d1d0c4887fe07ff810d410ce080f464f219410ca48ca7464f81944194c0654065f0339c19de068c034a034dc199c0cff03488331c0cfc069a0673015505450aa5142fa817d8169c05a9536f1b930312218951abc06e606fb031bd0c7c062c5514264dc544689c70296014b808aa08a7047322d1d0b4887fe02fe030bd0c348c0f02e301761179c05b802dc82dbd18ec85e802c68621508f88b270597012490ac208cf0f2d07e5479d21e4511ac046211bf193702fe0239911ce8b4742d221ff8185e861a4607817180bb085b805bb82dbd0bd0188542cc02439121e047c5505228bc0f08860c1e2d053142910275813bc1e1210dea6b210dc1db21a7c0d5e53890a5642d22377d0de0a9da469f01a800a64279b53cf087b043f9906827904b0825c98d08dca29c48200a1691520629ec424e021b8c90c21bc75742c78c8ec648010dea79214aca9ca0c4b190c0c5906e606d78a6ac5b7ca7000e2a1b9414e20a6b1202204c942652687017ce8a564312a377d0de48d3e06a3037d81b3e0c6f429e214a80c8c0c8e2461055a42d0a2b185574377d0de48d3e06a3037d81b3e644611ce8a56424c01264487429590a2a0a6e029909e6c0e2aa6e20df81a4017cd25c7536d05d80c310be742d22377d0de08d3e035001b981b5e0b6f54d5821b876fc239d0b4884ca515522e18123c048d157704014473a16911ffe0412041301170117409060733839d91cfe074403a281d240e94040a0206823ec3240295014c02219810dc072d426522f9d1bbe86f0469f01a800dcc06aa06d7837f852c82dbe0e728be742d2211481bbe86f04378a34f80d4006a2036481b980d540daf06ff01aa016de85b814b081cb552c8043909950b37059704139155c20484543055a8312a8aa918f4682a168e8a0e073da76ed197c8661464f819500d12066d02d6a7ab8098284b2025a827e8398c18582c2c114809c804e5072f21cb5334e8ddf437821bc50de48d3e035001a881a8c06e606fb01aa80d980daf03540367c96f4100511ce862547ff8a3d05222845c045d039d90e8a074a047d812000adc20420c8f21a881b2c06f905f3a377d0de48d3e06a3035781bec06e40637a1689190e0b2e0593813f8188c104e473da1cc51d2e8580050301ce510de6c0a0802a90b4208010440e442902499b05a44312aa4110b6c0b6e06330a4093dcca401418421bc7b3c139410dca3ba1ffe056e03e803e9c0faa075803d101ed449149b9a4272810e13ef43ffc177c072103a203fbc497e3e9a1ffe28e447070395c0eb08ec60767a4bf82b507ab43d5c8fa611ce862547ff8a30d1cce0e76473f81d140e92074a047d812000adc20420c8f21a880df20be746efa1bc91a7c0d4606af037d80dc80c6f42d12321c165c0c46082723a5d42a21ce6080288e74312a3ffc5144887b043f8387c1c5c871c0391039380adc2042038aa2f9d1bbe86f04379234f80d400d4606fb036bc0dc80c6f455ba1689165c0a86038c21c6915f481221ffe2890144a8a264512e856e03e801f544fbc1f1a0be807ed51190fff1449a82783dd03e19446492f90fd007f850a70fff03d123d581ebc92fe1ffe285343daa3df81f0e056e10210647948e4902003510669c1bdc06f907b3aa1501edc856a0f5687c6450eaa86b457d0f6f8312a16890dc48d3e06fb031bd344407c54ca2873b07b7c239d0c4a86450637a37dd1bf4998d435003518092c06c206bd83dbd132e054804df22a993d5c1945076f21f1509700615188d1a3e0c4b0fff140f0a13d0adc1f1a0b48862547ff8a0a8506085f902fd031980faca7b9540fa283c17ce88e746efa1bc91a7c0d4606af01b240dc80b4642d122478121c849403f2213f83b76879c430625e08473a16910c4aa82b53f6a4be87ffa82787ff8a090504c0fa7358524be42bf07e28312a3ffc18cc07d64583066985f3c2959168ea7de42b709fc0497ca7b9540409f594ff80fbb42b507ab43d5c05ad51f483c1d146e19a743c826699128e8ed2174e27fa53fe03eed0ad41ead11f483c1d334e99a6457f07e485079b1393fb81604ccac9fc53e0c329839da18661bde86f9469f01a881abc0dc74f71056a3e3708e742d2218950bc20bc60cc8a377d0de48d3e06a3035780d8206e405a321689123c090e424b04e187ff83e9c0fac1ac25245215a40ada248c1f3d05a44312a15b84f6824be42fc89ee54f8a8c4646f7a1be51a7c06a206af0371c4f7026491f770ffb4d1b8283c4cc80fbb4d192377d0de48d3e06a3035780dc89ee248e61de211ce8b4642d12247927fc239d33228ddf4379234f81a8c0d5e037202d190b44891e048722cbc0fc4a64b1f6f08e74312a3ff81ffe058a058b03f390fa2856e0ccb05a18473a16910c4a8ffe07ff816c40b640b6605b3817100b5c278642c502c581f9c87d142b7016850dc88d4603791a9d87ff03ffc49f0857c13af01fc41fce071e03a083af80f500f7703f301f494eea84e511a3077487ff0839c4ee01f261a7c0ddf353b0ffe13b5a15b00fb4a64b0fc10ffe03f02992c0fb485e905f321bc50d440dbe0b0919450c9b817f80a0c186a080288e747ff89ce50874087b043f8381c0e0c0e1f0713038b90e3807210393015b83240190613a081c614e8a27434433021b845881c2209ca22ef0e1107155325871a8312a17a417cc8ddf469f01b681bec119e20c104014473a29590c4a8fff022909c1908b20e06072b0399c1cdc0e76473f81d100e92040a047d815b8324024a8138409c65147c0c7a05f3a1bc10d4006aa0369036bc111e553e0e728e7b532581cf10bd20be646efa1bc51a7c06a206fb093f8ba5c18950e7885e905f328bb49ca421b84a1a1cb611cc862447ff89af9161e058802c4838d80e7c075c03dc03f3c0fd8062803e8215b8324025c71377a139009ca0efe4fb30ee687c7a21bc4dd007d853748943477342839373c9b3c7df415a84dc48ca6068b07ab8f1cc1ff8197606800349022bd08980bce055f215207df411a8803410010d128d17464f81958197c06550238a11a8407c18950bd20be646efa34f81bec07000637a2cb8191e9902060783cb941d488d6065f26bf02bd416910c4a8fff134883e980faa0716039d03abc0f4407b4134f83e790bd2056d05f32377d0de48d3e06a3035780da806da06fb01c000dc805561282831bd165c127a191f269b4272821b8141c7a921ffe0770534a01f191ffe086f13258f9f87ff813903ecc3bea0adc217912e3a5d88312a1a790d428d3e03510377c0df863ee10dc1dba141e0bae0f1ca32980cb40cbb4cff0b7b0985040147ff8981c08b088af43bd2221d089019a7420a8377d082885ea069f012f80d82138a355e04584443a122009142b9e197c8661464f819500d12067c49110b474312215a83d5a1f190553a99690bea05f60f13061885a3a7a211da41001168e8936049b81d650e9c84c0466b219b1193e0ca60663032ecd57c2d1d0ad49522168e856a0f5687c640b5a9eae41d308e7452b22d1d0c4a8a37028f0669d1bbe86f0469f01a801abc0df603800379c121c8c6f42cc018f80bd025c90647a6408181e262403b403fe80fbc87e5502427ab4c5fc1001168e8a0f05d709859126c0759475b213090ad40548033722a990cac33ea4c268fba4e760fc78e7e0621d098484005175862f40f2ca5ca0f150bfe0231011c92dd0277e099808e742d221895353a85ea06efa34f81aac06bc0360837d80e0009970637a138535ac89bf424b02e78647c2ff808c40575423921a110ca232fe1d6c8a0e0260233590cda8c9f032a033180cc204714239211a0117e11f2197c8662464f819580d120698069786578e91c6a750c4a8ddf437821bc51a7c06a00351035781bec0de706df031bd0bd0945e128c941a11cea51414ad0401452b2189508a40a3e063d028fc17ce8ddf437821bc91a7c06a006a3035780da806aa06d781b904a0a0aae0c8321569107e223e4b48a50d0ed90b47432e232ed193e0ca60344833dc0b5aa5430aa10401529e215780ad4256148088966941069a1c11c1a53b8200a239d14ac85a44312a11484aac85e802e60173418de898f4264a37d91bee8dfa46fda10701a7c06a006a301a90082886a9035b036b81bbe06b5036501b580d64042a042b0669c155c09ff0258a147009e2088f048721884125e8b27059b82ad9150c225f12b2a3a591cf4873042841b02902403f1c409021510fcb0b47477781cb01c1e1ead0f8c816b50ee48b4742a40950d0244189517cc8ddf437821bc51a7c06a00351035781bec070006f3836f84a8431be3d5a1f191024215200b5a8b76154d08e7452b21615183e062152888c8f82f52535852b228f80a3a0be74258a658c3784100514ac845205f32377d0de086f14379234f80d4006a206a3035780da80df603550379c1b7c06e4128ca28f8147e2505055701dc5320ca083441f088f8312a31bd11ce8a5642c2a307c0c4298854607216600a38243a49fc1616353a85ea025d0377d24ec105c469f06bc825a080f8473a29590c4a8c7a051f81685165e243a0c4a8c6f45970307cc42c1f85141c89661ffe24705278893b50e42074412448fa687ff81c701cfe24890fa104014473a2d1d1ffe24cb421d021ec10fc0e0703830387c1c4c0e2e4393015b846202042125101ca10e30a4cd4272821b80e2a856a05d707ab4476885ad4cb781288346a385e0e10a30443b324bb1263239581cce074949710fff1261a9224757c3ffc497a24b843eaa15b820402f9e1ffe24890f450fff0737092243da4100511ce8fff12438925d08b2045c045d038181cec856e1188064791d2e86a206cb24a48272013941cbc9f660e5b0e7b457da2bd8312a17a417cc8ddf4379234f81a8c0df60372031bd165c168a1ffe2489038b01ce835849b9a42b4815b41f3ca48a427287ab43d5c7ce61ffe91d20bd491ca3d5c2a9a0b488866123d891e10b9a086e07ff891d10adc19200264821bc76fc21b80e5aa2e243b30fff123901f1908700770515221d982b7040805f343ff81ffe07f107f381c781c7c074103a103af80f500f7703f301f4947ac21d907ff01dd109ca23f946efa1bc51a7c06a206af01b041bec06f911fe81fd5141e2450421c07c987ff01f25168e8ffe05d7091110bd207da42b507ab44768a3dd0b5b08e7452b22d1d0c4a8ffe121701e01146e0a3e028f01e3518de890e521901f690ad41ead0de5a3b482d221664310a8b9e24f30a5645a3a18910ffc0ffe07ff869a934c21d2106530337819be0678068f81a683626193703ed214c548248638028e818b10f1a86400cbda30b90b782f1e11ce8a564312218951ffc0c6f431f018b14802188542cc81f81121c8afe028e0186917f41e361ffc0c0f030ca2bf83f041895188e8c46431e1f0c85a3a3ff810dc23d745f3a15a40ad807da4f56816b53d5c23dd11da01fd547c80780450707b21194c0cbb06639aaf852b21895147c05f042f4066f93e4031be14ac8ffe02510251c0f008a370f1b0ffe0f930ffe049f88e340ee884e5043703ff8475c0be742b4815b00f9287da4f5687ab8476807f551db88f082f841a8037c429590b48862542f40173018de8c46451f014740df0996312bd06fc4351066f82f84283c3d9084c246530335935667c2a0802862547ff0377d0de086f1469f01a800d4406e606fb035b81b5e06f9114901fd5141e2390441f010880f928bae10a882c1c098487da4e7e215b00c7c236c18df0a564258228dc4afc3ff8468c20e711af81fd50f928ffe11bf08e090ad88dfe083813261ffc0be642f4885443ed4377d0de086f1469f01a800d4406da0376037d81adc06a806bb03ff842a207da42b6017a409748daa0c4a8c7a15770401452b2189508a404c94ba4210700872842c02e82321d19dc16911ffc231542b601f250fb4a33842d707c20468c1b0d11a6831191bde86f9469f01a880de28d2e1ffc061141db06e606fb08a49468699630df10ffe027207d983c04100514ac8625425d01325083805f042f4031bd147c051d0963040142d228c911bde86fa469f035180d3c06bc036081b981aee0b6f425402558132e04145101a1005130e87d20b4886254623a31190c7805c205b7a1b991b9e8d3e03510377c0df80c6f464305f082d228c2046200b6f4dc986e682d22189542f20c474623218f00b980c1f455905a442e102f9d350a311e080288e742d223ffc45c422a44717239380812040c023f015b8324020420c8f28aa80d4406a806e788b8c5b7c1605175c13903ecc1c2a1bbe8b2e307f0b474f5687c640ad405ad4ca2a0e98cfc0be7823104f0822922c58200a239d0b488fff022c8117011740e06072b0399c1cdc0e76473f81d100e92074a047d815b84084191e4351036581b9e06f4037c88a9445540b6f42e222c3821c812e8264c39ed0afc22bd074ba311d09e2303a168e85080edda32f90cc48c9f032b01a240d300d2f02d6a64dc17f60c2f46078183009fc1cc618de997117cd04a802550148117ce99690d99086f0e730fff113101f401f4c07d503eb01c580e740eaf03d101ed03584856902b681f191f3ca28a0437a27a82d221895188e8c46431e0170818de8c1f16df0a5642d2218951ffe04e4077d27d98147c04a805b7a1b991b9e8d3e03510377c0df87d661ffe1b0d0f5687ce542a20fae47cfa2d1d0b488fff057f8812116ec05ad42e2083a80f2a9dbb428281e2509541f2245b7a6e6c6f7c15b840842258207d0e4f4717a1c310e32850805839b028d869dbb82d2218950be805f902fd01c940e90076607af01f080fda0fef10a608808441e07cd4473a886c334e21df469f01a781abc06bc036081b50446604c946bb235dd0d440d4606e381be80b448b46510899958200a239d09720414441f0108809522224448f02d191b8c86a006d782ad943102aba11ce8520448721b310d400dc6037c0168942a6665611ce8ddf4379266991a7c0d4606af01b900b448b46448f0854c4874100509c80f074cd3a253c1bbe86f1469f01a880d3c0d76020a212e4264c1005130e041c03e6a87cd09c80f074cd3a13481bbe8d3e034f01b040828842a137d21df469f01b2413f6079c450301f9115fe08d60238a32f90cc48c9f032b01a240d300d2f05f3a66990c187f461bbe0be646f78665542a205ec1f7705a44312a3ff81ffe214b42fa017e00bf40725072701d200e94076607af01f080fda0fef031701fd10fac856e10a701f35080288e742290859d42f0098f442b886b91a7c0d4f06c78365c0dc40ddf05a32669c123c0520427aa20dc21cc100511ce8a56434f035780d7806c1036a01051106c041d10ca213901e0e851e0cd3a24390de086f24350035181b5e06e4055ba1689165e2aba11ce8a5650bf03eed4310851e0cd3a24390de48b2f06a301b902d14239d132e05ec05f3213850de4845006a3024390dc867560ad41f190f5688210332a991f0df304014473a1ae91aec86a0035101ab00d9006cc06e381bc4168c99a7048f0148109ea8837118f08e7426521ae51aec8d77469f01a881a8c0d5e06e381bc40df405a245a32669c332a891e0783a243909c80b2f07dda15a83e321ead410908660c9004ca843787cd87ff03ffc3fc2207203f883f9c0e3c0e3e03a081d081d7c07a807bb81f980fa48780427201f2541ce04014312a3ff841ca8c7a031e0840d424607da42b60404432400be744c7a1bc110ae06a0020a236bc106c041d15770ffe02b507c643d5a211b469f037bc188e83a2080285a447ff01a780dcc208403faa311d0df086f9437d21a800d440d4606eb01bc41aee05f044c7a215c0b9a041445b7a10745c3c3ff809948d774c90235180ad2056c037d01f69188e1f190f56a0e882d2237d90df88d3e03510377c1b9e192a17cd0ffe030801f810f308aff050314cc85438aa7904207f587ff021bc3e4c3ff80f92a0e003ed221bd067c100511ce856c08088648017ce898f426521bc110ae06a0020a236bc0dc00836020e8821455dc18950abc056a0f8c87ab4417a05f046efa1bc51a7c06a2034f01b501bec0d760557031bd4140132a0c4a8ffe104201fd5361a20b20637a321841500c464f9a84ca87ff037d90df88d3e0351037bc337c8c474603080a83c6c1895190c0c4646f7a34f80d3c06d40557018951ffc1ead104201fd54122098f46bb235dd0d440d46037881be80be08c86188d0401442b81051106c041d0fac2239d0de086a006d781b801574891e0b2519453e87040148088648017ce898f42652377d0de08857069f01a80082886d406d7820d8083a0aae156f04014473a18951ffe2045440f810e810f6087f070381c181c3e0e26071721c700e14856e027206480408404ca443302f9d1bbe86f04379267e11a7c06a006a3037d81b5e06e40637a2add0b448b2e054301c610e348afb038aa7c640ad405480aa10401422907dcd02042c78332c2d1a14ac8fff03e803e980faa0716039d03abc0f4407b40d6123be90ad2056d027201f191f3ca029428e81e2510de1b0d02829b0f87ff821bc3d5a1f394ca283eb940428d3e402505a44312a1ae41bbe0def04c7a17c1188c85cd0643031bd1bee86a0037b012e030ac18950d7806c10373037d8132e0c6f50040263d3ffa7c220b488fff0ffe82dbd173c05e807cfa6b10310a854805939ac38473a2d1d0c4a85b802d6a15243fda8c860322831190df086f9435001a880dc00dc73fc508e742f826b100de086f24d61a1a801a8c0b27037001b903a9a168214ac8a37051f014781ffc1f99071f01d083fa01e36197c8662464f819580d120698069786514e91c100511ce862547ff01f810a0a1fa402f82377d0de086f1469f01a800d44069e0356835780d680df606bf035d80df2090e4637a263d099488570433010510f928836057f81351097009b603cc211b4125e8b27064381664188c07da4d8107f58312a69080802845206a781ae40d7c098f4fc284ca8e7627ab4ca2c100511ce8fff0fc8a21ec10fc0e2e42b7196c8fba8100508a41f84469f0353c0d7206be06ef8263d099485f0442b9f6a8312a35781bec10594637a166017ae05f0437821bc90d400d46037001b90164c16820802845202b706480323c903e426521a880814040d03540439821ca20d8136e1352091011f2097405ea0faf8263d1aec86a2037885f08269017c1137e8ddf469f06c182541f578637a2f5c2f847d3d0d440d7604c7a137809b405f04cb509a786bf81bc4134e84dc0be106010623a37bd1a7c0d5e06fb1f3386bf21a8035d42d1d0a100b070f8fa78983e2c0aa745bd1b8c82a402be855343ffc3e4a3e7e1ffe0c0636210d7746a306fa852b2189518de86010623a1be10df286a00351037f81b3c0c7b4e4a053c83010c7b857f81520da8c2838f7dc31190c2269de0d441bf2168e8b070f56816b50a920aa6433d26c2c67bc182031641a610d348d36464f832980cac065c032901990c8dc2e785b7c307c637c146023e432ec198e646e0b4886b946bb235dd1a7c06a206a301b980de206fa05b7a31190b9817c211cc8fff0f52215f03922856902b681f191f3c9ead0f5707b21194c0cbb066381161115e991b4d578225c193c8ca7423e2327c0ca8048902440110409140668066b0339c0cf40d07067303418098284c24f67a2d1d0b4a0549025a87ac425342d1d0b5a8b7b02df015450a900ade0aed040045a3a19480cd80cf70260a13093d7805ad4c65a16f80850154608008549025b015450832203e08008b4744a30251c101e84b60b5b055144eb015c04efc6aec5a3c1a251a2c8d17464f832980cac065c066381954c8dc3ffc3d401e411f5d0bfa0c351e470dcd22d1d1ffe1e8742b4815b41f3c9e394653032ec198e191b464f21955193e0656066b019e81a2e04c2455322a9d0a9205be0b5b0a5647ff872451f3e9dbb465f232fd0cc086614d868327c0ca20ca6032a03e79193c0cc60344819641976066d033e01305098484b204e7017b03cce8d3e06ef82f990c4077ea080088e645a3a3ffc1abc06c1036a01b6824f20556082ca243c08f89e54022b21058101e8887425b1dbc82002112008920ace4407a2a3c0832154a08008b4744b3825980b5a84a4101f0b4747ff86e690bac0ba70f1f05ad87ff8784532bc8689464f83e7d197c76ee094c130a19ee0aa642a481528c65c23990c488cbb0663819e00d3404584457a64dc0c588897030ca190008f884890a6306944d858696831c84d087ff83e7d3b7686624f0ca19580c9405fc0697861a8edda1891197c8662464f819580d300d2f0c9b9c2685a3a3ffc1f3e9dbb465f219850cc48c9f032a019580d1206980336834bc326e04c1430ca1869171e62fa3a10327a2e9a2f9e1a7c0ddf38570a5642d223ffc3bb48a6e059d06e5d16760d5e46afa1ac10d628d3e035001a881a8c0d8f06ef836d81b9e06d60811071840aac07c643b82139438760f9e4e14870f02cf62dbe14ac862547ff876a01f5c8bbb0e30a18780f8c877043732373d09ca0d3e035101b341b7e06e206ef81bf80d6006fc0eda014f1310c10594edca2cdc191c0c7b18df04a20b5b17e6423404718312a168539fa660a0ca8066d098308e74312a753d14ac8fff0eaa21474147e0789482ca6c3d165e6eb611cc8a564312218951ffe06160e9b214543a981ceb0eaf01dc13af287c64eb203e79165c0b2f0637a37ed0d4806b2082ca243c0a3c051c077d21e2534c21a6a4250011f1194c04c2466f0337c0cf0069a0336a64dc0ca8053146970149432f6861a431c862c87ff81f1911ce862547ff875901f3c9d6a0e1e031bd1bec8d3e06df81b883a9a16860de086f24350035180dc006e43aa30a5647ff86c4c361a0efa451b9b10881121b991b9e8d3e0351036fc0dc40ddf037e075450c4a8c6f432285f28473a18950b428c7a048f0b26852b218951ffe04e4027283be90ee08a3e028f040890dcc8dcf469f01a881b7e06e2035801bf020b28c6f42cc02c982d0c29590c4a8fff0e98a1394e96c29590c4a8fff0e9101dc1204486e646e7a34f80d4406cd037e014f139d6413e326e186639d6746a168e869446972327c0ca8068903369a5087ff81f1908008fff0e8303e790ad41b0d0239211c5117e04610c4c22138101e902d464f2225c193e065c115f05ec0312a7408237e31be14ac85f24379235181b3e425a0a52295a168e8624466b219b5193e0654034481a601a5c05ad4c9b818b117ee186a194c061a434d193782b51b53831c073a02e9a17ca14ac85a4431223ffc0b92175203b821394395e1ccc428a828f80a3a0efa43c4a69a909400ca60261219e00d34066d4c9b818b10ca8053146970190030cc16911ffe07c64dcfa170016fc1cc44e611b0682d0a6e8ca9bc164008008fff0d86811c908e29b0f045d822fc08c207894c4c227b9109c0d8f4816a34f809200d5e20b30b37052b21ff81ffe1b9f42dc072610a2a0a3e028e83be90f129a610d352329819bc0cdf033c0347c0d340bc70c9b865ec298c54dd1bfc86a0036f058582c8014a082cc28dc29e43ffc37349c7842800722938b60a0e0ee105a447ff871a435849b9746af21420140c0505069f03eb90f2a878946ef837bc188c9a7742e60be68e33071a438e69b94372f1a9d16df0a5647ff86b09323c853603510373c369c9b640dc58f9e852b229d80a706b0a1ffe05d10e090716c38bc1dc20b488bb702ec8b6f87ff8709038963eba14ac9022427481b991b9e8d3e035101b340dc406b0037e06e5c0b448b464cc086e6429e429591ffe097f0272870c114dc0a760dcba3579160e0d3e06c78377c38761c2b1f3d0bd60be505a447ff86c3408e488bb02f921724373e85c005bf027b8d8843ffc37b01ab20e159bcd85eb85f282f605f2869f0d5e82d221724172c15960c5886090c330a5642d222edc0bb20b6f43732373d1a7c06a2036681b880d6006fc0dcb81689168c99810dcc9a79852b216911ffe0538029c814d837ec0fae45dd82edc0bb2050c03b822dbd0f1284e503732373d1a7c06a2037101ac00df805a245a326f301f3c9b0d361f0a5647ff8185837bc0770481121428142e06e646e7a1e550f128b07069f01a880dc406b0037e01689168c8b2702c606f3036063e7a0b48897f027286f290b9205f247ff8377d0de48d3e06a3035781bec06e402d122d1937981b551f3d1b580c4b09470b5b05a44dcfa170016fc062547ff82c1c37588ddf437821bc91a7c06a006a3035780d8a0df6036401b900b448b464dd9031bd165c6eba1ffe0590082ca2cbc37569b0d1f3d1ba10be50fff023926c3c11761b160f1318461b8d0b46463da37190d4037fa1ffe1b56360d05a442ef22dbd0ddc8d3e0dcd0fff0f8d08e74cc28625852b21260093241661abc8d3e32530cbe43312327c0cac06980697864dc30d429591ffe1b7b427281dc10bd4050a050b81434262e079543c4a3eb90b448b4645839b05852b23ffc361a1b6903b821428142e050d03caa1e251f5c8b070239211c508c008be0467811a4816c29591ffe1b650d888fae85d71b568312a17a417cc8ddf4379234f81a8c0d5e06fb01b900b448b46459782cb8cc1c3ffc0ad40f9f42a402bf83170889702ca1ac382d223ffc16de85b80d8ba18e017ce8ddf4379234f81a8c0d5e037201689168c8b2702c60164020b28490059783e791f3e9ae1047322d1d0c488fff02bf05f99197c8cbf464f81944198c0cfb067f01a240d30069d0332811f10aa805ad4316222fc0bcc060d02a602af90ac488a6048ba297814ae190a35f62f9e14ac8509027604f68d3086af0d35414300f12858202310472865f21981193e0ca6064f033181976646e0bd83e7a164e058c0a81a23580c1805480238a2bdd197c8c9f0d0b08e74312a3ffc1bbe86f04379234f80d400d4606af037d81afc06e40637a1689168c8b270597016601f3e8f9e482ca243c091c1adf0d6ca3ffc10de1f1a1ffe04e4027283be90ee084a809ad0fff0d6887c684cb8100508a404e144dfa10b8228c15200ad40afa0d61a2399112e044a023e240b5198c8544064f819e82a841120270c3ffcd5cc29590c4a9ab146efa1bc9352a6a1231326abe174e05d60b5b08af432e2327c19f60cfe02aa0abf864f8c9e84e70a56852b227385f3c23990ad408af422c2225cbf9410010d128d16468ba327c194c0656065f0195408e2880f421202338bfac29590bd469e20d288d2e464f819500d12066d34df08e7452b2377d0de48d3e06a3035781bec0d9f037201689168c998102c804165125c69e630101bc61a7c0d4606af037d81b3e06e40637a1689168c8c8e0cc08273829e427385f3416910c4a8c464623a18400c040c0632510c0616df0b47426121305094409670b5b04004329019b01a2c1a544caf01309098284a134ab040046632331d349e9a49464f83298174c04a1066b01948098284b6101f0b4743360345832bc18db0b5b0b474663a6925194c04a2068b05ad86632331d193e0ca6066b0345832bc130a1a7c0df605eb8c6f8d00062585eb031bd1bec998d469f02cbc0dc4168a1ff68bae0f9b0a564385228dccd1417b05f345fc82684239d14ac8b2e029484c2809c28450121d088e09ab0b2e05eb04d949bb4295933a809ce33cb0625432283218c14c1a880df2311a0a546216080285a4458f02f9d1bbe86f0469f01a800dcc06aa06d7837f834140b6f425e01051107c042215770a5642d22114812ac05c205c3012a018f68abb451f888f82d122d19165e0b2e058f06634637c1ac01b8e40d60c4a8ddf4378a1bc920408d3e0351035180e508df6037c81b90188e8c4642d122d19190e66a20c0219be17bf191e435101be4188e8be74473a18950de086f24cdca1a801a8c063c036601b900a40891e168d08e7452b2189509d0191e435101be4188e8be746efa1bc933728d3e06a3014780c780d5e06fb01b90121c8c6f42cc05a282d22373c0df20b6f42e60c46852b218951bbe86f14379234f80d440d4606fb01be41b3e06e40623a14f10b448b464647031dc637c665c52b41bc5204086a2037c99958200a239d14ac87fe043d821f81c8e870a427402f9d32d4135609d02f9e32ec1b920b48862542fc0311c7fdc16910c4a85e117bf0d3e1bdf08e746fb237ed1a7c06a4037101ac8cb9c2c7c487424b8191c105942c80c6f8473a189518f4091e0637a166082cc23990940099e4cba04d186cfa35180de42f9e32d0265a121c8b1f168d0df6469f0ddf849f812800e1484d445f3a35f90d401bc2148e5fca1dce8bae0f910ede45d70f6783500d6e85a3237190d400daf0ab90b4745d3017542d6c100111cc862447ff81a251a2c8c9f0653019e41a0e069a0c9ba2c380b100ee64573215d1175c05d5020c05458c60869a864f868985a3a17480ba816b611cc86244298a14600a32047c43162225818fc0456426684d98c678624835106b0869f0df6820022d1d0ba405d4021a010d80b5a880f468ba195832ac17345b7c377c5f3c31bd16de86fc43510dcf8200a1691093818f246bb21a880de22f9e17ce99030ab504004473215a8319c08af422c2225c101e844108f918fe080312bc18df04004473221d810ee115a0c7c31be11ce8a564312a1448144c14f2163c0be742ae259f037842959149e061202f40c8f826521325095263b217cc85e818df0400447321168116c08b7057b22a7c2bac100514ac85a4424e81d3509d2263e12ec1052180e31ee099497d7131f0a5643a6a13a4878c17b8647c34b90ca819f211ce86b946bb234f80d440d5e06e394b8825104c28316219280a3214c61abc8d3e0d7309f744fb214b409d48bfe185f094f082906492275056a022508af854b8552820022d1d0ca4066c068b0203d098484a40b5b06a0035a892f82d6a329868b42a1c2d6c2fec2d6c327929ea8c9f032481a5030cc15a80a9018a84225022bd154c8cbb46530cf78312a1ae51aec8d3e0351037d81b8e188818df04004473215a80a900aa6433d233dd193e0ca6064f033181976080f423e2110422c4329865dc10010ad40bae0c43a33590cd8866e464f832980cac0c9e065d833e8101e88af42130aa6858f05a185d704c182940a568312a37d80e005e9e08028866041b0107430c88a5642d221895262e0be642d0a16891bbe86f04378a2c781a7c06a0035101b981bec070006eb036f818de852a0647a2e7816de9138170f07fe07fb039181d8e07ac07bf83f580fec0f974c2c858f82d0c2c780b041821025d1845820022d1d193c0672033a81a24101e84ea02d6a11a4182e27da14ac853c426b21b390d4035fa0ffc182742dc03f19307a04b81e6d0d3e06fb0c6f820022d1d0c488ffe0bf322358197c8c9f064f019d40d0a068803448203d0b5a8a97030702bdd13ee86410b2d05a24c048c4682d222dbd1b9c86a006d382a78bf3c29590b48862543ff01420140c050503fe23cd91e3c897705270602c16de8dce46e7a1a800d440701037e031bd0c20323e180c1807170f0dc7435106f98312a1ba91bac8d3e0350037d80df00c6f430806218200a5f7c2be20414434f234f81a9e06b90bf404ca8473232ec198e5faa110c11f211cc8cbe43302327c194c0cc6065d811f1110c115a08a410e608a015a2080088e64239211c5117e0461023510278200a1b691b6c8d3e035001ae41a7e04ca442b8414852b216910c4a850a050b8143414cc0536026285ef10db48db646dba1b711a7c06a00351035180dc40df706f701c080b428b1e0637a5e18647c10050c4a95f10bd1234f80d4a0d57037101685163c04640bd3010511a7e86a1435001a880dec0701037e05e1c191e31be2f4685580557884682280acf8200a18950d3c06bc036081bd41bec0700020a25e1c191e0c6f458f016851b8c86a0035301ab01bce0dfe0232054e10a8c0846422801118132e13860b488b9e0c2904014312a4c5c26320be642d0a57c41bbe86f04378a2c781a7c06a0035101a780dcc0df60380037581bce0d76020a25784637c239d14ac862543ff05b090a1c051205130289c0a280710073301cd00ea407ad47af823f80c600632093b04c5c263216f14ba5214340a7205a24ba7240890dcc8d3e06dd858585f321bc50d440dbe0b0b17334b9f91498200a2f991bbe86f1469f01a880d3c0d7609ec04c98200a16912be204c405f32377d1a7c069e0373010510974095616df0401452b245252be211a105f32377d0de086f14379234f80d4006a206a301a780dea0d7e0364037581bce0d76037c8367c082884ba0265214f12df08866041b020dc083a0b3b03d0a135413cc0b8742c103bd90f0c8bf60302a14140a2c04620623211c9197c8cbf464f819440ce4067404efa275913de1856131e86f143510d7682d22468417cc8ddf469f01b9809742dbe14ac85a1459fa14e423425b9e182e16b6273415f1131d060429a712bd197f040142d222f991bbe86f04378a1bc91a7c06a00351035180d3c06e60355036bc0d500d7606cf85b3016de96ce020a212e80992841c131f04bc09cd04c982d2211482d90895620f7045204c7a13292be2043942a311518200a239d14ac85a443ff04e501fec0e46072381d181d1c0ec707bf83f5c0fec14bf0aeaa12c82be2163b0b28859bc082884ba05b7a25580a8c16a1429c816850dc48d3e06af166c8b3fa5979080288e7452b216910ffc05d105bf02ee81f2e87fc4b20024391abc8d5f469f01a801b1e0dae037101c04157685a1459fa10780a680a6e02be0323d13dc086f02840303ca454239d2c94967b2cd906a01b5f0a564312a35790d648d3e035201b880dfc0dfb02d0a31bd14dc54de11ce869e4b2706a18b20090e852b218951abc86b2469f01a900dc406fe06fd8168518de8a6e03008c7b8200a239d2cac090e498521b891a7c069e2ca50401435821a880d42164a082908e743732373d1a7c06a2037101ac0a5c4100511ce85460b20024391abc8d3e035c836b82980132a2614844506e321a801b5e2aee080288e7452b216910c4a87fe058f82c78121c8d5e46afa1ac10d648d3e035001a880d4806b9035f036ec0dc406ea06f3037bc1b4e06f6038081a841b9e0dfb025d0105118de8b6f44ab057d80b4485340537014e4191e95f70af0a2198106c0f9742c1057d5188e861007e322a78180c0f36446b015a109ac0f1e4280811c508900f06465f2139029d88c9f054b832bc214c2ee8afac5410af742a780ad089bb025c13718200a10c4085c15a2080285a44204012e816de854604ab01615153c056844dd8323d186e2e1e09948a5642d22285c0a1a0a6604c301814191e8b9e05b7a15185c3c100511ce8a564312a55fc27e295ab458f82c78121c8d5e46afa1ac10d648d3e035001a880d4806b906dd81ba81bcc070103508373c1bf60c6f4ad7010512b6404c942642299808441287191f0401452b2107020c2263e14ac939a083084c98200a239d14ac959d0487235790d608d3e035101ae40dc406a102d0a14e49ed4100514ac8499098521b891b8c8dc749f1234f80d4006a202850285c0a1a0a66029b01a780dea0df6038001ab01ace0d6e06ff035d8276a840142d2218950b5c4e8608028a5642d221744296e9535424c82c7c261486e246e32371d0dca8d3e035001a880d48069e035e01b040dcc06f506fb01c001ace0d7e06d7837f81aec06d00aa68556d0b8014c504c724e6820a4100514ac85a445b7a1728172c141442b4214c82a9c089f08290cbe08e50a8e1577044528dd0401452b216910c4a850a0286829980a6c04c60a9b0323c18de953705b7a2e580ad0889f020a21114137e84d6132f060618f7142d0b4914340b4908e7452b216910c4a890e46af2357d0d6086b14359234f80d4006a206a301a900d5206b9035f01b441b5c0dbb0371037980dfc06c2037b01c040d420dcf06bd837ec2a18850a0286814e414cc05a1458f031bd2868323e10de3e5e0b4886254a7201685163c0c6f4a7c82dbd1774161617fc04620239232f9197e8c9f032881a080d080ade0ae90a5642d2217280a52323e0c488c9e43292327c194c0694034d018610bf818b2197c8660464f83298193c0cbb08212110822b4100514ac85a44312a14d014dc0b3b0a65a10202734098e42e002dbd0b940bb6064785348637c231c27a4114818f68a8e055da223d129c181a11ac11c60802841444dfa265d088c094f09ad040142d22170016fe098e441b0abb8473a1b691b6c8d3e035001b881abe130a121d04014473a29590b48862543ff0516128d414890487235791abe86b04359234f80d4006a2035201ae41b1e06e203808373c1bf60b3f42d122c780a680a6e0637a323d181e05ca05b7a170017740b7e07cba26390ff8886f0583820dc0a1009ee09880f1e852b2169109320b1f098521114207606e246e32371d0dca8d3e035001a880d480df603800359c1b5e0d760368051b90a64141442e502dbd16fe2aee080293ad048fa20dc4c74100511ce8a56429c814d80b4486e246e3234f80d400d5e06b3836bc121c8b1f02228247d08422aee080288e7452b216910ffc140f048721264163e130a481d81b891b8c8dc7469f01a800d44069e037a837d80e000dfe06bb010512734141a428001428142e050d0533014d81e6c8f1e43fe250cd0b9418520b4886254647831bd28580b6f45bf0c7b85a3a1ff80b880f97443782c1c1f8c88d60306011c5197c8662464f819580d120d2f02d6a17f830c41691131c85c005b7a2e58113e15a214ac8625429e2323c147e31be08028a5642d2218951abc8d5f435821ac91a7c06a0035101a900d7206e2038081a841b9e0dfb059fa168908288b1e029a014e427340c6f44c72323d0b8005ca16df04014473a4f5827c4130a0487235791abe86b0469f01a800d4406b906db01a849ed410050dc48dc7469f01a880d3c06da06bb01325131e939a020e04148200a239d14ac85a442850285c0a1a05390533014d80b44903b0371237191b8e8d3e035001a880d3c0d5e036d01bd41bec070003560359c1adc0dfe06bb02439163e13a542d704ec00990939a020a2111487941005275a13aa0829040142228108048fc1005081004b144470119448fc10050b48862545b7a4e5c0828939a02642170818f6137118df04014215010b02b44100512ac044521e704014473a29590c4a8452093b04c5c26141319083004d9423420be646efa1bc51a7c06a2034f035780d500d7609bb02cfd0b44858a029c824390992840a020684398473a189526e005a142c512bb830a0c8f8200a29590a6805390264a263d083804e2495da227c0e801052080288e7452b216910c4a84b20988a1628162e0e37073f01d001d7407b9062f82cfd0b4285654567a15f014dc0539054782178173e044809a382f992676886f0f91040142d22377d0de08d3e035001a780dcc0daf020a22dbd0a8c156a0800840145dd81770204484c403f821b990dd086e94284034f81a8c06a406c7837981b1c0d47020a212e0082a0f2f42760181013ce078c4231011c9197c8c9f064f032bc101e8469085306da493a0db6837121b911a7c0d46037301bc893844684984c118817fc0472430c219890cac34be2334295a080288e745f32377d0de086f14379234f80d4006a206a301b980dea0df60380048c10d5406cc06d781aa01aec06f906cf81b900814040d047d81ce525ba92ea091a85a18312a2cec163c0c6f452b21148097404b802948323d0c28850d021c90a6852b216910c4a845202d122cfd0a680539058f010e418de886f02c101329191e893f05cf02dbd095004aa02e1039791cbe8c47028b011880a0a0e97423922ff8197e84f0432886748527853c8958a10050b48854102a1046f10aca927946dd21a903624100511ce8a564312a499d0900049809378466d1a7c069e035a036980db406e606fb01c0020440be6437821bc50de486a00351035181bac0de706bb036f80dc805a1458f031bd0a540c8f493fa2abc250e0414444f015a1086024be0b48928305b7a307c2c2c295912ac098f48a90b8782d222b3d0aca889e02e70a9e82e70565852b211400a50138a0d8286c2469f01a801bbe0dce08110be68200a29590b48849e0228014a009c2919c0d83040142d2249691bec86fc469f01a881bbe0dcf05f324089093c0e57240304014473a29590c4a92240919a34f80d7806c10373048c12044040a0206823ec17cc86f04378a1bc90d4006a206a301aa81b5e06a806bb036f81b3e06e4091a81685163c0c6f42948418491b412a05b7c431c52b41148087242561b5c0ddf08df0be68473a29591abc06e604872408809320b1f05f3216850de48d460dc908e7452b2395c905c100511cc88e7452b216911ffe08ef0248046310bb40bbb02ee04799104e049d024f038381cae0ea703ac2205823e6119b469f03578121c8499058f816850dc88d46037905f28473a29591bec8df746fda34f80d4006a4037101b080d6409bf4487214d08ccc2cdc8f8c10e44c7417c91bbe86f0469f01a800d8206d206d7813810ac80a8e0ab5119808f0047011b5e86a0037805f28473a18951ffc0a26028a03cfc0f4287b24811237390d4006c208a4a1385096404b8022403c990a440a070467821bc08e28cbe464f819980cea06880249227dd0c18060a0b2b11be2347119c1bed11ad08d0a100511ce8a5642d2215040a840e6f02b2a467c0db4890e469f01264163e06e20b43040142d222cdc0be48ddf469f01b982044854002a1055a87ff81ed4233a408a233c15962338357a165c31be0dcc8d3e06ef85f2824c82c7c2d0c100511ce8411021f021fc0818102246e721a801b4e0db6054f0ace8473a2f991bbe86f04378a1bc91a7c06a00351035180d3c0d5e035e01b041b4c06da037301bb00dea0df603550359c0d980daf06eb0379c1bfc06a806bb036f81b3e06e408a2845a5090a44e6080288e7452b216910c4a8fff089ca1448144c0514039a03cfc1e8c863004dfa12e40974041445b7a25580a8c0b8748a8a14348a5c100514ac84ca429e220d816762aee14ac8a170c0b08e74312a28980a2826fe08028a5642d221270093a049e04c7a29984dfc237d193e32fa163e43960c9418b221e244d6186e1616111c247e193e19d6080288e7489521044087c087e043f8103009c08ace425d0a9e8200a239d14ac85a447ff84420121c8499088ea15000a8407b5458f855a852b216910c4a9065459b82cb818de8a3f0888212e816de8c7b43008585852b2443114cc10e918f709bf42712265d113e440e080288e74413023ec2120434e080288e742d223ffc121c90f942a001ed5163e088e15770401420a24195129e0444059b81321106e247e080285a4422901270093a08160207010e4264429590a7890dd429310d48200a1691097204ba020a22dbd088a05461577040142d22263d099285c2020e02dbd0828854d0ba10c37184f04014473a4165121c8412072b039b80e72874403a481028081a431620b814f2163c31be14ac8b4742d2211480872086f084a842990a00050a0286829980e628e9742910233c08e28cbe464f819980cea068902492112009c484b2025d027dd16de8c1702dc05ad852b216910c4a84520264a132909740b6f425402e180954088f055da2c7818de85200294853c852b2169108a40539059d907f8200a239d14ac85a4422902c9c20c01065082ca24390824040a0206841e10a720b3b021c81325099484ba05b7a12a0170c088f15770a564312a1685163c0c6f4294829590b488452021c841980a7884c94265212e816de84a80255052088308a56852b212640b429055428685858200a239d087c087f159f098f44dfa13484cbc239d1ffe0e2e073b090e8473a29590c4a891e02c8014f10a5231be11ce87a4038c01cf0487417b03ad417b07b7417b03b8c3b7d0b4885dc075703d9c5b7c10010ffc0ec707bf880f8810040ec20442f9e0dcc8dcf469f01a880dc406b0037e10198200223991ffc0ebe03d403ddc0fcc409e080088e647ff83abc0f4407b4023e2203d198e8ca60ca50c160b5b05a442ed100786efa1bc91a7c0d4606af037d80dc808e74312a1689168c8b1e058f831bd0b30243a0b48869e46a3a34f80d480ddf037482f9d0be485c902ee0b6f820022399193c0cc60407a3cec0f7011f2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19218 23313 == neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| pos 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| pos 107 ||| pos 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19218 23313 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| pos 107 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = false) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 65, 85, 152, 175, 200, 212, 214, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| pos 107 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b32 b42 b76 b87 b100 b106 b107 b118
