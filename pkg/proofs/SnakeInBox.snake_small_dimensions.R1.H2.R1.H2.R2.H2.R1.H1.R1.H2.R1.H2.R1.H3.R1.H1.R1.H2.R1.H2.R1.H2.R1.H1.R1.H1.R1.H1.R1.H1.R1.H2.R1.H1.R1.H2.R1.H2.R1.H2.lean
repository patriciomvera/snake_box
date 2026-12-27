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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 4496351235)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))))) (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 26939175854089)))) (.fork (.fork (leaf 44533509398543) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291364786691915910) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 101716168335497)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 33538124849165) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 91277957943850287122169870)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460773)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 97926681079912863791333380)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (leaf 127007486173319)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 113813212455051)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439695047) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 132506252353741) (.fork (leaf 102158438020456222074355730) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (leaf 105785658228184424664186958)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212065) (.fork (leaf 123710025179297) (leaf 123709890961569))) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 132507192074449) (leaf 149916247450678124873580752)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4292907) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4227397)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4211023) (leaf 4260175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4227409)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317)))) (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 16308863020)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 131953475846196) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 117661435084876)))))) (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 131955086458956) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 14362042454) (leaf 14698594390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff1bb8c59144ee309451db8c7f3c56e30c2f19b8c29bc46e328811eb8c5cec5ae3082b1ab8c286c4ae332511cb8c30e452e30a6918b8c23a442e308911f38c593c5ce30a251b38c78144ce31f311d38c7d8454e30c711938c5f4c44e31f931e38c2ccc58e30d731a38c222c48e30a491c38c7be450e309831838c2a0c1a99207197d88e2c27f6327310b7d4bec66d6237b1985889ec618023bb18f388aec62d4a33b1849688ec6182a3db1850a8b6c63ece35b1869a896c67e6239b1856d8a6c62e1231b18be5886c619923eb18fc68bac614760c2c9b58c30044d63092d1d58c7b3455630a7d1958c7eec456317cb1e58c2cec596328811a58c205449630a15056a4e2c63ffe28b186b78c2c66e6228809058cbcc41a693f31939885eaa5e63174d0fb14dcc6167627318be58ecc63f760a7c9598c332466631f8d061648cc618023d318f388b4c61882353185f0894c63fc2393184c08a4c6510231318b9d884c610563e318f2d8b8c62db636318bca85cd24c631e711d18c59f454631fbb1918c21ec44630c7b1e18c29ec586317cb1a18c20ac48630a2b1c18c58ac50630bcb1818c5eac406309eb1fe8c306c5fa3165b1be8c2b6c4fa30b3b1de8c26ec57a30d7b19e8c5bec47a30aab1ee8c79ac5ba3099b1ae8c7d6c4ba316bb1ce8c79ec53a317fb18e8c22ac43a316eb1f68c5f6c5da31f9b1b68c24ec4da334511d68ccb4455a30d0919c84cb46180222d18f388f3462d4a2cd184968d3461a4624d18fff8e346672228d185228c3462c8a20d184a28fd4612ce2f518fe78dd462c5e275184318ed463fb22b5186748cd4615d2235184a08f5463eda2d518b548d546162a25518f0e8e54662a2295186c28e94262a30c0110a8c5a947ca30a991728c27946ca316c11328c77343ba93a518b528a9463d0a0d029928c79c444a30d231e28c591458a309450fec4d146180224518b528e146125a285184e48c1461b92205185e48fe463e322f918b3287f626f231fb113c8c7e4c2fa53b918fc68d38257230a9304d14ce4663c2359091c8c7b0c1a193d918b8887e225b231f9306b94d646180225918f388e6465522299186208c64617c221918bf08fa463fc22e9184c08da46107226918b9a8ea4615d217949548c300465231e711148c5a947923092d1648c7ffc692322111248c5c2471230cc91448cdc44612308151048c28547e230d6f1788c7e3415a937118b5289c46125a3b1186918ac46698233118f6688c462e9a3d118fb18b4463f8a351190888944615d239118fb68a4463bc63111860183432422316a51f08c98445c2316651b08ccb843bc526118fec8e84614722a118f4c8c8463f2238109108c300478231e711608c590468231df11208c848472c1381186008a0463ce230118496880463ffe3fe18b848bf8667c237e1840a89f861ade3be18fc68af862e221dd499f0c300447c309411ef0cd3045bc31f291af0c24444bc31ecd1cf0c226453c31ec10fc44c786180221e184968fb8614a22ee184e48db861b9226e18b408eb8617022ae186708226265c316a51170c279479c337611670c2c944ac134e1860089386125a38e186748a38615d230e184a0883863eda3f6186888bd86162a1dd49bb0c30044ec3092d1db0c7c6456c30c9919b0c287446c309c11eb0c7db45ac309411ab0c365410b925618f618790a72c30c0114b0c79c462c3334110b0c5c247cc30a411730c5a9c6cc317671330c339c74c309171530c325c64c30a811130c360468c13c6193a08279258c3178d0fb14d1862d4a24618f168e186125a286185288c18619c220618fb08fe866a422fa196508de86100a27a185428ee861b0a2ba18b328ce8618ce23a18f4b8f686144a2da18f988d68618e225a18be98e6863f2629a185998c6861ae621a186458fa8614922ea184488da86147226a185348ea8615d22aa18f7c8ca863eda22a18f418f28611da0dac9650c5a946943092d1250c348c71430a511450c326461430a991050c2ba47e431f6d1790c22a46e43161d1390c2aa476431f111590c77546643178d1190c7d8c7a4308251690c329413c935218b5289486125a392185288a48619ca31218ee68ff0242430c011f10c79c45c4316a51b10c24b44c430a511d10c7934544320c11910cd304444333411e10c5c2458430a411a10c2a0448430d811c10c8f0450430ce51810c773440430ce11fe0c32645f830a991be0c2ba44f831f6d1de0c22a45783161d19e0c7c443ba923c18b528f7061a462dc186168d7062f1a25c18fb18e706194a29c18b528c706125a21c185288fb0619c22ec196608db0613ca26c1864c8eb0615322ac185748cb063eda22c184548f306155208249660cc3042d4934c18b5289306199238c186168a3066a8230c186c28343241830c011fa0c79c45e830be11ba0c7f843e6927418f8c8ed063fb22b41852c87a6266831e7111a0c7ffc7a83174716a0c5b9c2e1135418f38895062d4a394186918a5062f12314184268850613ca3e41865287d8a5c831e711b20c24bc4c8308c71d20c279c2e112a4184de82b5a648309bd0bb748906137a0c769e20c7edc5883092d1a20c2774488317571c20c79bc3ed9284184008c10617fe20418f1b8fe063fde1f0097c0c82046f033b8113c0ca2043cf93b81859d8ae063e7633818be588e0614563d81851d8b60610d6358184fd8cc024b0308011cc0c59c4530317ff18c0c5f5c430308af1f40c7bbc5d030b3f1e404da06100226818b388ea063ffe2a818fab8ca06145e228184b78f20613e22c818f808d2063c6624818b298294a7103168306d64a206125a3081856e8f00241031fbb1f80c29ec5e0317cb1b80c58ac4e0317ab1d80c5bec5603093b1980c79c446030d231e80c28b45a03162d1a80c5e344a031f8d1c80c7d8c520308cd0b844c406125a210185e58f8063c562e018be58d806125626018fdd8e80619762a018f3e8c80614fa2201864e8f00613ba1f6c9600c2004680316711200c5e4c700316331400c7c0460031dcf1000c23bc13e1) (ReplayFast.packedGroup 6 0x17cb163cc20ac68f30a2b123cc2f2c70f317ab143cc2b6c60f30d7b103cc5bec7f73080717dcc26ac6f731e6b13dcc5dac777317fb15dcc5bac6773170911dcc7e347b7334b916dcc2eb46b7321b912dcc226473732b3914dcc250463730d1114f0486e618023eb99b5c8bae6557209409b5cc30044d730d111d5cc20843f112ab986008cae6110222b986348f2e62e222cb9869887e2269730c01125cc24b471730d23145cc7db461733d39105cc25047e732b39179cc22646e730a1d139cc778c767331d90fb14ace618023339855088ce6134208b49e9cc30045a7316a91a9cc344473c1253986008e4e63ce229398b528c4e61a46213985288f8e65b922e399e8c8d8e654322639998c8e8e641822a399a6c8c8e6616222398b3e8f0e63f762c39863d8d0e62f96243985158e0e6179628398bd58c0e6115620398b758ff665bb22fd98fe68df66145a27d985468ef6619ca2bd98b848cf66193223d985408f7661b020ce096ecc79c46bb30d2312ecc876473b30c2d14ecc2a34775131d984a187c4a43b30c011f6cc5a945db309651b6cc33944db30c991d6cc7c6455b309c1196cc28e445b33ba91e6cc7e4459b3081704a04d366180224d98f388e3662d4a28d984968c3661a4620d985348fd6662322f5985468dd663d1a27598f638ed662fce2b59840b8cd662bae235986778f5663f462d598fe68d566185a2559869a8e5663e6a295984fa8c5662eca215986728f9663e2a2e598bd08d9663f3a265984488e96678b22a598b3e8c966773222598fb08227a78b30c01162cc24b468b31fbb122cc21ec70b317cb142cc20ac60b30bcb102cc2cec7f331f5b17ccc25046f331f6d13ccc2c5415a93b9984008ae66180233998eee88e6613ba3d9994408b66612323599843f8966616763999845d8a666197631998442886662f963e998b158ba66125636998f8d89a662cf63a998b8d8aa663c56329984a088a6611d23c9986a08b2663e9e349984dc89266120638998f3c8a266131e309985188826614e23f198be98bc663f2637198bc989c663ea63b198f808ac6619620ca0998cc2b6c463325c90b6d4f46614762d19849d8d4662f9625198b158e46616762919853d88722623330b1190c4846614623e198bfe8b86614e2361984618986614663a1985a987d2a54332b310b524c866180222198f388f0662cfa2c198fdd8d06610f62419863d8e06614f628198be58c0661056201985158ffa62c562fe9859d8dfa61af627e98b7d8efa6100e2be990c48cfa6155623e984cd8f7a63eb62de984558d7a62dd625e9867d8e7a63f3629e9849d8c7a6150221e986c08fba63be22ee986738dba66ed226e995748eba66b120c2c9574c348c65d31dcd1174c5e3479d31f631674c5a9469d30a511274c2ba471d308e91474c329461d31f131074c250c7ed30d8517b4c3384594137698b5289da6125a3b6986918ada614a23369851688da63f9a3d6984b28b5a619ca35698bc6895a619c239698fb18a5a63ec231698506885a615323e698f898b9a63f9236698bce899a63eda3a6984548a9a615523269850e889a62f4e3c698fd38b1a63c46346985a2891a61462386986828a1a63d2e30698538881a62ffa3fa98fe98bea610f237a98629825ca4f531f2504f24eea663522ba986008cea6125a23a9860a8f6a6142a2da993d88d6a61a6a25a999e48e6a62bb629a984958246a63530c0110d4c79c47d5316a51754c348c6d533cc91354c2024755308c91554cfb2465533b311154c5f2c79530bcb1654c25ac6953165b1254c2b6c71530b3b1454c5bec615308071054ca2047e53167d1794c21ec6e530c7b1394c29ec7653082b1594c28ac6653162b1194c5aec7a531e7b1694c5bac6a5317db1294c24ec72530c2d1494c5e3462531f631094c2a947c531f131714cff246c531f551314cf0a4745309411514c5e44645308b51114c21843e913c2984968b0a6705234298fb6890a63f060d0c9c14c5a94505316a91814c7c64405329510f0e4ff26125a2fc98f9a8df261a6a27c98bc88ef26173a179495e4c2e741a6933c98b5288f2610a23dc98452828e25b930c1b1ae4c286c4b9317cb1ce4c20ac53931fbb18e4c5cec439328810b3e4fb2618022ec98b528db26125a26c985e48eb2610a22ac984528cb26187222c993988306a79930c011664c24b469932b491264c5bec719309fb1464c5f2c61930a2b1064c7eec7e931f3b17a4c59f46e93288113a4c2f2476931ea718044ad26180233498f3888d262d4a3d4986918b526491235499cc4895262f96394984f58a52618363149859d8852643123e4994408b9261502364986c0899263be23a498b3e8a92610f63249863d8892614f63c4984158b126145634498b1589126155638498fad8a126115630498b75881262fb63f898fcd8be26127637899ac489e26185a3b898bc68ae263ec63389865288e2661822d889ec4c22a43ed92d899e3085a926b130a5112c4c33846a4139898bad8a6263f76318997d8859f243131e711f44c5a945d1317ab1b44c2cec4d1317091d44ca20455130cc91944c7e344513167d1e44c30b459130a7b1a44c58ac127524898f388e2262d4a28898f538e82261130c011044c59c47e131e711784c5a946e13092d1384c7ffc76131f711584c2124661326311184c2b747a131ddd1684c27746a132cf11284c790472130dc91484c2f24621317071084c7a9c7c131e571704c235c6c1316811304ce7c474133b311504c5f2c641317ab1104c5c2478130cc91604c7e3468130c2d1204c24ec7013162b1404c29ec14f930098f38880262d4a3ff18b7d8bfc63df637f18efd89fc62f963bf184158afc6125633f1851d88fc614363df185358b7c63fb235f18b84897c612ca33309cf8c7b3463e129f1867085c6263e30a7d10f8c7eec7de3087b1778c5f2c6de3082b1378c306c75e30a5b1578c7d6c65e308391178c24d479e31715056a4b3c6466234f19078893c640e238f18fad8a3c6105630f1843d829f241e31e711fb8c348c5ee3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c290f894a6d6180231b58b52886d613823eb5986087c625d6b16a51b5acace44d6b30c1064c4ead618022ab58f388cad62d4a22b59b9a8f2d62e122cb58bd58d2d610d624b58be58e2d6145628b586758c2d6147620b586158fcd6185a2f3586728ade26e6b0c01139ac5a94766b0cc9159aca864666b0a3b119ac58ec7a6b1e3b169aca3e46a6b17cb129ac20ac726b0a2b149ac2a14626b1e85109ac36147c6b1665171ac2d946c6b0bcb131ac35ec746b16fb151ac201c646b09ab111ac79ac786b176b161ac5fec686b16eb121acd6e4706b0c01141ac24b4606b0d23101ac2eb461713fd586008bf562d4a37d5849689f5618ba3bd59ed28af566b2a33d5866488f563f1a3dd5950c8b756147635d58b1d897563c7639d5869d8a7562f9631d584158875614563ed584958bb56179636d584f589b5618363ad5859d8ab561af632d58b7d88b56100e3cd58f358b3562fd634d58fad893562ff638d58b758a35610b630d59b2a8835676aa3f55840e8bd5668ca37558b8c89d56567209409daac300456ab16a519aac24b446ab1f6d1eaac2a745aab169d1aaac94144aab08b51caac299452ab2e5518aac7e44128121558be9829c27cab17150eea4b9561a222ec49b2ac30044cab16a51d2ac24b454ab0d23192ac2a1444ab0d851e2ac599458ab0b651a2ac2c6448ab2d951c2ac7c4c50ab1f63182acf65440ab1f6d1fcac5a745f2b08b51bcac7e444f2b09411dcac3444572b1fd919cac2d643d31239585818778a7b2b368504964b6564b0a092c9acac79c44b2b16a51ccac24b4532b0d2318cac5c24432b17ab1f4ac7eac5d2b086b1b4ac31ac4d2b0a6b1d4ac5f2c552b082b194ac28ac452b162b1e4ac24ac592b0cab1a4ac33ac492b0beb1c4ac316c512b175b184ac776c412b0a3b1f8ac59ec5e2b0bfb1b8ac286c4e2b0b7b1d8ac301c562b0c2b198ac7cec462b1deb1e8ac77ec5a2b26151a8ac2a144a2b0d851c8ac3394522b1665188ac30b4422b178d1f0ac7d8c5c2b25850f894d8563ec21e9e930ac24b4742b0d23150ac9394642b0c2d110ac5e34782b1f63160accf94682b1f6d120ac57741a1938158bfe8a056146230158538880562fa63fe58fe98bf963f2637e5862989f9614163be584858af962f6a097499f2c5a9447cb092d1ef2c2a745bcb0ca50f894d796124625e58bc98e79614a629e58fc98c7962ca621e584a58fb9615962ee584618db9613fa09a29372c5f4c75cb08331572c7e4c65cb16531172c5e4c79cb1dd31672ca10469cb0a1105a849396180238e58b528a396125a30e586918839612ca3f658bb28bd963b9a37659d3289d9611023b65959c8ad962e323365840e88d963eda3d65854e8b5962dba35658f898959652ca1f629cb2c78c412f1296585288c5963bc621658b8a8f9963baa2e658f888d9962e520b029332c5ac418e13a6586008a996128232658fec889963d323c6585888b1963e520b589a32c300448cb092d1c32c207450cb1fed1832c5c6440cb16c10eea4fe963ce22fa5856d8de962db627a58be58ee9610562ba5851d8ce963f5623a5950c85c227b4b0c0116d2c79c46b4b16a512d2c24b4734b0d2314d2c2ffc634b234510d2cab147d4b32251752c5c246d4b17ab1352c7eac754b086b1552c29ac654b17cb1152c20ac794b0a2b1652c24ac694b0ceb1252c7c6c714b0a3b1452c301c614b1f3b1052c77ec7e4b1fcd1792c28b46e4b178d1392c2594764b17651592c7d8c664b1f131192c7c0c7a4b0a9d1692c7db46a4b081d1292c5774724b17ed1492c7a7c624b17191092c27fc7c4b1f611712c78346c4b1ec11312c2214744b17791512c84642f1d32258b5288896125a3c2586648b0963f1a3425950c890961a2238259dc08a096147630258b1d880963c763fc5869d8bf162f9637c5841589f1614563bc584958af162df633c5840388f163cd63dc58fad8b7162dd635c5842d897165d8a39c585328a7164a0a31c5854e887163eda3ec58ff6877525d8b0c011b62cdae44d8b1f891d62c7b042e312ac586008cb163ce222c58b528f31619ca2cc585b28d316145a24c5851d8e3162c7628c58be58c316105620c58bd58fd163cd62f458fad8dd162e1227458fc68ed161a222b458fc48cd1618421dd491a2c30047a8b1e7116a2c5a946a8b092d12a2c2ffc728b3e0514a2c5c24628b0cc910a2c7e347c8b2a191722cee046c8b0a3b1322c58ec748b1e3b1522c5f2c648b082b1122c28ac788b0bcb1622c35ec688b16fb1222c201c708b17fb1422c5bac608b09411022cace47f0b2b0517c2c20146f0b0a8513c2c7a14770b0d8515c2c5994670b0b6511c2c5b3c7b0b178f16c2c27fc6b0b398512c2c2a741285398584968a6161a4631858f89886163ec63e8593428ba163eda36858bf68778a4d0b1e2d1d42c2ffc550b091d1942c7a7c450b1f611e42c7834590b163f1a42c5ac4490b09831c42c31c4510b17d31842c28cc410b1f931f82c2d4c5e0b0c8b1b82c7d2c4e0b0dad1d82c2ff411852b0584968cc162e322305840e8f4163eda2d058b4e8d4163f2208b49282c5a94720b0d231482c2794620b1f131082c7f143ec53e0586008b8162d4a36058496898161a463a058bd58a8163f56320584358881614d63c058be58b016105634058515890161256380586758a0161476300586038801618563ff98f9d8bfe63bf637f98fe689fe6145a3bf984a08afe62f1a33f984b288fe619ca3df9959c8b7e63ec635f98b8c897e63e2639f9840e8a7e6153a1f6c98fcc300443f31e711f7ccb5e45df328f91b7cca8644df317091d7cc5eac55f31fab197cc21ac45f317cb1e7cc20ac59f30a2b1a7cc33ac49f316db1c7cc30ac56f128f986008c3e6147620f98f1d8fde62f962f7985158dde617962779856d8ede62dd62b79864c8cde63e322379959c8f5e61382094096bcc30046af31e7112bcc5a9472f3092d14bcc2a1462f31e8510bcc36147cf30ce5173cc59946cf30b65133cc28b474f33b81153cc28ec64f3163b113cc78ec78f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb179ec306c6e7b0d7b139ec5bec767b0807159ec2504667b3c3d119ec7c4c7a7b1f63169ec5e346a7b0c2d129ec58ec727b082b149ec2cac627b09ab109ec79ec7c7b17fb171ec24c46c7b2395131ec2c54747b1621151ec2144647b0b11111ec7a6418713c3d84968b0f62f3a09429a1ec3004487b0d231c1ecf464507b3319181ec59f4407b0c2d1feecc7d45fbb1fbb1beec21ec4fbb0c7b1deec5e3457bb17cb19eec20ac47bb0a2b1eeec2f2c5bbb0b3b1aeec5bec4bbb08071ceec5aec53bb1e7b18eec5bac43bb09411f6ecc3d43ec52edd8f388db762d4a26dd86918eb7617fe2add94368cb76170a22dd85228f3762c8a2cdd8f228d376128a24dd84238e3762cce28dd84b38c37614ae20dd86d78fd763f5e2f5d8bf88dd7610c6275d85318ed765b922b5d9e8c8cd766632235d98f68f57654ba2d5d86c28d57619ca255d85168e5765cba295d94408c5761676215d8be58f9763bb60d0c972ec59f46cbb0c7b132ec28ac74bb17db06864a976733a325d9fce8c94244bb0c011e2ec59f458bb1fbb1a2ec31ec48bb17cb1c2ec28ac50bb0bcb182ec5bac40bb2379064c4fe7618022f9d84968de7663ea279d848c8ee762cfa2b9d8fdd8ce762f96239d85e58f67616762d9d84a08d67615d2259d8b5487db2733b0c0114cec5a94633b325110cecc7d47d3b30b1174ec59f46d3b1fbb134ec21ec753b0c7b154ec29ec653b17cb114ec20ac793b0a2b164ec58ac693b0bcb124ec35ec713b17eb144ec226c613b16bb104ec79ec7e3b16eb178ec33ec6e3b1f9b138ec2504763b0ae9158ec2a64663b09e5118ec8fb47a3b1661168ec5b046a3b1ec1128ec3704723b1dcd148ec30bc623b0d59108ec59e47c3b1e1d170ec28346c3b16f7130ec2c3c743b16fd150ec340c643b0d05110ec2d14783b0a31160ec588c683b0a71120ec5f4c703b1fd3140ec7e4c603b0c53100ec29cc7fdb097317f6c7ee46fdb16b913f6c7de41a853bed8f8c8afb618f633ed851585baa47db092d1ef6cc2c45bdb167d1af6c7eec4bdb17cb1cf6c2cec53db0ae90fb64c7b62d4a21ed86168fbb63f9a2eed86728dbb661623cec9376c7a0c1b593aed959c8abb663ea17189976c240c72c922ed9bd487f4a79db0c011676c24b469db167d1276c7eec71db087b1476c31ec61db0a7b1076c5f2c7edb082b17b6c28ac6edb162b13b6c2f2c76db0b3b15b6c2aac66db1f5b11b6c22ac7adb16eb16b6c7e6c6adb266d12b6c7db472db2e6d14b6c250462db0ae910b6c32647cdb09c10f8c4b9b613d2366d959c832624cdb092d1d36c294454db226d1936c5aa47781226d85288f1b63e322c6d854c8d1b663ea246d86708e1b6162a31509436c300460db1e711036c5a947f5b092d17d6c2ffc6f5b253913d6c5bfc775b162715d6c789c675b0b1711d6c5c5c7b5b1e3716d6c7fbc6b5b1ebf12d6c2dfc735b3fa514d6cd5d4635b0a6910d6cc7d47d5b3b8d1756cc5346d5b3ecd1356c2504755b0ae91556c7db4655b16a91156c2c54795b30ad1656c3394695b0c2d1256c28ec715b17cb1456c5eac4d9930ad9fe6882b65e9a3f2d86008bcb63ce2372d8b5289cb6125a3b2d85ff8acb618ba332d8bf688cb62bba3d2d8f4f8b4b613fe352d9026894b62e12392d8bd58a4b63f56312d8be5884b610563e2d8f8d8b8b62eb6362d851d898b6180e3a2d8eea8a8b6185a322d8fe6888b617823c2d84b28b0b62eca342d84fa890b63e26382d8bbc8a0b63ec2302d8442880b63e062a249fe6c79c45f9b2a4d1be6cef344d9927cd841587d6a779b16a515e6c348c679b17ab11e6c29ac7b9b17cb16e6c24ac6b9b0a3b12e6c2fec739b1dfb14e6c30b4639b1f6310e6c5d947b293ecd8f388bb36179636cd9726830aa4d9b204d0b844eb362d4a2acd86918cb362f5622cd85358f3362f962ccd84958d336147624cd85fd8e3363bf628cd86168c3363ec620cd8bb28fd3618061de297a6c30046e9b1e7113a6cb534769b170915a6ca864669b0a3b11a6c5f2c7a9b0bcb14a64b5361802354d8435895361456394d86158a536549a094098a6c79c4429b0b3b1f26c7cec5c9b17cb1b26c28ac4c9b0a3b1d26c21ac47492a4d86008c9363ce2224d858a8f136409a2c4d8b848d1362f56244d8be58e13619d6284d8bad8c13640ca0a989026ca8647f1b0d1117c6c58ec6f1b082b13c6c7d6c3ba93b8d86008ae363ce2338d8b5288e36125a3d8d86918b63617fe358d8fc6896362f1a398d8b848a6362f56318d8fd58863610d63e8d85358ba362f96368d841589a3614563a8d84958aa3619d6328d85f588a363bb63c8d851d8b2361576348d8b3d892363ef6388d8f2d8a23616f6308d86038823618563f0d8f9d8bc363bf6370d857489c3612823b0d8fb18ac363eda330d8b5488c365bea3d0d85168b43612ca350d8bb28943619ca390d8f898a4367bea310d987a884362cc23e0d8b608b8363d3e360d8506898366bea3a0d8f118a8361086320d8b1f888362f2a3c0d8b018b0362d9e340d8b5889036116a380d85ac8a0362f1e300d86028803618e23ff584488bfd62c1e37f58be989fd612723bf593728afd63f2633f58f4a88fd63ea60ca09efac57746be92df5920a8bbd26beb179512fac22d473eb1dd914fac23a463b131f58600887d618c23ef585d0822d25deb0c011b7ac24b44deb08811d7ac2ba455eb1f6d197ac2c5445eb16a91e7ac343459eb17951a7ac22d449eb1dd91c7ac7c4c51eb1ec30f0e4c3d6153220f58b528fdd6125a2f758f428ddd61b0a27758b328edd62c322b7586818cdd63e2623758bce8f5d63eda2d75858a878726aeb0c0112bac79c472eb16a514bac348c62eb3fd510bacc7e47ceb3ab5173ac7e346ceb178d133ac5c2474eb17ab153ac7eac64eb086b113ac29ac78eb17cb163ac20ac68eb0a2b123ac24ac70eb0ceb143ac776c60eb0abb103ac59ec7f6b0c0717dac30ac6f6b1f3b13dac77ec776b1f6315dacbad4676b094111daca6d47b6b0c9916dac22646b6b166512dac2884736b) (ReplayFast.packedGroup 6 0x162c98e9c5bec43a717cb0fdd4fb4e3f922ed384148db4e150e26d384ac8eb4e3cfa2ad38bf58cb4e1056087a9169c789453f93cd38f3b8b34e2eba089e9a69c5edc49a7175d0f374e34e1056176a9469c58b461a7163b1069c20ac7ea71f5b04ea4bd4e3c5a37538b2e89d4e1aba0dac9da9c200456a7167119a9c248c46a71fff1ea9c322c5aa7168b1aa9c7e4c4aa716531ca9c33cc52a71e0b18a9c2b2c42a73d931f29c5c345ca7088d1b29c59dc4ca716751d29c25d454a7175d1929c357444a708c1068a4f14e60c60aca9629c7e4c191534538f168914e14ba385384ae836b250a716711829c248c40a70c651fc9c23145f270cc51bc9c27c44f2709a31dc9c5a44572717e319c9c2d4447270d99066c4f64e7cc6092296c9c28ac10d535938be585bea4b2708011cc9c78b453270a5d18c9c2574432709611f49c2d845d270dad1b49c7c044d271e8b1d49c2d4c1aa52a9386ce87db265271fbb0f3e48a4e3ec63c938fb68b24e13f63493851587cea49270c011c49c24b4512709c91849ca78c412716eb1f89c28ac5e270c7b0f3e4dc4e3cfa27139c0982b52762708011589c59c466270ab51189cb98c7a271f511689c23446a271e911289c7c0472270c1104f84a44e5fc60c009889c9ea43ec5211384008f84e2ce22e138b708d84e3dc20b509309c2f8c3ec53a138f388a84e2d4a321386918884e148a3c138b22827925827178d1a09c79f4482709d51c09c9f3410f528138b528c04e3e4a201385218ff8e117a1f1297f1c2a646fc70c9913f1c32a44dc53be38b3e8af8e117a1f6299f1c200447c716711ef1c2b445bc716d11af1c7b444bc716f51cf1c7e541ae929e386008c78e2d4a21e384968fb8e1b922ee386cb8db8e19721f189371c5ba412813ae38f018778a55c70a991971cf5f43e3122e38b528f38e1b2e2ce3865c8c78269c70bbd0f894938e2e9638e384a9827ca51c71e711871c33ac41c716eb1fb1c5f2c5ec70a2b1bb1c5eac4ec71e3b11d24ed8e14520a1895b1c268c66c70a9311b1c331418c93d638bd58b58e2f960cea9ab1c7be44ac716f91cb1c369452c70ab918b1c5ff43e8521638f94825027cc70c9315c84b98e156a3663854887d424cc71e95052a4e98e10022a638f168c98e14a6226384d98f18e2d162c638f808d18e143224638494836b270c7082b1431c35ac3e91306386d68818e2ca6168a9fd1c78541b592fa38efe836b26f47179313d1cd79477471f9315d1c324c6747094b066148e8e156a3da3844a8b68e454635a385488968e3ea239a38b2a8a68e3ba631a38b2987bca43470d231f51c33ac5d4716eb1b51c5f2c4d470a2b1d51c5bec55471e3b1951c888c3ec522a384008f28e2ce22ca3855a8d28e112a24a38b2a8e28e15e628a38f798c28e3f2620a38b298fc8e2f262f238b198dc8e3ba627238f808ec8e13e22b23860882342664716530ee948c8e10023d23855a8b48e2eba35239e118948e2d66392384d98a48e176631238fc98848e2ca63e2385a98b88e2f2636238ee98988e2be63a238f808a88e3ea232238590859524447178d06164f08e2eba0c189611c22942d49342386918908e2df6382384038f2f250470c011811c5984404716c11fe1c37045f8724c31be1c5a944f87092d1de1c348c57873d1919e1c59f447870c2d1ee1c28b45b871fbb1ae1c21ec4b870c7b1ce1c5e34538717cb18e1c20ac43870a2b1f61c2cec5d8716fb1b61c201c4d8716bb1d61c5f6c55871f631961c2a9445871f131e61c5e7459871f6d1a61c8e443c3924c385ff8e30e2dfe28c38b138c30e3c6e20c384d78fd0e3fde2f438b5f8dd0e16fe27438f4f8ed0e66862b4397c6830b26687178d11a1c28347a87308316a1c2ba46885354384008950e3c5a39438bc98a50e14e6314386b98850e19163e438f808b90e1572364386d68990e19623a438f4185be2548716a51921c279444870b591e21c2e6c5887082b0bf54d10e17fe24439e418e10e11da28438b1f8c10e6f062043847485b3a7f0717cb17c1c5bec3ec53783840089e0e3c5a3b8384918ae0e2ffe3383967e88e0e2d623d838be98b60e3f2635838bc98960e1ae6398386858a60e1116318386458860e3e023e8386d68ba0e3d2a368385c189a0e3dea3a838f7c8aa0e18260b4c9941c28b4450732030b114f20e125a2c838fb68d20e2e76248384158e20e3cb628838bca8f3f2610716a51041c24b47e070d231781c2ffc6e0708851381c581476070d051581c27fc660716cf1181c5e3c7a071ee91681c5c946a073a031281c7db47207173b1481c7cec6207082b1081c28ac7c070c071701c27ec6c071f631301c210c3e253a038b018a80e78061e1c9901c78ec44070a2b067d4f00e1a462c03855d8d00e2d7624038be58e00e105628038b7d8c00e11f620038fb18fff610860c2297fec30046ffb3f7d13fecc7d477fb094115fec2f2c67fb17cb11fec7cac7bfb0ceb16fec8bf4153135fd8b38897f63ba639fd8f198abf253fb161104f84c7f62ce221fd8be98fbf610662efd8fc98dbf62ca626fd8b198ebf63ba62afd84f88cbf62c220b50917ec294419c13cfd8428822d259fb08011a7ec59c449fb0a711c7ec31c451fb1fd1187ec30c441fb0ab11e404fdf618022f7d856d8ddf62db6277d8be58edf610562b7d86758cdf63f96237d854c8f5f63d42094096bec5a946afb092d12bec348c72fb0a8514bec7a1462fb0d8510bec59947cfb0b65173ec34646cfb27bd133ec2b6c74fb16db153ec7b6c64fb09db113ec5f2c78fb082b163ec28ac68fb162b123ec28ec70fb1efb143ec5dec60fb0a07103ec30b47f7b178d17dec7d8c6f7b2c3d0f8949ef618023bbd86918aef663ea33bd945e88ef62f963dbd86958b6f63d5635bd851d896f6185a39bd8bc68a6f6126231bd965e886f612823ebd8fe58baf6185636bd841589af614563abd85bd8aaf6180e32bd84fd88af6787a3cbd8f8987d8a597b38bd1a5ec2354497b1f550b104e2f610a21f34945ec3004617b0d23105ec2f2c7e7b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ed152dcf46c64b708e3112dc79f478b71fbb162dc29ec68b717cb122dc58ac70b717ab142dc24ec60b70a2d102dc58b47f371e4d17cdc26346f37084d13cdccd047737084915cdc7d346737179f11cdc7e7c7b3730eb16cdc59c46b371e2d12cdc248c73371fff14cdc2fd463372cfd10cdc5f4c7d371fd3174dc7e4c6d370c53134dc58cc75371df3154dc5fcc65370c8b114dc232c79370dcb164dc34cc693709f1124dc255471370dad144dc268c61371fd1104dc2cf47e370d83178dc26546e3717d5138dc28d476371651158dc7a24663717a5118dc7a9414253d1b9df5879f25a3716a51a8dc32144a3709b905bc4e46e6196291b93d58ab2a62370985108dc323c7c370a0d170dc28c414e1361b8be98986e10663a1b8fc98a86e2ca6321b8bc98886e2c663c1b8ee98ec4a583709bd0bcf4d06e3c9a241b84c68e06e702a281b8b588c06e1306201b844a8ffae18e22feb8f7a8dfae2fa627eb8fc98342a77d71e7115f5c348c67d71fff11f5c7eec7bd7087b16f5c29ec6bd717cb12f5c20ac73d7162b14f5c5eac63d716fb10f5c5fac7dd7093b1775c7d8c6dd70a2d1375c58b475d71e4d1575c5d3465d708cd1175c7e7c79d7179f1675ccd0469d71f091275c2e2471d73f6b1475ccdac61d71fff1075c7d84163d3f6b8fff8bdae1272376b869c89dae2bee3b6b843b8adae11520b5899b5c7ffc46d7316b058f4f5ae3d322d6b86008d5ae14a2256b861c8e5ae3fb2296b85d08314262d7089510b5c2ad47cd715f51735ce1ac6cd716711335c7a4474d70a911535c27c464d736811135c58cc78d709151635c7e4c68d70af3042a491ae11220c389c35c7ffc6755286b8b528c1ae1a46206b98d58feae3f762fab853d8deae6a56242a93d5ccc8c7d553bab8f2e8aeae16ba0dac99d5c7d44475709d31ed5c7e4c5b571df31ad5c5fcc4b5709550fea4e6ae3f26179294d5c5ce42d4931ab8b52886ae2e721e7c9f55c59c45d570ab51b55c7d444d5708d11d55c7a4453f92aab84008caae191622ab8b458f2ae3d162cab8fc98d2ae2ca624ab85a98e2ae2fa628ab86a98c2ae18e220ab8f808fcae12422f2b8b988d7f26e5716a51395c2af447953b2b84a58acae2e96332b8fc988cae12a63d2b86458b4ae1b663eca9a95c79c44a5716a51c95c7eec52570a7b1895c5f2c4257162b1f15c5eac5c5716fb1b15c7e6c4c57093b1d15c28b45457162d1915cc0cc4457084d1e15ccd045857174919e54d0ae44060c7a9215c5f2c7057162b1415c5eac605716fb1015c7e6c7f97093b17e5c7d8c6f970a2d13e5c58b47797171315e5cc0cc6797173904f248f2e2e72167c9ee5c24b45b970d231ae5c588c4b971e231ce5c210c53970a0318e5c580c452521cb8b0187db27d971e2d1765c28646d970c191365c28a475971e6906d64ab2e100232cb852988b2e13663ccb8b458b32e4a9634cb97a98932e143238cb860c8a32e1852354a9865c2004419716331fa5c78cc5e973e4b1ba5cc92c4e971f931da5c594c5697165d19a5c30a4469716b31ea5c294c5a970c191aa5c2da43e01254b8f168e52e1366294b8b458c52e5ea6214b9db1836b27c971e2d1725c78cc6c97324b1325c594c74970a291525c5a2c1b59324b8b198892e3c663c4b8fc98b12e2ca6344b8b598912e2d16384b97a982862509717cb1825c5bec40971ebd0fb14fe2e40160d2297c5c5af46f171f6313c5c5bec7717363315c5c5f2c67171f4d11c5c28ec14593d8b8eff8b62e2eba0d9e9ac5c5a944b170a871cc5c7b145165298b84de859f2631729fd042c4862e3ce23e8b8b528ba2e2e9a368b865289a2e54323a8b861c8aa2e10a217089945c5c441ab1228b8ba68f22e2d7a2c8b9a6c8b762691716a51245c95cc711717391a794a22e1a46308b86898822e2c2632829f85c28ac5e170cfb0b114dc2e154a34229385c30047617092d1585c5e3466171e7d1185c7eec7a17087b1685c5f2c6a17082b1285c2cec72170aab1485c7d6c621717fb1085ca82c7c171f6d1705c27a46c1709411305c5f0474170a210eea4a82e2d4a320b84968882e14a23c0b8b548b02e143a340b8b0e8902e1152380b8ef18a02e3baa300b8fe287c4240170a2d1ff9c58b45fe71f4d1bf9c5d344fe7178d1df9cd8cc3ec52bf384358cfce3c76358091f9c348c7be71fbb16f9c31ec6be70a7b12f9c820473e717cb14f9c28ac63e7162b10f9c229c7de716fb1779c33ec6de7093b1379c788c75e716231579c28b465e7162d1179c784c45653cf386018b3ce5f661fbc9a79cbc4c49e70a2b1c79c33ec51e71e231879c79f441e71e711fb9c348c5ee7087b1bb9c29ec4ee733b31db9c20ac56e7162b19b9c278c46e7099b1eb9c24ec5ae708251ab9c5e242c5925738f388e5ce2d4a297386918c5ce1172217397898f9ce14562e73867d8d9ce3c4626738f3e8e9ce3f762a73853d8c9ce676622738be58f1ce2c562c7385e28d1ce13c624738bd58e1ce2df62873849d8c1ce2e1220738fb18fece119a0a2c97d9c24b46f671f3b13d9c33ec77671f6d15d9c26742c4533b38b5288ece1a463db38fdd8b6ce18f635b3853d896ce2f9639b385158a6ce2c5631b38b7d886ce19f63eb38fcd8bace127636b38f1189ace13ca3ab385168aace2c5a32b38b8988ace3dc61f629e59cf4cc2d492cb3863d8d2ce410224b385158e2ce19f635329459c300461671e711059c5a947e670bff1799c77846e6717e11399c789c76670a871599c22e466671e7d1199cab4c1ab13d33845c879f25a672dd3049d4d4ce125a253386918e4ce11fa29338f11877fa6267092d1099c348c7c670c3d0fde4b8ce2f961f7a9b19c79c44c6716fb1d19c77ec546717cb1919c24ac44670a3b1e19c29ac73a52c338fc685c22686717491219c5c4c706733411419c21343ec530338f38880ce1a463fd38af18bf4e2f1237d38fb189f4e119a33409de9c59c457a7082919e9c5e6447a725d3062c4f74e3f362dd38b158d74e14f61e7c92e9c8b4c2d3139d38b848a74e3f1a) (ReplayFast.packedGroup 6 0xb3b154bc7cec652f17cb114bc28ac792f0d9b164bc27ec692f09e5124bceb9c7c8138979ec98330a512f3ae7158b4c25e3c5a209784a58fc5e2e962f178fc98dc5e12a6271786458ec5e1b66214a958bc7ffc662f0b1f118bc20047a2f1fff168bcb05c6a2f179f128bc2ad4722f361b148bc29c4622f0c71108bc7f447c2f0c31170bc8c8c6c2f1721130bc7c04742f3681150bc5e4c642f1e91110bc7e4c782f09d30fa84b05e137a341786918905e502e38179fd887d8a502f16a5180bc29f4402f0a7b1ff3c58ac5fcf1f9b16904df9e194a16a493f3c78b477cf092315f3c5acc67cf0db311f3c7e4c7bcf095316f3c322c6bcf08cb12f3c5d2c73cf0dad14f3cf64c63cf09a310f3c7bf415853ee78b298bb9e158636e785658f64a4dcf0ab51cad4eb9e11c62ae791738cb9e6cba0a7c9173c5a9479cf092d1673c248c69cf1fff1273c327471cf295d1473c21dc61cf0d391073cfa9c7ecf266717b3c35146ecf17c513b3c371476cf15f715b3c323c66cf2acb11b3c20a47acf165316b3c28646acf08f312b3c2b2c72cf0db314b3cf64c62cf09a310b3c254c7ccf0c651733c5d2c6ccf081306614999e125a3a678fff8a99e163e32679f9d8899e103a3c678bf68b19e48ce346794338b06a48cf0c2d1c33ce2ec7b29286784268c19e100220678fff8fe9e6c362fa785388de9e18e227a79f0d8ee9e3ba22ba78fe88ce9e186223a786478f69e46462da78bbc8d69e2e4225a78f8d8e69e6d0229a78be58c69e109221a78bd58cd027d4f1ecd1753c5a946d4f0bff1353c7ffc754f3f3b1553c23b4654f23271153c3514794f17c51653c3714694f15f71253c323c714f30cb1453cab2c614f16531053c5ecc7e4f1fb31793c23cc6e4f1f8b1393c2b2c764f1e3d1593cf64c664f3bd3063248c9e7b2a3d278bfd8b49e1056352785ed834324a4f084d1c93c2294668129278f6282792624f1fff1093cacec7c4f23c71713c20146c4f2a271313ced1c744f1705043b4a89e125a32278fff8889e658e3c2794358b09e7a7634278bd58909e110a38278b028a09e1a0a30278be58809e2ebe3fc786a78bf1e191e37c78fdd89f1e3ef63bc78b118af1e7b9633c784ce859f2478f2cc71ee3ccb1c5b8f39c71ae3c94ec7a7525c79b9587db2738f16a514e3c7ffc638f286b10e3cbc4c7d8f0b651763c28ac6d8f1f3b1363cb96c758f24db1563ce8ec2f3d32c78b5288b1e2dca3cc784728a1aa598f1fff1a63c3174498f29071c63ced1c518f2f47043b4c31e125a20c78f6e8fd1e19ba1f6c97a3c7ffc6e8f248713a3ce91c2ebd3b478b528ad1e51023347865c88d1e16763d478f9d8b51e2f96354785158951e1b363947851d8a51e10d6314784fd8851e7a763e4785168b91e2c5a364798198991e667609e49d23c5a94548f1fff1923c7fa4448f0d391e23c861c588f17651a23c5b94488f3d3b1c23c5eac508f1e0d1823c5f2c408f1f1b1fc3c7eec5f0f3b871bc3cea1c2f3d27878b5e829f2770f092d15c3c7ffc670f361b11c3c29c47b0f1dd116c3c29f46b0f0c9d12c3cfcec730f081d14c3c5fb4630f1779108d4861e3ffe3e8791bd8ba1e535636879d438d9ea4d0f1ebd053e4ea1e137a0a7c9543c5f2c2f553287849688a1e193a3c878b4e834d2590f09a31a43c320c198524878b528e21e125a28878f6e8c21e19ba20878fb68fc1e16762f078f9d8dc1e2f96270785158ec1e1b362b07851d8cc1e10d6230784fd8f41e7a762d0785168d41e2c5a250798198e41e667633ca9483c5a94620f092d1083c7ffc7c0f08e51703c33946c0f0b651303cb7ec740f175f1503c7774640f1edd1103c3374780f09851603c21dc680f1f6d1203c323c700f0d391403c2cec600f1f3b1003c5f2c7ff70a2b17fdc28ec6ff7086b13fdc27ec77f70a2d15fdc58b467f7267b11fdc5e7c7bf7361b1f0d4b7ee2d4a35fb8fff897ee168639fb97bd8a7ee10ee31fb9440887ee150a3efb8f428bbee167636fb8f9d89bee1a9e3afb86478abee3c1a32fb8be588bee14563cfb851d8b3ee10d634fb84fd893ee145a38fb8b168a3ee3c9a30fb84c6883ee4cf63f7b9c0d85e7a5ef7092d1bbdc7fa44ef70d391dbdca9ec56f70c9d19bdc29f446f71fff1ebdc7eec5af70a7b1abdc5f2c4af7162b1cbdc5eac52f716fb18bdc24ec42f70a2d1f3dc58b45cf7267b1b3dcd56c2f3d267b91ad8348a74f71e2906d64a9ee125a327b9f9d889ee103a3c7b8bf68b1ee1a46347b8fff891ee3c1a387b935d8a1ee3f76307b843d881ee14f63fbb8be58beee105637bb8b1589eee2f563bbb868d8aeee2df633bb844d88eee12763dbb85168b6ee2c5a35bb94dd896ee3ec639bb8ba68baea53771fff18ddc2134437733411f5dc7d345d773abb1b5dcd86c2f3d26bb985d829f275771fff155dc29c465773e1b115dc774479772d1b06474b2ee5886163a9a5dc58b449771de31c5dc58ec5177082b0bfd4c2ee3ffe20bb96ad8b06a7e77092d179dc2f746e771f6d139dc2eec767717cb059d4acee3ffe0b1e999dc79c44677343306914f4ee2d4a2d3b84648d4ee19923340929dc5eac727717cb19494a4ee2fa6313b8519884ee3f263e3b85a98b8ee1196363b8fa5898ee7b260ac29d1dc5a9454771fff191dcef6c44770d391e1dc21dc58770abd1a1dc2a1448771e851c1dc361450773d19181dc353c40770c8f1fedc5d7c5fb70a2d1bedc58b44fb71e0d1a0d4ef6e2d4a2bdb8fff8cf6e6c3623db996d8f76e10ee2ddb85428d76e3d0a25db86c28e76e1a9e29db86478c76e2ebe21db8f068fb6e14e22edb86388db6e106226db8be88eb6e3e622adb86588da0265b716a5116dc7ffc79b734db166dcc46c2ebd34db8bae8b56a49b70d231c6dc32f451b7167d186dc7eec41b70a7b1fadc5f2c5eb7162b1badc5eac4eb716fb1dadc24ec56b70a2d19adc58b446b71f4d1eadc5d3470652d5b8fff8d56e156a255b8fcf8e56e112a295b8bfa8c56e4746215b8f488f96e129a386a972dc24b46cb71fff132dc7db474b7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x291f8b298c47e16a6211f84e98f87e14a62e1f84998ec4a6c3f179d0fb64987e3f061f629d0fc231413e12a1f8ee98c87e3c663b12910fc24b4783f0ceb160fc5bac683f1eeb120fc5f2c703f0a2b140fc58ac603f0b3b100fc31ec7fdf0afb17f7c7db46fdf162313f7c267410f93bef8b388afbe3ffe33ef925788fbe13ea3def98938b7be196a35ef86da897be163e39ef8bcf8a7be6d5e31ef9757887be44de3eef8b298bbbe3ba636ef8f1989bbe11a23aef8fa88abbe762632ef9f5588bbe3d223cef8bc98b3be3ca634ef84f8893be3f2638ef84a98a3be191230ef8444883be18223f6f85448bdbe1166376f8b5989dbe3ce63b6f85798adbe3c16336f8b3988dbe2c163d6f860c8b5be1432356f9f37895be3c5a396f86968a5be192a316f86b4885be635e0b289f37c78b45cdf0dad1b37c77b44cdf0bed1d37c315454df08951937c5ed416e9226f84008f1be3c5a2c6f85298d1be1366246f8f798e1be1832286f850c8c1be4f5e206f86d68febe74c62faf85f68debe11420c5493d7c2004775f0c9515d7c2da4675f0c5511d7c33043e013daf84008b6be3c5a35af8b14896be3c5239af8f808a6be16d20dac98d7c3154435f16b91f57c21d43f712eaf9dd5878b26d5f0c8b1357c5a2c755f1e8b1557c7e4c655f16531157c2d4c795f09d31657c78cc695f0d531d89492be3ffe38af90578a2be609e175e9857c57f4158520af9e278fcbe56762f2f8f168dcbe3ffe272f9e178ecbe196a2b2f86da8ccbe2f3e232f99c78f4be2ca62d2f8ee98d4be3c66252f9d898e4be2f26292f86a98c4be3f26212f85a98f8be2d662e2f85798d8be3d16262f850c8e8be2caa2a2f8f2a8c8be192a222f85f6836b2785f16a51617c7ffc685f31271217c7e7c705f3bb71417c5f4c605f1fd31017c20cc7f9f0c3317e7cd86c6f9f1f9313e7c314c779f165315e7c254c679f179f11e7c5e4c7b9f163316e7c322c6b9f0cd312e7c774c739f0db314e7c27cc639f0c1910e7c28647d9f0a691767c5ce46d9f09bd1367cf33c759f17cb1567c7eec659f167d1167c208c57ed3ccf84008b33e2ce234cf8f168933e3ffe38cf8bd58a33e183630cf84ad8833e15b63f4f99e48bd3e16aa374f99a089d3e3e123b4f84f88ad3e4a9e334f85a888d3e16823d4f8f808b53e3c22354f85b489eda4a9f08011ca7c2244529f0c9118a7c5cd4429f1f011f27c7c545c9f0cc1052a4d93e1002264f8f168e93e3cd22a4f8b348c93e1b5a224f849487c02789f1e2d1627c7ffc689f2b3b1227c2d74709f1e5d1427cbe3c1b59304f8fff8813e621e3f8f97a98be3e1916378f8fc989e3e3f3e3b8f8be98eeda571f0b29050c4ce3e3de6238f8b2a8f63e192a2d8f854a8e98a6b1f167112c7c248c731f1dd314c7c78cc631f08f310c7c2b2c7d1f08d11747c7d446d1f3d931347c268c751f1e911547c330c651f08131147c27c4791f0c8906324b23e1296348f9d0d82d2a491f0ce3042c4e23e3ffe288f8fcf8c23e776e208f85198fc3e661e2f0f85a98dc3e1526270f84fe8ec3e3e960ac29587ceedc661f09231187c5f4c7a1f0a331687c7e4c6a1f0b531287c232c721f1f4b1487cf64c590d310f8f168843e3ffe3e0f8fcf8b83e776e360f8be98983e18663a0f85198a83e3f26320f84a98883e16a63c0f86458b03e1196340f86d98903e3e96380f9ec98a03e1832300f86618803e15863ff78f8e8be8a5fef22170bc94dfde6cba1e7c93fbc5f2c77ef1fbb1d434afde2d4a33f7849688fde3ffe3df795bb8b7de2eca35f78ae6897de7a7639f78ee68a7de2f5631f78fd5887de10d63ef786358bbde2f9636f7841589bde14563af78b158abde3e3632f78fdd88bde2db63cf78f9d8b3de16b634f79440893de618e38f785aa8a3de163e30f7843b883de1a723f779dc38bdde2f3e3777994389dde4f0e3b779de687db256ef16a519bbc348c46ef1fff1ebbc8adc5aef175f1abbc77744aef30c71cbbc2f0c52ef0b1f18bbc21dc42ef0b3b1f3bc7cec5cef0d391b3bc5f2c4cef0a2b1d3bc366c54ef1fdb193bc28ec44ef1fbb1e3bc2fec58ef086b1a3bc27ec48ef25b71c3bc279450ef2c23183bccd0440ef33b71fdbc7b345f6f17131bdbc778c3ec527b78514836b2776f2cfd15dbc22c418e133b7869188ede185a3db79bf38a0ca5b6f09531adbc36cc183125b78f388e6de1a4629b79f2b8c6de2d4a21b78fff8fade4aae2eb786e28dade3f8a26b786478eade66822ab79f0d8cade3e9a36ba915bc59c4796f16a5165bc248c696f0d23125bc7ffc716f0b43145bcb65c616f0d45105bc995c7e6f3ae7179bcbd5c6e6f0877139bccf5c766f0b1f159bc935c666f179f119bc5d347a6f1f4d169bc7d8c6a6f1dfb129bc24ac726f0a6b149bccd04626f1f09109bc2f147c6f09c5171bc57dc6c6f0c8f131bcc32c746f2acb151bc20a4646f09f1111bc594c786f0a19161bc5ecc686f1fb3121bc23cc706f0acb141bc36cc606f3d93101bc254c7faf0c6517ebc5d2c6faf0d2513ebcef4c77af0ac315ebc338c134533d78fff88f5e163e3dd78f388b75e1a4635d78fff8975e49ae39d78bcf8a75e55ae31d793c38875e3ec63ed78b7d8bb5e2f9636d78fed89b5e14763ad79b2b830b255af087b196bc29ec45af082b1e6bc58ac59af083b1a6bc24ec62ad24d78b528e35e3ffe28d79c8d8c35e6c3620d78afb8fd5e3d8a211a97abca2046eaf0b3b13abc7cec76af17cb15abc28ac66af1fdb11abc28ec7aaf1fbb16abc27ec6aaf315712abc348c72af1f6314abc344c14f931578f388855e1a463e5786168b95e2bc636578bc4859324caf16a51d2bc348c54af1fff192bc24e444af0d391e2bc57dc58af08771a2bc5f1448af0bc51c2bca20450af0b3b182bc7cec40af17cb1fcbc28ac5f2f1fdb1bcbc28ec4f2f086b1dcbc27ec572f334119cbc7d8c472f08cd1ecbc593418592d978b528d65e1a4625978fff8e65e632e2997869c8da5a632f16a510cbc348c7d2f1fff174bca25c6d2f0877134bca204752f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bc18b7d9af0613f64bc18be59cf06145653c18fdd98f063e7643c19549859f2fb8317ff2ee0c210cdb83083f26e0c233ceb831ff52ae0c58144cc965c18f0a879528b83484106bf5e7062ffe59c18fb08327ad38317ff24e0c327ce38341c128e0c2b7cc3831f613e605070618027ec18f3897b06136a6ec1988093b06412676c18f3e95b063e3266c1854c91b0610f67ac18f5096b0610566ac184a092b063eb672c1841d94b062d8262c186e090b06d0821dd4be60c348cb9830bd53660c2ad49983331f3a60cdabca9836f413260c21f489831fbb3c60c31ecb18317cb3460c28ac91830bcb3860c256ca18316fb3060c5bac818317553fa0c7d8cbe834141054c5bd061a464f418bff9dd069082574186bf99d066c364741a9a09ed063ec65b418b099ad068a824b418b119cd066b3e0a98a9a0c5ffcc68316fb21a0c27ecfa8317cb2ea0c28acda831f7b26a0cbeccea831e232aa0c580cca83550106c7515061a4679418b09965062c4669418fbd925062f96714185e59450612b661418baa905061a467e418bff979066d5e6e41a420939061afe7641b120959063e3266418b75919063dd67a418515969062c566a41863d9290615f67241843e949062c261622b120c300484831ea13e20c2504b88316c13620c37049883235f3a20c79c4a883087b3220c20ac88831f5b3c20c20ecb08315d53420c5e24149948419a298e17ae0830c012820cc404c08320932020c79f4ff031f192fc0c2a64df031fbb27c0c21ecef031ea12bc0c5f2ccf03082b23c0c2504f703095b2dc0c7d6cd70316c125c0c3704e70317550f6a54e06180263818f3890e061a467d818fff97606d1026d818fc09360615c275818ef0956063fc265818f0391606160e79818fc3966062c8e69818ba392606138e7181854394606176a6181849c9060641267e81a84097a0615326e818b3093a063cfa76818fdd95a0610f66681853d91a0647e67a818be596a0610566a818b1592a062df672818fad94a06127662818fb190a063daa7c818516972062e9a6c818b0a93206118e74818563952063bea648186a391206663e7881855a96206112a0854b440c300491030a513840ce77c810150818bc6982065a66162ca040c5a94fe031fff2f80c217cde03165f2780c357cee030b472b80c2b9cce031f572380c28bcf603096f2d80ca1acd60315f72580c32d4e6030db52980c24e4c6030b1f2180c5e7cfa0365012e80c3714da030c8f2680c7d84ea03361b2a80c34147c3565018fff914063ec279019b5796406673e69019a29924062ebe7101b080944062f965200b080c24b482030d233f00c33acbc031fbb3700c7dec9c031f193b00c21f4ac0316233300c36748c0316133d00c7d8cb4031efb3500c20ac94030b7b3900c23a41a85520186919880613d64201860d9f00616765c018b7d9b0063d324c018fb19d006880254018f8c990066ffe221ea200c24b4f0031fff2c00cdffcd0031f6d2400c5e74e00308bd2800c7e7cc003246b2000cd08c7fff089517ffc793470d537ff8f3889ffe3c5a3bff86918affe11da33ff86d688ffe192a3dff9b7f8b7fe2c2635ff8689897fe2c4639ff847d8a7fe19f631ff8415887fe14563eff841d8bbfe3c7628fe9b7fc79c44dff087d1d7fc91ac55ff087b197fc29ec45ff386b1e7fc20ac59ff162b1a7fc793449ff083b1c7fc24ec51ff365704164c3fe2d4a20ff8f628fdfe2f8a2f7f85e28ddfe2ffe277f999f8edfe2f8e2b7f850b8cdfe42fe0d8e91bfc5f4c7aff0a3316bfc7e4c6aff0b5312bfc322c72ff08cb14bfc7d2c62ff34531c4b485fe18023e7f8f388b9fe1a46367f8bff899fe107e3a7f86828a9fe497e327f843e889fe3f763c7f843d8b1fe18f6347f8be5891fe1056387f85158a1fe1796307f86d5881fe2f563fbf84b58befe2df637bf8bf589efe2dd63bbf867d8aefe2e1233bf8fb188efe3e323dbf854c8b6fe3d4235bf8b30896fe128239bf864f8a6fe2d8231bf8ffa886fe12b23ebf84748bafe2db236bf846789afe1b623abf8fa48aafe3c9a32bf8f0988afe199a3cbf8b118b2fe15be34bf940d835fa497f0d231c5fca12c517f0c01185fc2944417f1f2b1f9fc33ac5e7f0beb1b9fc7c644e7f343f054c4ecfe4dce2b3f9b578d14a667f0c01119fc79c47a7f1fff169fcc4fc6a7f1de1129fc5f84727f1747149fc2ed44da5313f9aef884fe18023e3f85288b8fe487e363f8be5898fe3e563a3f86758a8fe17d6323f8fdd888fe3e323c3f854c8b0fe10fa343f8f508ab7a487f0d231c1fc5eac507f16fb181fccd04407f1f631fefc23345fbf1ebd1befc21f44fbf087b1defc29ec57bf082b19efc58ac47bf083b1eefc24ec5bbf164d04164d77e180225df85288e77e176a29df90498c77e5e2621df97c08fb7e15322edf85158db7e150226df86c08eb7e11560ce0956fc338465bf16c1116fc7b6412b13cdf8444827c259bf0ae91a6fc2af449bf3f5f1c6fc7c6451bf16eb186fc28ac41bf0c7b043e4fd7e14b22f5f843e8dd7e3fb2275f8fdd8ed7e2f960c1a95afc22a47abd335f8fb188d7e3d7a087c9eafcf97c5abf0a2b1aafc5bac4abf1f191cafc2f6452bf0ad918afc21f442bf2ad30f2c4f97e3fd62e5f863d8d97e3cb2265f84ec821f274bf0c03152fc788c64bf1f7b112fc5f2c78bf17ab162fc5bec733d345f8bf58917e10560aea9c2fc78b450bf0885182fc783440bf3f1f1fcfcb23c5f3f2d1f1bcfc79544f3f15ed131d4ee7e112a2b9f8afa85952673f1fff11cfcd27c3f3d3d9f8fff8b67e2c06211a9acfc7bac4b3f162b057d4e67e2d4a299f86918c67e3ec6219f86018fa7e3c462e9f847d8da7e19f6269f84158ea7e14562a9f8bfd8ca7e2f36229f8ef18f27e4a4e09e4964fc280c3bc5349f8ffa8927e112a315a9c4fc5c1477dd289f8b118c27e18863dca904fc28ac13f53f1f8f168bc7e3c1a371f9b5789c7e1b5a3b1f864a8ac7e2caa331f857988c7e74361ef29e8fc220c13452d1f84658d47e1596251f8b658e47e3f26) (ReplayFast.packedGroup 6 0xa31043c5c74614a268d0a8e8c3004c3a31e7120e8c24b4fda31fff2f68c3344dda309d12768c5744eda316072b68c5a9ccda31e672368c5d9cf5a316e72d68c7f9cd5a309172568c325ce5a30a972968c77c4c5a30bb52168d4204f9a32f132e68c28acd9a3169b2668c7cece9a3097b2a68c33ecc9a369512268d5544f1a31f6d2c68c2474e1a168d186709234615d20c98b868c779ca1a30bf53068dbd4481a31e973fa8c788cbea30c790b815bd463c5a4f5184429dd46776e57518be999d46146647518fc99ed4616a65b5186459ad4611964b518fa59cd461b5a53519ec998d463bfa43518fa19f5463e065d5184c19b54617f20c66a6a8c7d8ceaa331d30b3e5554611526551855491546104a79518f3e9654665a6099ab4a8c7d8419cd49518fff9c546a3225151842f985462cbe415186af9f94616be5e5185a39b94615ce4e518fab9d946145e565184b79994650d64651865a9e9461b6a5a51858f9a9462f3e4a51aa289c9463ec25790a928c24b4c4a30d232128c788cf8a316232e28c278cd8a30a1d2628c7d8ce8a31f830fb6551462d4a64518496911461a4678518fff96146127268518afb9214659be70518be294146115260518fb69014616767f918f9d97e462f966f91851593e463f76779184fd8cd7aaf231fff33c8cd86c8f2336af3dc8cce7cb72362a135c8c5d7c97231f9f39c8c78b4a723092d31c8c7ffc87231ff53ec8d1204bb2316ed36c8c36b49b23091d3ac8d5704ab230d4f32c8ceedc8b230d053cc8c323cb3230aa934c8ca27c93231f6d38c8cecec3ef5519185da98646a1024191a3488be02fd231f272f48c7d1cdd2309872748c331ced2308852b48c7834503566919b0d8eeda8d23092d3d48c348cb523097d3548c33f495230afd3948c349ca52308973148c2cdc852317af3e48c287cb9230dbf3648c7dfc99234ca13a48d4044a9237c113248c367c89231e713c48dd844b1233cb33448dfb84912317cb3848c2f2ca12317ab3048c27ac81230c1b3f88c256cbe2373113788c32649e2316eb3b88c7bacae230a2b3388c58ac8e231e3b3d88c2becb6230a2d3588c58b4962362111a995cc46180253118f3898c4619d2431184a09f4462f825d1185109b44619524d11a4889d4462f1255118b16994462c76451184159e4463eb659118b6a9a44688c21754a488c79c4e22308252888c5c24c223099b2088c20acfc23163b2f08c23ecdc230a2d2708dca846a6576118f38958463f766611853d9184659667a118be5968462c566a118bd592846127672118516948462c5a62118bc490846e5421708be08c3004b82309393608c783c98233cb33a08c7ca4a8231fbb3208c31ec882317cb3c08c28acb0230bcb3408c5bac902309413808c33a4193150118600980463c32401184e09ff861b3e5fe1b9f09bf8612724fe18f079df86796657e1852c99f863f7647e18be59ef8617965be1860d9af8612824be1855085f62e7c37ee129f0c5f2cc7c30c9b21f0c77e4fbc309cf2ef0c5814dbc3093f26f0c7fd4ebc316b12af0c31c4cbc317d322f0c28ccf3c31f932cf0c2d4cd3c30c8b24f0c232ce3c31f4b28f0c79f4c3c32cb320f0c260c62fd7ee18fdd97b862cfa6ee18fbd93b866a6676e1b15095b86137a1ddeb370c24b48dc30d233d70c5ffcb5c31fff3570dd28495c3097d3970c23f4a5c30afd3170c349c85c317273e70c225cb9c30a973670c2cdc99c317af3a70c287ca9c30dbf3270c7dfc89c30ba33c70c25fcb1c30b5f3470c2ed491c35ca13870c367ca1c30c013070c79c481c30a513fb0de684bec347a137b0c7c649ec31ea13bb0d7584aec317cb33b0c7cac8ec31f1b3db0c7a6cb6c30a3b35b0c7eec96c3162d39b0cf2cca6c3178931b0c209486c30d793eb0c7b0419c15d6186009b5863ce24d618b529d586179655618bd59958613d64561860d9e58612b6596184a09a5862d82496186e09c58694c25161849c985863c1e416185e29f98679665e618b849b98610f64e61853d9d986105656618b15999863eb64661849d9e9863daa5a6185169a9863e9a1754a530c79c4e4c316a52930d7e84c4c31ddf2130d1184f8c30bc52e30cf2ccd8c317092630c29ece8c31f4d2a30c58acc8c3093b0516511863ce278618f4c96186137a68618b3e9218618727061853d9418610a260618b15901862e127fa1849d8d5cabf430ab537d0ccc7c9f4336af3bd0d2104af43353333d0cfc4c19f547a186009ee863ce25ba185759ae862dd64ba184159ce86145653a184d598e86113643a184cd9f6863c765da1863d9b6862c5a4da19e599d6862f1255a18412996861af245a18f60878c2f3431e712cd0c2a64d3430ceb24d0c5bace3431eeb28d0c5f2cc3430a2b20d0c58acfd4317ab2f50c78ecdd430c7b2750c2beced430a2d2b50c58b4cd433cb32350cd4ccf54317892d50c783cd54317092550c24e4e5431f4d2950c777cc5430ab52150ccc7cf94336af2420572862cc26ca1904982a6299431f6106cf5d2862ffe54a18fff9928661fe44a1a9c09e28618fe58a18f3f9a286178e48a18be39c286182e50a1850b982862fae40a184579fc863dde5f21859f9bc8614be4f2184079dc8612725721864f99c86f382472186009ec861a465b218bff9ac86d3824b218af19cc8613c65321b81098c86e2424321856f9f486136a5d2198809b48641264d218f3e9d4863e325521843d994863d42452184159e486128259218fad9a4862d82492186e087752e24317ff2890c2ad4c243331f2090cdabcfc4376212f10c5f2cdc431f7b2710c788c8b817621860095886125a66218bff9188617967a21859d9688690826a2186bf928863c467221847d9488619f66221857d9088610567c218515970862c566c218b5d9308618f674218f759508610fa64218f8c910863d42782186ce96086128268218fb6920861b821e1cb810c5ffca0430a993010c7bac804320933fe0c58acbf830cb537e0c26d49f830afb3be0c2b7caf831e2333e0ccc7c8f8336af22e05ef06125a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9723a4563263ffe68c9b86492326c8921f56b864c7ffca1936f493064d1d2481930d5f3fa4c2ed4be9320810f3e5bd263ffe4f49b224828baee931fff2ba4c5d9cce93644904b751d2618027b498f3896d263ffe6b49bc2492d26f4927349866894d2613a263498ae890d262c0e7d498b7397526176a6d49a118935265e2675498f4b95526145665498b4d925228a9309393ca4c34e4b29317a734a4cb37c1b4d49498ef39c5263bea6f50a8a4c348cc2930cbd20a4c59f4fc931fbb2f24c29ecdc9317cb2724c58acec9316fb2b24c24eccc931f632324c5d3414597a498fff96926c8926a4985a39292615ce724994359492656766249865a909261b6a7c498bcf97126a8926c49869c931266d5e744997578ce7aa8931fff25c459126157a5388a224cbabc2ca978498496961262cc26849bbc4921268f12704986ce941262ec260498fff9012697127f8985da97e2641266f89864c93e263ec21fb6bbc4c5d84af130da733c4d4744cdc147898fff9ee26a7125b89858f9ae2611c24b89843b9ce2692a266e0a9c4c2ed4c71320810b3e50e262ffe7d898fff9762618fe6d898f3f93626178e75898be395626182e6589850b916262fae79898457966263dde6989859f9262614be7189ad7894626cdc261898bff9062612ee7e89869c97a26cfe26e898fdd93a2618f676898be595a26145666898bd591a2618367a898b7d96a2619f66a89b7f892a261afe72898f8294a268512628984708327a851317ff3e44c327cb9131e2d3644c5ffc9913175d3a44d2224a9130cbd3244c2b7c89130ab53c44cdabcb1134b713444dbbc41b5948898f389c2262d4a50898f16982261a4640898bff9fc26ba125f0984079bc263d8a4f098be29dc26178a570986c799c263ec647098b849ec26a6125b09856f9ac26156a4b099b579cc2674f64b70a984c24b4c6130ccd2184cd08cfa13179d19e4574262d4a6d098f16934261246750985ff954262ffe65098fff9142655967909986596426612e69098b29924262f6671098fd99442611e661098fc59042615967e099c8d978267b266e09856f9382618ca7609a9049582611c6660986e29182613467a0986c79682610266a099de9928262e86720984f6878f2a4131e713104c5a94841309233e04c348cb81317ff3604c7d8c98130be33a04c268ca81360093204cd08c88130ccd3c04c20fcb01317093404c5fd4901309c53804c2b0ca01315fd06c7580262ffe40098f819ffc619865ff18bfa820fadfe30d2327f8c788cefe316232bf8c278c4c3d67f18f1691fc62ffe7bf18bb096fc6f5e26bf18f3e92fc6196a73f184da94fc615be63f19b5790fc61b5a7df19757977c6dde26df1a5b8937c61afe75f1a4f8957c6101e65f18b82917c644de79f18b29967c63ba669f18f198faaa93e316a538f8c348ca3e317c530f8c21f483e308bd3f78cbeccbde3209f0fb15bbc62d4a4ef18bff9dbc6145256f18f1499bc6101e46f18f628363af5e317ff064f56bc62ffe6af18fe492bc6d8e272f184bb94bc61a7262f18bb090bc62ffe7cf1aeb8973c63cfa6cf1865a933c6136a74f1864f953c615be64f19b57913c65d5e78f1a5b8963c61afe68f1bdb8923c6a1e2087cb878c20ac11f550f18b52983c6125a40f186919fdc6117a5f7184ce9bdc63ec64f718b119ddc62f8a577186e299dc611f647719c6985ea2f6e309fb2db8c28acd6e32fb3043e52dc63e0a7371913794dc6143263718b2990dc62d667d719cd58a87abae30c0136b8c348c9ae317ff3ab8c7eecaae3087b32b8c31ec8ae317cb3cb8c20acb2e30a2b34b8c2cec92e316fb38b8c5daca2e31f5b30b8c33ec82e352513f38c35fcbce31f053738d09c49ce317c13b38c2884ace30c9f3338c5d748ce362a13d38c7834b4e30a193538c2b7c94e327e73938c26d4a4e30be33138d36c43ec542718b529f1c610d25c718f6287ea2d8e317ff2638d62c4e8e379c12a38dfac4c8e30d7f2238c327cf0e317ff2c38d7ec4d0e350712438c26d4ff61707184e083262a0e317ff3038c59f480e30cbd3fd8d8a8415bd5fb18fdd9bec610f64fb1863d9dec62f9657b1841599ec6145647b1856d9eec613765bb18b7d9aec62ed64bb184559cec62dd653b18bff98ec6c54243b1856f9f6c6136a5db1865e9b6c615d255b0a6d8c348ceb6315e30eea556c6180265b18b52916c61a4679b18528966c6193269b1912e926c6138271b18670946c6134261b1842e906c63c267730bf58c24b4bd6317ff3758da8c49d6309b53b58c327cad630adf3358d1cc48d630bad3d58c887cb56358b13558cd86c95636cb13958c588ca5631f7b3158c33ec856317cb3e58c28acb9630c7b3a585b2c62ffe4cb186219b702e9630b3b2a58c5becc96352512258dc2c4f16338d3047d562c62ffe68b1849c922c659be080eb858c3004a16316a53058c348c81630ae93f98c3264be6309c13798c21f49e6308bd3b98c7d8cae6317c53398c371418d1473186009ecc6125a5b31a4989acc63ef64b31857d9ccc62f9653318b1598cc61796433184f59f4c618365d31859d9b4c63dd64d318fb69d4c6115255318b54994c63d32453184a09e4c6e022593186009a4c63c324be0a498c24b4e2630d232898c788cc26316232098c278cfc630a1d2f18c7db4dc630b3b2718c7cecec6317cb2b18c28accc631fbb2318c27ecf4631f632d18c584c10f96a318496928c688627231a118948c63eda62319c9d82cea8463092d3e18c348cb86367a13618c788c986316233a18c278ca863099d3218c7e0c9aa1443184969e0c6143a58318f3e9a0c668561e22a418c3004e0631e712818c24b4c0631fff2018d4744ffa349512fe8c5d1cdfa3172727e8c3204efa309812be8c2fc4cfa30bb523e8c824cf7a350812de8cbc4cd7a3555125e8c28ace7a308ab29e8c7cecc7a371d10fb650f46181a75d0bee8c24e4bba32cdf05435b7463f764dd18ba68fe0aeba31e2d2ae8cdabccba3331f22e8c2ad4f3a30dad2ce8cd14ccb8169d191f9879f293a3) (ReplayFast.packedGroup 6 0x4d598be59d5662c5655598bd59956612b64559856d9e5662df6595984039a5661276495985aa9c566d05251598fb1985662e9a415995e487c4afcb376592f2cc34e4dcb31761272cc5c14495d76598fff9596610ee6659a52c91966163e7a598fff969663ec26a59ba4c87e7a94b31fff392cc24e4a4b32cdf0afb58966176a4259b3d09f166f1d246e8ae2cc348cd8b30bcb262cc30ace8b317cb2a2cc28acc8b31fbb222cc27ec77c578598bb082edab0b31f05342cc5d7490b3338f382cc594ca0b30ad3302cc774cff3140598ef682862ff330c012fccc7ffcdf33781927ccc2344ef331f512bccc2bdccf331e1123ccc2244f7333cb32dccc3504d7331fbb25ccc2504e7330abd29ccc5f2cc7330be921ccc306c14717d999f559766611a26d998f0893666111275998544879d2ab3317d332ccc30cc8b331f933cccc254cb3330c8b34ccc27cc889149998f169c66612465199855a986666d5e4199998f9fa663caa5e99ab4c9ba661afa4e9985be9da66591e08c2ab4cc78b4cd33222f25b851a6610027a998f1696a662d926a998f6492a6619ae729985cb94a66103262998b5990a6613667c998fc9972662ca66c998b19932663ba63eaaba4cc78b4a9330ab52254592663c5a4499855a9e2666d5e5899998f9a2661b5a4899975799702e1331e71284cc5a94c1331e2d204cc348cfe331ec52f8cc2f14de333cb3278cc7eecee33087b2b8cc5f2cce33082b238cc5eacf63316fb2d8cc201cd6331e7b258cc5c24e6331f63298cc2334c6330be3218cc22f4fa3364e92e8cc7c4cda332813268cc7c0cea3349192a8cc22dcca3315ff228cc2f7cf2330d3f2c8cd1204d23336af1fd152466100271198f16944663e0a61198bae90466b4327e198b649786619ae6e198b6b9386614327619855a95866112a661985d9918662caa7a1985a9857cab4337219350cc577c943326e70f1f5c8664fce52199e11988661432421984009f066eba25c199bd19b066169e4c19aa7482a3ae83317fd2a0cc28c4c8330a71220cc8bb43f71781984cc960663ce268198496920661a4670199b9594066157a60198fdd900662f967fe98b5597fa613d66fe9860d93fa62df677e9840395fa63d3267e98fb191fa618727be996b596fa63fb26be985a492fa62f3a1f12b9f4c5ff4a7d30a3131f4c35d487d30a713ef4c242cbbd30c530fe95b7a62dae4de98b829d7a6103255e98b59997a61b6645e98fc99e7a612a659e98b199a7a6186649e986389c7a614e251e98458987a63fa209f0a0f4c5f4cfdd30a332f74c7e4cddd30b532774c322cedd308cb2b74c7d2ccdd32f531c4b51ba66e567ae9869196ba63f766ae9843d92ba618f672e98be594ba6105662e9851590ba62f567ce98b7d973a63cf66ce98bed933a63ec674e9845e9e8a2a9d316292c14593a63ce244e9a51485a92f1d30c012c74c5a94d1d30d232474c2944e1d317c52874c578cc1d31fc52074c79f4fed31fbb2fb4c21ecded30a7b27b4c5f2ceed3082b2bb4c58acced317ab23b4c256cf6d30aab2db4c7d6cd6d3093b25b4da0a4e6d3175529b4cb04cc6d30ad521b4c7f043e217d69a4b4975a6d85209b6b6b4c78b49ad309d33ab4c774caad31f9332b4c594c8ad30c8b3cb4c7bccb2d30dad34b4dc2a410a9496986009c5a69e52516985ea985a6156a4169b0d49f9a662025e69ab349b9a6e0824e6993859d9a6e0e27728ab34c3004ccd31e712334c5a94f4d3092d2d34c348cd4d30a512534d6aa4e4d308bd2934c2674c4d30d9d2134c7d8cf8d31f192e34c3264d8d316fb2634c7bece8d315fb2a34c77ecc8d309c12234c5f2cf0d3082b2c34c58acd0d3092b2434c2504e0d30cab2834c2dacc0d3175b2034c7eecff530d6b2fd4c2a6cdf530b5b27d4c29acef530aa12bd4c5a84cf533cb323d4c5d54f7531ff92dd4c31a4d75309c525d4c31e4e7531f1129d4c5c24c7530c2321d4c7d24fb531e4d2ed4c7b34db5316d526d4c5854eb537e912ad4da6a4cb53169722d4c579cf35308672cd4c2214503569a9a240926a63c7e71a9a240946a6c5420d3eb0d4c78b483531f773f54c269cbd531f073754cdabc9d53331f3b54c36b4ad530a773354c78b48d5308953d54dc2a489015aa986919aaa62cfa4aa98fdd9caa610f652a9863d98aa62f9642a984159f2a614565ca98bd59b2a62df64ca984039d2a63cf654a98bed992a6a1521f62a254cdabcf153331f2c54d1204d15308952454c36b4e15316ed0b2a542a63ce260a98b52902a61a1a7f298fc197ca618466f29b11487c4a9e530abd35945dca62d4a57298be299ca61b8a47298f3e9eca618d25b299c69821ead6530c012594c5a94e6530a512994c59f4c6531fbb2194c21ecfa530c7b2e94c29ecda5317cb2694c20acea530a2b2a94c58acca5317ab2294c256cf25316fb2c94c2aacd2531e7b2494c5f6ce253093b2894d98a4c25317c52094c7f14fc5368292f14c5d54dc530c772714cb04cec5370412b14c5f043e2166298691918a63ec67a298f38968a62d4a6a298686928a63f0672298611948a6684662298b81908a6119a7c2984e285c22b8535fc906865b0a66e564c29855e9d0a615d254298fdd990a65b92442993a09e0a62f9609eaac14c25a43e0168298f38920a62d4a70298691940a62bc660298fe2900a6185a7fc98fa685c22bf930d2337e4c7d8c9f93174d3be4c7e0c684557c9861f99f262e0a6690a3e4c7ffcf79343892de4d8f24d7936dc925e4c309ce793091729e4d91242cbd63c98fff90f26138e7dc98ff397726c892085eb6e4c30049b931e713ae4c78b4ab931fff32e4dd3248b930ae13ce4c7784b39317e134e4c781c93930b0738e4c7e1ca393164730e4c5d1c83930b273f64c2ed4bd9342313764d42049d9351493b64c229cad9308c73364db3248d930d393d64c5d84b5930d473564c2ad49593175d3964cdabca5934b713164c36b485933ed33e64c28a4b993358b0f435b326110e4cc9a41899b82e99377492a64d6324c99316a72264c799cf193)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bf3122c23fce50942458fff9f116145e5c458b579b1162f5e7f48a622c7ffce88b72852a22c35bcc88b17ef2222c787cf08b0bb52c22d4204d08b2f132422d4e24e08b20812822c28acc08b3cb32022c5decff0b0cfb2fc2c79bcdf0b4a8527c2c5dbcef0b0ab52bc2cdabccf0b331f23c2dae14f70b75852dc2c57d43edd6b85869192e16145a7385851d94e162f9663858b7d90e163ec67d859445976161a3e6d859a29936164dce1f6ebac2c79c4ab0b0d2332c2c344c8b0b1f633cc2c7becb30b15fb34c2cd8cc930b082b38c2c58aca30b0b4930c2c286c830b1deb3f42c7dbcbd0b1e993742c22549d0b17d93b42c5954ad0b2eaf3342cd14c8d0b17b73d42c347cb50b08e93542c350c2c454a8597c58348ae50b1fff2942d7814c50b7c852142c2ed4163d7c858496972161a466c858fff93216aa0a7485a1829521619fa6485857e912162cc6788585af96216cef26885bf02922163e0a70858f3e942163ce260858fdd9021614f67f058be597c162c566f058bd593c1619367705849d95c162c5a6705851691c162f127b058b8496c1612926b05849f92c1617f273059ddb94c16139e630584c1907a2860b1e713e82c24b4ba0b0d233682dd4149a0b6df92fa45d4163ffe7904aa82c7ffcca0b49052282d6414f20b1e5f143556416be92690585fa828fa920b0d233882c7ffca20b16633082c2d7c820b160d3f02cb2cc3cf95e058b529b8163c5a4e05af7c9d816176a5605a1fc99816be924605b3bc9e816880a5a05ad7c9a8169ff24a058eef9c816156a52059b57988165d5e420586d69f016cbe25c058f079b0163d8a4c059e599d016109e54059659990163c524b70a202c7974f00b57f92c02d3fe4d00b1ddf2402c2ad4e00b36af2802d97c4c00b1e0f2002cf2ccfff32cb32ffcc5fd4127d6ff98f828e46a9ff37bf93bfcc30346a6557f9b1fc983e2cff3165323fccdb9c19857bf98fbd96fe619f66bf98be592fe6145673f98bd594fe63c764778b1fcc2ad4763d43f98f389f7e6125a5df986919b7e6187a4df98b1e9d7e6626655f98fdd997e614f645f98be59e7e62c5659f98bd59a7e6183649f9849d9c7e62c5a51f98516987e62f1241f98b849fbe616920c38af7cc7ffcddf31e5f277cc2d7cedf3286b2b7cd5124cdf30cb5237cc36d4f5f34c490bcf56be6125a6af9869192be6176a72f9a5bc94be6be9262f9867e90be6cef27cf9b47c973e62c466cf98fbd933e619f674f98be5953e6145664f98bd5913e63c7678f9a3bc963e6c9321ddeb47cc77fc91f33d8b387cc7c14a1f34999307cc777c81f3298b3fbcc7eecbef30a7b37bcc5f2c9ef3162b3bbcc5eacaef3093b23bc59de6e71208f6a3bcc79c4f6f3162d2dbcc28b4d6f317893fe452de63ce27379989994de63f766379853d90de62f967d798b15975e62f566d79849d935e62c5a75798516955e62f1265798b84915e63e9a7979851f965e6e9321edeb4bcc79c492f30d2338bcc5ffca2f31fff30bcc2a3482f3168d3f3cc5cfcbcf30c5f373cc2ed49cf32d3306165d9e63ce256798496999e61a4646798bff9e9e63ffe5a7986369a9e614da4a798b369c9e63cda5279848e989e6175a4279ac3c9f1e6151a5c798b469b1e62e7e4c79862f9d1e6176a54798616991e6127644798b159e1e614f6372aac3cc5ffcd0f31fff243cd1f24e0f309f5283cd7ae4c0f30c7f203cc79fcff730bc72fdcc305cdf7317d727dcc22bcef731eef2bdcc2cfccf730a5f23dcdaee4f7730d392ddcd62c412ed6bb98bff92ee6f38273b9a1dc8327aa77317cb31dcc7eec6e5543b98bff9f6e6eb725db984da9b6e615be4db9ba4c820faeb7317ff2adcc20fccb73749922dcc2b7cf3730cbd2cdcc59f4d3730c7b24dcc28ace37317db0486546e668a661b99ec9906e617fa7eb9858282b0abd730c01375cc79c49d731fff3b5cd9ce4ad730ae1335cc77848d731fe13d5cc781cb5730b07355cc7e1c95731647395cc5d1ca57309c7315cc309c85730b273e5cc2ed4b9732093365ccb04c997360b93a5cc231ca97368b9325cdc2e4897316613c5cc5d84b17348d104435a2e61a7248b9bee88221ae1730d47285cdd264158d60b98691902e6197a7f398b3e97ce63f766f398be593ce615b677398b7d95ce65e6220c0b39cc30048e731e713d9cc5a94b6730d23359cc7ffc96730a51399cd60e4a6730cd1319cc581c867316a73e9cc799cba731767369cc5b9c9a731fe73a9cc245caa730c97329cc2a048a731df13c9cc2ed4b2732093349cd152492734439389cd98e4a27317c5309cc578c82731e7d3f1cc21ecbc73082b371cc2aac9c730a5b3b1cc7d6cac731f111f2a598e619ce46398ef39e8e6e9325a3984f39a8e6197a4a398b3e9c8e63f765239863d988e62f96423985159f0e62df65c39afe48e972d8730d23261cc279ce8730cbd2a1cc59f4c8736dd1129c510e62ec27839b6148369ab0731671341cc248c90731fff381cd7d64a0731f0d301cc223480730c8d3fecc5b1cbfb30be737ecc275c9fb308ef3becc7cfcafb309bf33ecc228c8fb3085f3decc2ed4b7b3209335ecde3a497b37dd939ecc24e4a7b30d3931ecc5fdc87b32cdf0b3b5f7663e3e5dd98fb09b7668bb24dd9846f9d766cbb255d9b614859dacbb317053cec51766f9b217debcecc2ad4b3b351d934ecc594c93b3168b38eccbabc671d51d985ff987663ba641d984059fb6614965ed98fa89bb6613224ed98b9e9db662faa56d9844a85f7acdb30ab1160051b6610027ad9864596b663d166ad98fc992b6616a672d98be994b661aa662d9863890b6615621f00be6cc348cb9b30cbd366cc59f499b31fbb3a6cc5f2ca9b316fb326cc201c89b31f633c6cc5d34b1b31f13346cca04c91b31f03386cc5d3ca1b355c1306cc5ac481b317d33facc9fac15e95f5984969bd661a464f598fff9dd66c4b257598b2f99d661abe475985a39ed6615ce5b598fab9ad66145e4b5984b79cd66fcb253598bcf98d66197a435986da9f5662cfa5d598fdd9b56614f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3790adcac78843e016b95840092e563c5a7395849194e5617fe63958fff90e561ac27d958f30976563e026d958bc99365610a675958529956563ca665958fc99165618a679958b299665612a669958be9926563ce671958fb9946561316619584a5906563d967e958b9997a563fe66e95862593a563c66769585f995a56159666958b3991a5612aa7a95a28a96a56c52a6a9586be92a5616fa72958b9694a56195a7b64b14ace4ec852b09233e4ac348cb92b17ab364ac2cec992b16fb3a4ac7d8ca92b0be3324ac268c892b45153c4acf64cb12b7115344ac78e4912b09a5384ac2e94a12b0d51304ac7944812b16713f8ac78b4be2b092d378ac2ffc9e2b09fd3b8ac7d0cae2b0ac3338ac7c0c8e2b0b1d3d8ac2374b62b173d358ac23b4962b0ced398ac7db4a62b16e3318ac22f4862b0d8d3e8acd08cba2b09f1368ac79349a2b174d3a8ac2924aa2b0c35328ac7cc4169d4515869f9e4562b9e591586279a4562d624915851887ec2e22b3d93288ac27f4c22b1671208ac79c4fc2b1e2d2f0ac24b4dc2b0bff270ac7d0cec2b0ac32b0ac7c0ccc2b0b1d230ac2374f42b08ed2d0ac7bb4d42b1f6d250ac22f4e42b3423290ac2334c42b1709210ac7c24f82b09f12e0ad5054d82b1f45260ac243ce82b09830b475505618ca64158512910562d7278158bdc8243ab02b1f6126b25a0562ec209b6a40ac5f2ce02b17ab2472540562d4a60158496900563f767fe5843d97f96adca6fe58be593f96105677e5853295f96ecf279e4b3f2c77848fcb1fe116095ef9614f20868adf2c33a442c56be5929d9239297cb0c0139f2c24b4a7cb702531f2d379487cb09c93ef2c5d8461255de58fb085d5adbcb178d1b8953796412675e58fb092792abcb16a532f2d53941a4545e593098268af3cb0b3b2cf2c7d6cd3cb75650fb65279681ca71e586a3947964a7661e5a472907969aca7ee5988097b9619326ee5854c93b964e1676e58f3e95b962d4a66e5869191b963f767ae5853d96b962f966ae58b1592b962df672e58fcd94b963ec662e584f290b96154a7ce58589973962e262188b672c2b5499cb0c2d3a72c58d42ea954e58fdd9939614f644e58be59e3962c5658e58b7d9a3963f363112a472c79c4e1cb16a52872c2324c1cb0cc90b84503962d4a7f6586a297d962eca6f65853293d96ecf2776586a391d92aecb09fb33b2c812c2cf94765bc7496d92f6cb08dd046156d963cfa6b65849692d963f767365843d94d962f966365841590d9616767d658fad975963eda6d65bab2935962ec21fb6bab2c79c4aacb092d32b2c2a648acb55513cb2c5874b2cb178934b2c36243ba9496586009c5963ce251658496985963ffe416585209f9962c825e6584e89b9962ba24e658b049d9963cce56658b73999963fce4665848b9e9961a2e5a65864b9a996152e4a6585409c9961b0252658ef89899641264265a1529f19680ca5c658b309b1962ec24c6586d39d196153254658f3e991963f764465843d9e1962f96586584159a1961676486585559c1963eb650658bfd98196934a1f6ca032c339cff4b1e7d2fd2c24b4df4b0a5127d2c7eecef4b087b2bd2c31eccf4b17cb23d2c20acf74b0a2b2dd2c326cd74b0b3b25d2c2aace74b1f5b29d2c5fecc74b08ab21d2c7db4fb4b08ed2ed2d8694db4b0da726d2d2694eb4b0ce1054c556963d9a65a58ba6916965c8279a58baa96696890269a58b0a82b52934b0d2338d2d5544a34b15e31505586963c5a41a58b829fa963bce5ea59ddb9ba962fa64ea586199da963f2656a584a999a96191646a586d99ea961b5a5aa597579aa9618324aa585349ca961ad252a58afc8319ac54b0b43068650a9614a27ca5849c972961a726ca58bd3932961b4e74a59e59952963f7664a5843d9129618f678a5853d962962f9668a5841592296145670a58b1594296167660a58b7d9029615567f2584cd97c963eb66f25845593c963f362f68bb92c3004ae4b1e713392c348c8e4b1fff3d92d2f14b64b62253592c2744964b15d13992c5b9ca64b0d173192c2a5c864b1df13e92c2024ba4b0bb53692d42049a4b2f133a92c28acaa4b169b3292c33ec8a4b1e7d3c92c7eecb24b0a7b3492c5f2c924b162b3892c5eaca24b16fb3092c24ec824b1f633f12c28b4bc4b1e133712c5d349c4b1e4d3b12c2fe4ac4b16233312cb9048c4b1de73d12c319cb44b1e973512c2034944b16053912c339ca44b1f61140d5889618024225ba129f09610825c2586209b096144e4c25a8129b322e84b092d2a12c348cc84b48252212c2db4f04b176d2c12c598cd04b502533bc52096804a4304b812c7d843cdd5025869c980962ec25dc4a012c7ffcff8b0bb52fe2c217cdf8b1e5f27e2c357cef8b08d72be2c28bccf8b0d6f23e2d5124f78b2b3b2de2c34e4d78b08e12f7c52f163ffe73c58bee94f16184e63c5848b90f163efe7dc5bfa48597abb8b1fff36e2d27149b8b17073ae2c7a9cab8b08d732e2c58dc8b8b1f373fa45e716156a59c59b579a7165d5e65f0a4e2c79c4e38b0d2328e2c7ffcc38b70c520e2c799cfd8b16e72f62c7f9cdd8b0d172762c325ced8b0a972b62c77c4cd8b08092362c2ed4f58b50812d62cbc4cd58b0a2b2562c33ece58b1e7d2962c7eecc58b0a7b2162c5f2cf98b162b2e62c5eacd98b16fb2662c24ece98b1f632a62c28b4c98b1e132262c5d34f18b16232c62cb904d18b1e972462d8a8419cd70c58600943163ce260c58691903163ffe7f45a8a297d163bc26f458ff093d163f0e77458ba395d16138e6745851391d162e4e7b4585da96d16a1026b4586a392d163cfa73458fdd94d1610f66345853d90d162f967d458415975162c566d458b7d935163eb67545849d955163ec665458f6a91516145a79458ba6965162c2a6945846392516158e71458afa91202a28b1fff30a2d0914828b6a453f22d9914bc8b7a453722c2ed49c8b085f3b22c357cac8b5ef9058f5991612fa464586df93112f48b1fff2d22dc914f2096a458577929162c3e4c44b922d7d24a48b) (ReplayFast.packedGroup 6 0x618d8540906361b027e8d8ef897a3610126e8d904993a36b51a0ce6bb46c5ff4f6e9568d869199a36f5ea468d845e9ea363f06540cad46c5a94d51b092d2546c2944e51b6e0d2946c7a5cc51b08852146c7834f91b53f52e46c24e4d91b17a72646cf2cce91b1fbb2a46c31ecc91b0a7b2246c5f2cf11b0a2b2c46c58acd11b16ab2446c5eace11b0c1b2846c2cecc11b16fb2046c201cfe1b08ab2f86c33ecde1b093b2786c3384ee1b6b0d2b86d4204ce1b0ce52386c2a64f61b0c992d86c22a453d96b0d8b5292c36125a730d869194c363ec6630d8f5e90c36194a7d0da886974363eda6d0d8454934361532750d844c9543619ca650d8542914366ed2790db97a9643618ce690d8f26924365c82710d940d8779aa21b0a513086c2ba4821b6c393f06c28e4bc1b0bd506285b8362d4a4e0d84969d8361a46560d8528998361b0a460da2069e836a26a5a0d86709a83615324a0d864c9c8368862520dbde0988363ec6420da01a9f0362f965c0d859d9b0363eda4c0d845e9d0362f3a540d8b3e9903668561622a206c5a94f01b092d2c06c2944d01b178d2406d4204e01b1e7d2806c5d94c01b1fbb2006c21ecffeb0c7b2ffac5f2cdfeb082b27fac28acefeb0b3b2bfac5feccfeb08ab23fac33ecf7eb1de32dfac3384d7eb162325fac300ce7eb361f064c54fd62d4a63f5849690fd614a27df5b150977d613ce6df5b57a937d68dea75f58bc6957d6a10265f58f3e917d619ca79f58fdd967d610f669f5863d927d62f9671f58415947d6145661f5859d907d615567ef58fad97bd62ff66ef5845593bd619c276f5854c95bd6193266f595058a7b28deb0d233d7ac7d8cb5eb393b0b7d5abd62d7a4af58ba6894e2e5eb0d23297adf9243cf962f5860090bd63ce27cf58b52973d6baea6cf58402933d619ca74f586c2953d6150a64f58f42913d6be9278f58ef0963d63fc268f58fc3923d62c8e70f584e3943d6164e60f58453903d61b0e7f758f4397dd651a66f7584c693dd62c1a77758bfe95dd6146267759c0a91dd614e27b7584c196dd62fa66b75851992dd63f26737585a994dd6119663758fa590dd67b261f42bebac7fd4e9315d7586009b5d6125a4d7592499d5d69b6a55758af2995d6102a4575850a9e5d63c8e597585e79a5d615de49758b0f9c5d63d0251758bc0985d63f5a4175b6f29f9d641265e758f379b9d62d4a4e7586919d9d614a25675a7da999d691ca467597899e9d6a7125a7590409a9d614564a75a5429c9d6796652758455989d63ed64275867d9f1d62ede5c7584fb9b1d619c24c75849c9d1d6153254759b57991d6c542447586349e1d6d70a5875868f9a1d61a2648758f119c1d63ec65075863c981d62df640759b199fed62f965fb596119bed61b3609e4a7dac348cef6b17ab2bdac29accf6b17cb23dac24acf76b1fbb2ddac77ecd76b167d25dacf2cce76b1f6329dac5af4c76b09f721dad00d4fb6b176f2edac24e4db6b62a1068f536d6412675b5a65a956d6a10265b59789916d6a26a79b58515966d63e7669b5afa4926d6180271b58f38946d6125a61b58ef0906d63fc27eb58fc397ad62c8e6eb584e393ad6164e76b5864095ad6130266b585f891ad6d3a27ab58b0696ad6e56a6ab58fb692ad6c26a0d46b95ac2944a56b0d47315ac3384856b57353e5ac2a64b96b0939365ad554451654cb586009d2d63ce254b58b52992d62eca44b5b5f29e2d6516658b58ef09a2d63fc248b58fc39c2d62c8e50b584e3982d6164e40b586409fcd613025f35849c9bcd658264f35a89a9dcd61a8e5735849699cd614a2473586709ecd615325b35864c9acd69a6a4b35b05c9ccd61b3a53358bce98cd6118e43358b3e9f4d6c5425d35863d9b4d67e1608a6a69ac24b4ea6b1e7d2a9ac7eecca6b087b229ac5f2cf26b082b2c9ac2cecd26b1f5b249ac7db4e26b161d0f6a544d67e2608aab09ac5a94826b091d3f1ad4524bc6b08c7371add7449c6b09393b1ac2e94ac6b28b3331ac2994ecf146358b309e8d6d46a5a358fb0859bad46b6951391a528d614ca4964b91ad8f54b86952358b38988d6124642358fff9f0d6191a0954ae1ac7d84f0696c358bfe82b0a986b17cb3a1ac28aca86b17ab321ad239457e54435b5f297d22f06b16a52c1ad3f54d06b08c9241ac3324e06b1e71281ac351cc06b253b0b84500d61a467fd58fdd97f563ef66fd5a920859f29fab0d472fa45df56158657d58f1699f56124647d584fe9ef563bfa53d4adeac78b4d7ab092325ead46e4e7ab15fd29eacf47c1b5963d58b5290f5613ea7dd5a5f297756100a6dd58b3293756b02a75d58ff4957563d0a65d586c291756150a79d5bd6a967563ec269d58b3892756edaa71d584b8947562ee261d5868790756149e7ed586b097b563cc26ed5960093b568f2a0d2ebb6ad3354adab161f336ac7c3c8dab6155068f5eb562ce25ad586b89ab563ee24ad58ba79cb563d1e52d586b098b563cc242d596009f3563f265cd58bef9b3562fa66914a66ac2004e9ab09232a6ad0154c9ab4355226ac7e3cf1ab1f972c6ac243cd1ab0c4f246ac3584e1ab1e61286adae54c1ab168f206ac7c04feab08e32faac260cdeab16b127aac214ceeab0a532baac794cceab0c5323aac594cf6ab09532daac2dccd6ab0acb25aac59cce6ab09a329aac2ae4c6ab1625057c50d5610027d55b2aa975563d9e6d5586b0935563cc275558f1f95556cf2a1f00b2aac20048aab0d613caac7984b2ab1f0134aac5e4c92ab1f9338aac5f4ca2ab451530aac5ff482ab08013f2ac59c4bcab1e2d372ac248c9cab0bff3b2ac5ffcacab1fff332ac35848cab1e613d2ac28c4b4ab1f01352ac5e4c94ab0a53392ac7e4ca4ab1653312ac79cc84ab1e0b3e2ac5c2cb8ab098b362ac252c98ab0acb3a2acf64ca8ab1f43322ac2b0c88ab0b1d3c2ac2374b0ab16ed342ac7bb490ab1775382ac21e4a0ab0ae3302ac5a241719405584009fe563d0e5f9586c39be561ac24f958f309de563e025795856399e562f26479585189ee562d62)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ab364ec306c993b095b3a4ec2ceca93b09bb324ec5bec893b0aab3c4ec79acb13b176b344ec5fac913b099b384ec296ca13b1f5b304ec5fec813b08ab3f8ec5f6cbe3b1f9b378ec24ec9e3b7eed3b8eddbb4ae3b1e6d338ec24748e3b0bad3d8eda874b63b08c9358ec5d94963b15cd398ed2394a63b1de3318ec799c863b17673e8ec7f9cba3b0c97368ec2a049a3b0ce73a8ec5c54aa3b6de5328ec5d548a3b0cbd3c8ec94e4b23b0da7348ec34e4923b1705388ec3434a23b0a03308ec779c823b1fa73f0eceedcbc3b17d3370ec30cc9c3b1f933b0ec254cac3b0c8b330ec36cc8c3b2eaf3d0ec36b4b43b1e29050c5a8762d4a4a1d86169c876f83a521d85b2988763bc6421d8fe183432f83b0c012e0ec79c4d83b16a5260ed8fb4e83b0a812a0ec3604c83b1df1220eda074f03b0d452c0ec2994b0f1681d8b529207614a2701d8ef19407613ca601d8b8a90076dbca7fed8eea97fb6d9ca6fed8baa93fb63c6a77ed8f8895fb6e7da67ed868691fb63d867bed850196fb610ba6bed843492fb615b21e58b9f6c29445ed153ed8b94859e2c7db0c0121f6c79c4fbdb16a52ef6de3a4dbdb1de326f6c2794ebdb17492af6c5c24cbdb51ed22f6c2504f3db17152cf6db794d3db175524f6c78d4e3db239130f6547b6768a0c00b0f6c365483db0be9042e5fbb618025eed84969bbb6102a4eed850a9b792eddb092d2b76dabb4cddb17672376c355cf5db48e52d76d5db43ed96aed849692bb6f9da72ed8f3394bb62cae62eda47290bb6eeda1f6cbe76c3004b9db092d3676d03b499db0dc93a76c2f24a9db1ea73276c5a0489db086d3c76d2394b1db0c2d3476c5c5491db6de53876c5d54a1db09353076c78d4107140ed84969fdb63eda5f6dbbb69bdb691ca4f6d864b92db2eedb676d2bb6de3a45221676d8b5291db6b6da7b6d85b28a442b6db291135b6d28d42d494b6d86009cdb62d4a536d849698db614a2436d8bb29f5b619ca5d6da4729b5b63bc64d6d8ff39d5b61502556d86c0995b619ce456d8b7e9e5b63c06596d850e9a5b61806496d86709c5b63f4e516d8f4b985b61532416d86829f9b61b4e5e6d9f0d9b9b62eba293aa736c3004ecdb1e712b36c5a94ccdb092d2336d3634f4db74ad2d36c238cd4db178d2536d4204e4db1e7d2936c2324c4db0cc92136c2594f8db17652e36c3394d8db1fbb2636c21ece8db0c7b2a36c29ecc8db17cb2236c20acf0db0a2b2c36c58acd0db17ab2436c306ce0db0c9b2836c256cc0db0b3b2036c296cff5b17fb2fd6c33ecdf5b093b27d6c778cef5b1fcd2bd6db2b4cf5b170923d6c2904f75b16412dd6c2744d75b15d125d6c799ce75b1fe729d6c325cc75b0a8121d6c369cfb5b17052ed6c339cdb5b71ad26d6c7db4eb5b1e032ad6c300ccb5b1fa722d6c7a5cf35b0c0d2cd6cf86cd35b175d24d6ccc3c3bcd71ad8496946b6175a61adbe56906b6197a7ead8ef397ab63fea6eadb55693ab63d2e76ad8bae95ab6661e66adaae091ab618ce7aad8afc96ab62f3a0bf8b556c24b4955b16233956c5c54a55b179d3156db794855b0935051c5f2b62eaa5cad8b8a9b792d95b0c012656d9f943ce174ad8b52952b6b25a64ad8402912b619ca78ad85b2962b63ce268ad8b52922b6c65a70adafa4942b63cce60ad8bb3902b63fce7f2d864b97cb63be26f2d840493cb61b4e772d867395cb64a76672d869c91cb6e5ea7b2d972096cb6c5426b2d9b0d92cb63d2e732d84c294cb67c361fa6b196c7e1c865b16473e96c271cba5b0b273696c221c9a5b0d473a96ca2ccaa5b0d393296dcbd48a5b79c504635e4b65d5e226eac96d28b4d25b15e52496c791ce25b1f672896c2f3cc25b0aef2096c587cfc5b17b72f16c34e4dc5b1e6f2716d58b4ec5b4fb52472558b6a712662d9040918b6950a7a2d9e59968b62ede6a2dbce2827da945b622d3916c5c1ca45b1ea7221a588b6ad9a422dab469f0b61a465c2dba169b0b63ec64c2da9dc85beae85b16a52a16c22f4c85b167d2216c7eecf05b17cb2c16c5eacd05b08072416d5734e05b73cd2816c2324c05b0cc92016c5d94ff9b6be52fe6ca2ccdf9b1f8727e6c591cef9b09c72be6c2c9ccf9b088723e6c229cf79b60b92de6c351cd79b093925e6dbfe45c8173cd91f994f36410263cd8fc390f362c8e7dcd84e397736164e6dcd86a393736158e75cd8afa984d2ab9b1e7132e6c5a948b9b1e673ce6c5d9cb39b1fe734e6c325c939b1df138e6c2024a39b0da730e6c7a5c839b0ce73f66c34e4bd9b62a13766d01349d9b2e413b66c2594a29156cd8f1699b36125a46cd86919eb36bb1a5acd85159ab363e764acd867d9cb364a7652cd8fb698b3611da42cd8f3e9f3363f765ccd843d9b33614f64ccd8be59d336105654cd8b159933615b644cd8b7d9e336100e58cd8fad9a3363f3648cd849d9c3363ec650cdb0a698336cc9a40cd8f119fd362c465f4d84219bd36183a4f4db4a69dd36d7ca574d8f3399d362ece474d8ff39ed36192e5b4d86d39ad3619ce4b4d8ef39cd3618ce534d869c98d362e0a434d85069f536776e5d4d8be99b53618664d4d8fc99d53612a6554d8645995361b66454d86d69e5365d5e594d86b483062d29b0c0124a6c79c4e29b1de128a6c7f843da9614d8b52905361a467e4d8516979362e266e4d84f293936ee4a764d8b23959362ece2080b326c30048c9b1e713d26c5a94b49b08c93526c3324949b09653926c5d94a49b404d3126daf94849b1de13e26c7f84b89b1f873626c591c989b09c73a26c2c9ca89b08873226c229c889b28b33c26c351cb09b09d53426c34e4909b6ff93826c2734a09b2e413026c5af44181404d8f339fe362ece5f8d8ff39be36192e4f8d86d39de363d2e578d867399e361a72478d8f829ee363c1a5b8db1509ae3613ce4b8d8ba69ce362d7a538d8f8998e363e06438da0f49f636776e1de6aec6c348cdb1b0c7b2bb2536361802758d8f38956363fd2658db17a916361482798d8b20966362c12698d8f33926362ece718d8ff394636192e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77038be995c0e3f266703868591c0e11167b0385a682bd2b60715df3581dcc0c96070d3933e45cc0efa061f76a981c7d74c607098b2181ce86c1b157d0384969740e3cfa6d038fdd9340e10f675038be59540e1056650384ad9140e1676790385559640e3eb669038bfd9240e2eaa7103b17e87db2a2070c013081c79c4820716a53f01c24b4bc070d233701dc7749c07167d3b01c7eecac07087b3301c31ec8c070a7b3d01c5f2cb407082b3501c28ac9407162b3901c2f2ca40717ab3101c27ac84070c1b3e01c596cb807095b3601c2b6c98070b3b3a01c5beca80708073201c2aac880717eb3c01c7d6cb00716bb3401c5fec900708ab3801c5baca0070cfb3001c7e6c8007093b3ffec7d8cbffb0be337feda5f49ffb09393bfec34e4affb0ba533fec7e948ffb49dd3dfec7db4b7fb08ed35fededf497fb64fd39fedf7f4a7fb0be131fec5f8487fb0ca5061c5f7f62d4a5dfd84919b7f691ca4dfd8baa9d7f699fa55fd855a997f6112a45fdb17e9e7f6156e59fd9ddb9a7f6194a49fd8be99c7f63fa651fd8619987f613ca41fd8fc99fbf618a65efd84a99bbf63d8a4efd84659dbf6196656fd84b999bf613e646fd8b5b9ebf613465afd842a9abf63ffa4afd85189cbf6122a52fd8694821e2c5fb092d217ed5b94f9fb70412e7ed2694d9fb161d1788533f618ee74fd8efb953f611527040b27ec5a9489fb0bd53c7ec5d34b1fb6f3d347eca86491fb4edd387ed2394a1fb0aa5307ec30b481fb09e53fbec7c4cbefb1ec337becff249efb1f553bbec7874aefb49a533bec2adc8efb0a5910c55edf618025b7d8f389adf62d4a4b7d85639cdf617ee537d853b98df691ca437d86529f5f65b125d7dab729b5f6eaca4d7d84549d5f63d42557d9dc8995f6e082457d8bca9e5f62e12597d8ba68f3f2d2fb1e2d24bec24b4e2fb407d28bec7b5cc2fb0ac720bec7db4fcfb48e52f3ec23b4dcfb427d273ec5d54ecfb1f5f2b3ec2ad4ccfb36af233eccc7cf4fb0dad2d3ec3254d4fb63f9253ec2154e4fb2eaf293ec5854c4fb487d053b509f62d4a7c7d8ba6971f6185a6c7da76e931f6154a747d8f89951f613ca647d8f61911f67f92787d8faa961f63c3a687d95a08862a90fb0ad5383ed5b94a0fb7041303ec7e349349407d8f389fef62d4a5fbd84969bef6887a4fbd8fb69def611da57bdbb1e99ef6f97a47bdaae09eef6d37a5bbd85ea9aef689024bbd8b0a9cef6d29a53bda47298ef62eaa43bd856a9f6f63f1a5dbd8f669b6f62e124dbd85529d6f63e2655bd84f2996f63d8645bd84219e6f63c3a59bda4d287adad37b3bb724dedbcf4e37b0d0528ded2394c37b6ebd20dec31dcfd7b70412f5ec2aa4151d6ebd8b5293af62e9a76bd950c95af6185a66bda76e91af6154a7abd8f8996af613ca6abd8f6192af6108672bd9fe494af63d6e62bd8faa90af6aaa21e1cbe5ec78b4b97b0923365ec5f4c997b1fd33a5ecd86ca97b1f93325ec314c897b17933c5ec58ccb17b0d0b345ec222c917b0c8b385ec232ca17b0d33305ec36b4817b09a33f9ec5a54be7b7b3d379ec30049e7b1e713b9ec2f84ae7b1fe1339ec26048e7b363104635ecf6125a5b3d86919acf691ca4b3dae9e9ccf63c26533d8ba698cf61846433d863b9f4f6143a7040ae9ec2004da7b1671269ec5a94ea7b17ff2a9ec30b4ca7b4edd229ec2634f27b08492c9ec2a94d27b09f1249ec2d34e27b1f13289ec7f44c27b0ac5209ec7a24fc7b0c112f1ec7c0cdc7b1f01271ec2ac43de9763d8400958f63c5a663d8b82918f6776e7a3d8be9968f618666a3d8fc9928f612a6723d8bc9948f61916623d86d9908f613e67c3d9757970f61b5a6c3d850c930f61832743d8b4a950f616d2643d91d782952887b0c013c1ec79c4b07b092d341ec2724907b0bc9381ec5c1ca07b0b81301ec8b8c807b48e53feec5e54bfbb51dd37eec5c149fbb0ad73beeceedcafbb174d33eeca8648fbb0c2d3deec22d4b7bb0d3535eec5c2497bb089139eec2354a7bb084931eecc7f487bb09590bcb5f776a3ba2a40aeeec5f4cdbbb0c3326eec7e4cebbb09532aeec5e4ccbbb0c8b22eec36ccf3bb2eaf2ceec2864d3bb364f060c527761a722492b8eeda3741a4551dd9b5798776e93241dd975798fe2fdbb0c772f6ec5adcddbb0d05334853b763ce276dd929d95b762e1266dd96998a8628dbb0c013d6ec79c4b5bb0d23356ec290495bb1641396ec5824a5bb1e67316ec5d9c85bb1fe73e6ec325cb9bb0a81366ec360499bb1df13a6ec2024a9bb0ce7326ed44d489bb20933c6ed6174b1bb48dd346ed6bd4409548dd8b529c376125a50dd8691983762cfa40dd8fdd9fd7610f65f5d863d9bd7614f64f5d8be59dd761056575d851599d762c56475d85e59ed762f565b5d860d9ad7612b64b5d856d9cd761676535d8b7d98d761556435d8fad9f5762fb65d5d8fcd9b57612764d5d8fb69d5763ec6555d847699576fcba455d8b329e5761a1a595d8b529a5761b86495d86c29c5763bce515db0ce985761b4e415d869c95692fcbb1e2d2f2ecdf9cdcbb445d272ed2674ecbb545d2b2ec3434ccbb0843232ec779cf4bb0c672d2ed5704d4bb1605252ec5f4ce4bb0c33292ecd86cc4bb1f93212ec254cf8bb09e72e2ec8a2cd8bb0c8b262ec36cce8bb454d06d3551761a72645d9ac48369a88bb16a53c2edadb413c9585d8b529a1761a46485d848e9c176157a505d8b3e981763f76405d8be59fe762df65f9d84039be763ec64f9d86529de769b3a579d8ef399e76e932479d84f39ee76d8725b9dafe49ae762e9a4b9d86d39ce763d2e539d940998e763e26439d8f829f67618ce5d9d8f819b67683d255c0a6cec34e4eb3b0da72acecdcaccb3b0abd22cecb724f33b1fbb2cced4434d33b17cb0b55526762d4a719d84b2946762b9a619d8b3e9067643a63422bf4ec3004bd3b16a5374ec78b49d3b092d3b4ec5e34ad3b6cad334ec824c8d3b1e7d3d4ec7eecb53b087b354ec31ec953b0a7b394ec5f2ca53b082b314ec28ac853b162b3e4ec2f2cb93b) (ReplayFast.packedGroup 6 0x65138fdd9144e10f679138be59644e105669138bd59244e3eb67113856a9444e3daa611384c69044e3f1a7e1384089784e2e126e1384249384e2ce276138fb79584e776e66138be99184e3fa67a139b0d9684e3f266a1386299284e174a72138b199484e1a66621384f89084e3fa21e88be09c5af4b827174d3609c59f498270d353a09c7eeca82717cb056d5904e2ce2441384969e04e1246581386919a04ebec648138fc29c04e108a50138fc39804e2cae4013ad7a9ff8ed7ca5fe3a6b19bf8e3ec64fe3b1529df8e18de57e3869799f8ed1c647e38f3e9ef8e3f765be3843d9af8e2f964be384159cf8e179653e38b5598f8e2f5643e384b59f78e11d65de384f59b78e18364de384ad9d78e167655e38fad9978e3eda45e3bf719e78ed54659e38f819a78e108649e385279c78eab8251e38b589878e2fa641e396c882be2fdc70c012f71c79c4ddc716a52771c5d54edc758e32b71c7af4cdc70ca52371d738cf5c71e992d71d1d8cd5c709412571d3d8ce5c70c012971d3b74c5c70b912171c7d24f9c71fa1051c5738e18026ce396b59338e3fb274e3861c9538e119a64e385d09138ec33a78e3842185fa2b1c771230b525a38e100a48e38b029c38e149e50e384219838ed54640e38f5e9768afec7098d1c0a57d8ed8c637f6b7b1c2f5454814f638f669dd8e119a576384ea99d8e2e221708a3b1c2c44f6c70b150f6a56d8e3ce26b63869192d8e3d9a7363868994d8e2e266363846690d8e13aa7d638b849758e2e223d6ab6b1cb6dc2e954d639f8985f6aeac708012ab1c59c4cac70c3122b1c7f44f2c709f12cb1c58ccd2c71e3324b1c7e4ce2c7165328b1c274cc2c70a5320b1cb98c3e017e638f169798e8cc66e6386569398e2bfe76638fbb9598e3e0a66638bae926628cc76a633d31c33dcb4c751dd069f5a98e68a64a63b1fc9c98e3caa5263ab4c986a2c4c716150f0e5098e16767c6390e9859f2b8c71ebd172e5b18e2ce24c638b529d18e1246546386919918ec64644638f869e18e111a586384e39a18e3bae48638f8f9c18e2fbe5063b5f29818eb5ea40638fb19fe8ef9465fa38b3b9be8e2e0a4fa3b1519de8ed54657a3846f99e8e112a47a38f5e9ee8ebb465ba384c29ae8e2d0a4ba38f479ce8e2e9e53a39f0d98e8e2d6243a38be99f68e4fd60cf4aed1c79c4db4716a526d1c24b4eb47167d2ad1c7eeccb47087b22d1c31ecf34717cb2cd1c20acd3470a2b24d1c5eace347095b28d1c2cecc3471f5b20d1c33ecfd4717552f51c7db4dd470c232751c3074ed471ed52b51c2b54cd470b892351c7b34f54717092d51c2a94c3396aa38b5292a8e2e9a72a3a34194a8e154a4edcb151c7c0c85470843386c5f28e2d4a5ca384969b28e1b0a4ca3be819d28e2d7a54a38ba69928ed5ea44a38b3e9e28e663258a39e8c9a28e185a48a3950c9c28e154a50a39d989828e10f640a3ab729fc8e8d065f238be59bc8e10564f238f619dc8e2cb65723859d99c8e155647238fad9ec8e2d765b238bfd9ac8e7f924b238fb69cc8e3eaa5323a4d287872c64716a52191c348cfa4752432e91c5d5cda470d472691c267cea47171f2a91d6bd4ca476be52291c7d8cf2470be32c91dc30cd24751232491c7edce2470d853e815448e100261238b529048e12467e23869c9788e2e0a6e239ddb9388e2fa676238fe99588e186666238fc99188e18a67a2384a99688e2f266a238b199288e14e6722386b99488e1916622384659088e12e67c2384859708e1b666c2384d19308e3d7a74238b3e9508ecf8664238fdd9108e2cca782384c29608e1b8668238be59208ec33a702384479408e12b660238f669008e14627fc38ffe97f0e3e8a6fc3843c93f0e2eaa77c39e2c95f0e2c525b94b3e1c79c48f8716a53de1c78b4b787092d35e1c59f497871fbb39e1c21eca7870c7b31e1c29ec878717cb3ee1c20acbb870a2b36e1c58ac9b8717ab3ae1c256cab870b3b32e1c7d6c8b8716bb3ce1c33ecb387093b34e1c5d5493871f6d38e1c23b4a3870dad30e1d9b0c83870c233f61c3074bd871ed53761c2b549d870b893b61c7b34ad87370b0b8459b0e2ce246c386919eb0e3e065ac38f099ab0e3d864ac384219cb0e9dba52c3861698b0e129e42c384249f30e131a5cc38b589b30e1ad24cc384f89d30e103254c38b7c9930e3fa244c38fe49e30e157258c38f0e9a30e3ffa48c38b0a85dd2e1871e712861c5a94c1871e2d2061c24b4fe8716bd2fa1c5d34de87167d27a1d3b74ee871fbb2ba1c21ecce870a7b23a1c57c4f6870aa52da1c5f2cd687082b25a1c58ace687468329a1c596cc6870adb21a1c2cecfa8716bb2ea1c7e6cda87093b26a1c370cea871ec32aa1c210cca873fc922a1c7db4f2870c2d2ca1c2794d287094f24a1c7d54e28708ed28a1c7874c287160520a1d5704fc871fc92f21d5544dc8717d32721c30ccec871fb72b21c7e4ccc8709532321c34e4f4870c8b2d21c36ccd4870dad2521c2064e487171d050c5490e2d4a624386919090eb5067c4384029710e2cca6c4384c29310e1b0a744386e19510ef5ea644384919110e17c67843a3419610e9b0668438fbb9210e18ee70438b5b9410e14ee6043855a9010e14627f83bf6e97e0e112a6f83853893e0e1272778385d295e0e2fa667838fe991e0e18667b838fc996e0e18a66b8384a992e0e11967383865994e0e12e6638384f990e0e13467d83842a9760e3ffa6d838f0a9cbf29b070d393ac1d660cab071e3f32c1c7d7c8b0764993cc1c7974c7f15983b3489a60e2bbe498385479c60e776e51838be99860e186641838fc99fa0e12a65e838bc99ba0e19164e8386d99da0e5d5e5683860c99a0e7b5e0a18a341c5af4f507174d30ce56a0e2d4a6a838f1692a0e12467283869194a0e2ffe6283a88190a0e16fa7c838bbe9720e164e6c838b9b9320e3e4674838f1f9520ed7ca6483ad7a9120e3ec67883ad819620e17aa68838b5e9220e2e9a7083a76e9420e1092608385529020ec33a7f03842197c0e3d9e6f038b5893c0eab82))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5b2d05c5f6cd41717552505d8a94e4170b9f2905c7e0cc4171e712105c5a94f8170ca52e05d6064d8174f6330ce5302e2ce2740b8f389502e2d4a640b86919102ed1e6780b8f789602e3f0e680b85d79202e12e2700b8f179402ed7ca600b855a9002eb5e67ff3a0f997fce136e6ff39b9593fce3f7677f3843d95fce14f667f38be591fce10567bf38b1596fce2f566bf384ad92fce2df673f38fad94fce127663f38baa90fce3ec67df3845e977ce1a5e6df3844a937cedad275f3bcf9957ce18de65f3ac2c917ce2e266b32bcf9c5a94b3e71f8334f9c234493e7081138f9c3294a3e7619d30f9c7b3413a941f386919fbced85a5ef38b529bbce117a4ef38b3e9dbce18f656f3851599bce2fb646f3867d9ebce61825f32ad79c348cd5e709392579c34e4e5e7372b2979c26dcc5e71fbb2179c21ecf9e70c7b2e79c2af4d9e717cb2679c20ace9e70a2b2a79c5becc9e71e7b2279c5f6cf1e70cfb2c79d75cc3ec568f38691923cecce670f3849c943ce1a7260f38fd2903ce6e567f738fdd97dce10f66f73863d93dce14f677738be595dce10566773851591dce2c567b738b7d96dce3cf66b738bed92dce19f673738fcd94dce3ec66373845e90dcebae67d73bb39925cabae716a536b9c34349ae70d853ab9c7e0caae70c2332b9d26748ae717033cb9cd62cb2e756e534b9c2994b07149738b529c5ce110e5173867b985ce2cee4173b5f29f9ce3f065e7386529b9ce91664e73a37482792ece70b432b39cd9746e556673b539919ce138e7a738593969cea17208c6b539c59c494e709233939daf94a4e767b33139c7c3484e70c8d3e39c26fcb8e708a33639c237c98e70ab53a39c5a94a8e70d233239c5f7c88e708953c39db5a4b0e71f513439c224490e7372b3839c2af4a0e71fbb3039c5f2c80e70c1b3fd9c5becbf671f6337d9c32949f670a393bd9d9764af670ae90b3b59ece3c5a47b385ff9eecea3665bb38b969aece2bbe4bb3855a9cecedb6653b38f1f98ece6c3643b39a4f9f6ce776e5db38b8294c0adb67088526d9cd86ceb670c712ad9c29c4cb67080122d9c59c4f36775632cd9c30c4d3670c4924d9c5cc4e3672ff70f80546ce1a4661b3a559906ce100a7eb3b61697ace117a6eb38b3e93ace18f676b3851595ace19f666b3af9991aceb5667ab38b82831dab5670ab53559c5c14c3514ab3b3999caceae6652b3845e98ace3f0642b38b3e9f2ce18f65cb3853d9b2ce14564cb38b159d2ce19f654b38fcd992ce916644b3af999e2ce816658b3855a9a2cec93261a8a459c5a94e16716652859c3614c16709853221502cebe667f33a599831dabe6716a53799c7fa49e6756e53b99c2994fad15733b6168348ace670d232399d6cccd8597b33bbea8330ab66708bd172e5acce154a23a4a599c5a94e6670ca52999d6064c667709904f250cce3ce27d338b52974ce1a466d33b05c934ce197a75338b3e954ce3f766533863d914ce14f679338be5964ce145669338b15924ce2f5671338b7d944ce2fb66133849d904ce3ec67e338ba6978ce54326e338b84938ce154a5c28bb19c2004ac671e713319c5a948c671e2d3d19c24b4b4670d233519c779494670be53919c5f94a4671fe53119c591c84671dcf3e19c23bcb86709013619c59bc986777d33a19c32f4a867167d3219c7eec88670a7b3c19c5f2cb067162b3419c5eac90670c1b3819c5beca067093b3019c7d8c8067174d3fe9ca864bfa7170937e9c2a949fa77d0923415df4e2ce257d38fff99f4e16de47d3855a9ef4e10aa5bd385799af4e2de64bd38f799cf4e3f2653d3862998f4e2ca643d38b199f74e2fe65dd384259b74e19a64dd384859d74e3ba655d3becc9974e2d4a45d386919e74e17fe59d38f1c9a74e1a7249d385db9c74e6e5651d3855e9874e15d241d38fdd9fb4e5b925ed38be59bb4e2df64ed38fb19db4e17c656d3865299b4e2e7a46d3851c9eb4e11220834ad69c2004d5a716a52569c78b4e5a7092d2969c348cc5a773932169c5794f9a71de52e69c2f94d9a71fe52669c591ce9a70d572a69c773cc9a708ef2269c2404f1a7166f2c69d6bd4d1a76be52469d358ce1a71f632869d594cc1a709392069c34e4fea71fa52fa9c7bdcdea70bb727a9c3294eea71ebd2ba9cf2cccea7310123a9cf464f6a733192da9cb724d6a71fbb25a9c29ece6a717cb29a9c58acc6a7096b21a9c2cecfaa71f9b2ea9c7db4daa708a926a9d654ceaa77d032aa9d638ccaa71e8522a9c247cf2a773e90b875654e1802695385ea9254e2e9a715398449454e698261539dd49054ed5ea7e53b9719794e14d26e5396be9394e687a7653941182502aca716713329c7ffc8ca754533d29c2dbcb4a70ab53529c215494a70af33929c5bcca4a71ef33129c7e4c84a70c533e29c594cb8a716333629c334c98a7090b3a29c774cfb31545384969914e2d7a4453b5519e14e2cfa58538fdd9a14e10f64853853d9c14e2f96505384159814e2c5640538bd59fe4e13d65f93860d9be4e2cb64f93856d9de4e16765793840399e4e2d7647938fcd9ee4e12765b938fb69ae4e1a1a4b9386e1909f2e7270c0129c9c24b4c7270d2321c9d904cfb2708152ec9c3054db270a1526c9c791ceb270bcf2ac9c2bbccb27161f22c9c7a04f32717812cc9c79bcd327489324c9c824ce3271f6328c9c5becc32717cb20c9c7cacfd271fbb2f49c59f4dd273cb32749c27dced270939214955a4e2c6666938f1991a4e12667a938fc996a4e2ca66a9385a992a4e129672938b4594a4e2d9662939a29898ea85270a513e49c3384b9271f6f3649d524c99273bb73a49cd86c6481549384029924e2e0a44938b029e24e2f6e58938f279a24e11d20c98a449c5a94e1277c132849c5dbcc12775132049c2014fe271fa52f89db6d4de2716052789c3414ee271e4f2b89c7c3cce271f252389c210cf6271ebd2d89d2674d6271e712589c5a94e627167d2989d8674c6271fbb2189d5794fa2708cd2e89c5f2cda2709c52689c5eac2e1175138f389544e3cfa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77eb849d95fae3d3267ebb37591fae1a6a7beb861696fae78b26beb84b292fae3f3a1fd8b9f5c59c4a7d7092331f5cecac87d70cc33ef5c2b0cbbd7285336f5c7a949bd71e253af5c2494abd709f132f5cd7f48bd709a33cf5c5844b3d71f5912475a7ae180249eb9e599c7ae3f7651eb843d987ae2f9641eb84159fbae17965eeb856d9bbae3eb64eeb84ea9dbae162256eb84a099bae137a46eb8fc887cd2f5d7089f2d75c5a7cd5d70c2f2575d3d2ce5d709f5273654bae11521e58b175c200485d716713e75d1e2cb9d70a713675c31c499d71dd13a75c30c4a9d71fd13275c28c489d70b313c75c2c3cb1d75b6b3475c20ac91d70a9b3875c21eca1d73cb33075c5bdc81d730cb3fb5caaacbed709f137b5cbd4c9ed71f313bb5c5cc4aed7164f33b5c7c048ed70bf93db5c7c0c6f455b6b84969adae11364b6b8f3d9cdae2cf2536b84bc98dae143a0902a1b5c348cfad70d632eb5c2d8cdad7313326b5d2394ead72a870fdd555aea2d6656bacb5915ae2f9e796b86779af92b2d7716b34b5daf9492d7678b05975c5aecf161fdea8b5c36dcc2d71e7735f2505ae2d4a7e6ba8a282792bcd71755056a5b9ae2d4a4e6b86e29d9ae2f1a3ae2ab35c5a94ccd717392736519ae14221f98bd35c78b4b4d7646b3535dbaac94d73d933935c324ca4d708cb3135c2b2c84d727e73e35c7e4cb8d716533635c286498d71e0b3a35c5a2ca8d7222f0b3a591ae1002446b8f169e1ae1246586b8efe9a1ae2ffa486b84fe9c1ae1b5a506b8645981ae2d16406b8f459feae3f265fab8b299beae16a64fab84e99deae116657ab8b5999eae3ee647ab8f059eeae12965bab85659aeae1aa64bab860c9ceae143253ab9ec998eae134643abbe559f6ae19865dab84099b6ae14024dab86909d6ae18ca55ab8594996ae17320b50a2d5c59c4f35709232cd5c5c34d3571f0d24d5c2234e35716c728d5c7cfcc35709bf20d5c35c4fd571f712f55c228ce1556eab8f1693aae158676ab84a595aae1a9666ab8ba591aae3f267aab862996aae12a66aab864592aae121672ab86d994aae1b5a62ab8b3a90aae17da0a18be55c2004b95774ab3655c7c0499571f410f3a5d2ae100254ab8f16992ae198244ab85f68ba4af1571e2d2c55c5e4cd1570c8b2455d692c1b5970ab8f16942aef05660ab8efe902ae2ffa7f2bb61597cae1b5a6f2b97a993caea656772b86b495cae1832672b8b5991cae1b667b2b8fc996cae12a66b2b9aa192cae1866732b8618829c2a6575e2b3195c7e4c86570d0b3e95d54ac2fbd5d2b8f9d9b4ae77024d2b85159d4ae10d648e4aa95c78b4ca5716832295c2bd4f2570ab12c95c23d4d2572c012495c2274e2570c312895c3064c2570a712095c36ccfc5709530619578ae10026e2b8f16938ae2fa6762b8b59958ae18e2662b8538918ae18327a2b8618968ae3e3a6a2b844e928ae16d2722b8f80948ae10a6622b8629908ae17a67c2b8585970ae11ea1eb0b615c322c98571f933a15c5f4ca8570a713215c30c4885746d90bef5e0ae3ffe582babe59a0ae1aba482b97a99c0ae2eba502b8645980ae3f26402b8be99ff2e19e65fcb8f059bf2e14e24fcb8b3a9df2e18620d14abe5dbb2ccf97174f23e5d2f2cf7971e832de5c35a4d7976d63342552f2ee49673cbb42594f2e9b9663cb8fc990f2e2fa67dcb8b599772e18e26dcb867c830629b971e2d3ae5c5e4cab970c8b32e5c36b48b975a4b3ce5c7accb3970db334e5c314c9397095338e5c242ca3970c3330e5c25d483970c713f65c30c4bd970cb116005bb2e3ef24ecbaa659db2eee9656cb850c99b2e2d6646cb8f599eb2e1b665acb8fc99ab2e18a64acb84a99cb2e2c9652cb848598b2e186642cb8ba59f32e12ea5ccb86389b32ed0964ccb86189d32ecdb21782aa65c78b4c99760cb2265c7e4cf1970d0b2c65c5f7cd19716832465c23d4e197684b2865c2274dac560cb8f169032e2d667f4b84a597d2e18326f4b8f8e9a12a9e97630b27365dd2e3c5a574ba2a599d2efa96474b86d69ed2e17da5b4b8b3a9ad2e3c164b4b84859cd2e3f26534b862998d2e2c96434b86a59952afa970c8b2ea5c2a2cda971f9326a5c314cea97094b2aa5c792cca97178334255152e3c5a794bb0a59652e1b5a694b86459252e8db2714b8fc99452e18622154b0a5c78b482970bed3f25c24a4bc9716753725c782c9c97090b3b25c7e4cac970c533325cb0048c971fd33d25c2ac418e15a4ba22582002d4971e2d2525c2bb480b1724b84009492e3c5a624b84a59092e2e967c4b8fc99712e12a66c4b8bc99312e1916744b86d99512e1b5a644b97a99112e1832784b850c9612e12d2224eb425c7d0c909708c33825ced4c5ea5504b8f169812e1296404b8ba59fe2e3f265f8b84a99be2e19164f8b86d99de2e1b5a578b97a996872cf173bb723c5c5f4cf7170a332dc5d07a4d7171f9325c5c2d4ce7170c8b29c5c232cc7171f4b21c5cbd4cfb173d933bea5762e2d4a6d8b86428a49a9b1755c13ac5c5ac4ab17098330f15962e3c5a458bad459e62e2d1e598b8bfe9a62e1462498b85389c62e2fa6518b85199862e3f26418b85a99fa2e14165e8b86459ba2e11964e8b8fa59da2e2f6a568b86d699a2e7b26468b85619ea2e2dda73e8ad45c78b4d51709232545ceedce51717d32945c7f4cc5170a332145c7e4cf9170c532e45c2d4cd9170a732645c322ce91708cb2a45c25ccc9171f4b2245c36b4f1173d932c45dbc2cd11709832445c320ce11716b92845c243cc11709a32045c5ff4fe170a312f85c7d143f716f0b8f1693c2e1986770b857687d0aae171e2d3385c248c8e170b7d3d85c7df4b6171e3f3585c7b3c961751e31ddb5cc2e7b26530b8fc98232ac617092d2185dfa74fa1746dd2e85d6b4cda17166d2685c79b4ea17091d2a85c2eb4ca175c592285c824cf21776332c85d0cccd2174c0b2485c351ce2170d232885db0b4c21708bd2085c59f4fc171fbb2f05c21ecdc170c7b2705c5f2cec17082b2b05c28accc1717ab2305c256cf417) (ReplayFast.packedGroup 6 0xc01277dc79c4edf717092b7dc3134cdf7773b237dc778cf5f709412d7dc7b0cc3d96afb8b5292bee1a8a72fb85b294bee2eca6634b17dcbabc183142fbb27d8f86af9f70a712e7dc31c4d9f717d1267dc20c4e9f71f312a7dc32c44b0164fb8be9913ee186678fb8fc9963ee12a668fb8645923ee1b6670fb97579e2aaa1f7676305ac583ee2ec21f06a07dc5d841aed7f7b8f3897dee2d4a6f7b869193deed7ca777b8fb195dee8be609e4b3bdc27d48ef73bb705975edee93b60a6eadbdc7eecd6f717cb25bdc306c64a1737bbeba82cbaa6f71f61061758dee93b6087ea1bdc85b418017d7b8f38975ee2d4a6d7b8691935ee2ffe757b8f3e955ee3f76657b843d915ee2f96797b8415965ee1796697b8bd5925ee13d6717b860d945ee15b6617b8b7d905ee3cd67e7b852d979ee3eb66e7b864f939eef8f6767b849c959ee1a72667b8407919ee12ee7a7b8452969ee194a6a7b9eaf929ee2e12727b8fb1949ee3e52627b8626909ee2e223e54be3dc79c4b8f7092d363dc5ffc98f751bb3a3dc25dca8f7407b323dc5c2488f717493c3dc3524b0f70c0d343ddd74490f70adf383dc32f4a0f708b5303dc7e74f375407b86009feee1a465fbb8bff9beeefb764fbb8fb19deee189a57bbbb9d99eee128247bb9f2a9eeee13d25bbb8b889aeee19324bbb8f4c9ceee154253bbb15098eee15be43bb865e820e2fb770d232eddc5ffcdb770b1326ddc5c4ceb770c0d2adddd744cb770adf22ddc2ba4f377225d0f8c566ee180269bb84f4926ee10ba71bb84d083262a3771e7130ddc5a9483770d233f5dc7c14bd77175d375dcb08c9d7717093b5dcf904ad770c01335dc5ffc8d770c4d3d5dddcecb5770941355dc788495773a63395dc594ca5771dd3315dcf954857708113e5dc5c44b97708d1365dc2d4499771e993a5dc2ad4a9770891325dc2b7c89770cbd3c5dc2fa4107158bbbdf287e22d177092d245dd6bd4e1771e7d285dc7eecc17717cb205dc2cecfe771f6d2f9ddf4ecde7717ff279dd4cec193d773b8626947b2ae770c01339dc31348e7751ed3d9dca82c55c55b3b959c9acee63ea0c98a59dc5a841281733b860698fe2a67717ff319dc20fc867717f52a9d5f4ee2ffe5d3b849c9b4ee1a724d3b84079d4ee56be0976aa9dc5ffcca77793b229dcecfc15bd793b8496964ee3cfa693b8fdd924ee10f6713b8be5944ee1056613b85e5904ee2f567e3b8b2d978ee15b66e3b861d938ee1676763b8555958ee3cd6663b8fad918ee2ff67a3b8fb6968ee110a6a3b8f38928ee2d4a723b8691948ee2ffe623b84de908eeffb67c3b84bb970ee2eba6c3b9611930ee2e12743b9f20950ee2ffe643b8471910ee189a783b9987960ee3bc6683b8f01920ee7c360d8eb81dc7e4ca0770953301dc232c8077174b1c4b5ff6e3ce25fdba6ed9bf6ecfb64fdb8b849df6e2e9257db86a4822d2cfb71e7123edc5a94f7b70d232dedc57c4d7b73e4125edc3004e7b70d2329edc368cc7b70c4d21edc2b34fbb751ed2eedca82cdbb73aed04a05376e180275db8bca9576e134265db8630832628bb749db3cedc2e14b3b7172f34edc5abc95d549dba0ed9c76e3f5e51db85df9876e11fe4aeaa0edc24b4fdb70d232f6ddebacddb76b5b276dc35b4edb70a3d2b6dc358ccdb70b63236dc77bcf5b717ad2d6dc31b4d5b73133256dd0dace5b71fbb296dc21ecc5b70c7b216dc29ecf9b717cb2e6dc20acd9b70a2b266dc58ace9b717ab2a6dc79acc9b70a5b226dc7d6cf1b717db2c6dc7e6c81b568db8fa69236e1a6a70db8f9a9436e2f221794b06dd5d6c2e1140db8f389fd6e2d4a5f5ba3ad9bd6e14ca4f5babad9dd6e114a1708abadc7e34ceb751ed1e7851d6e2d4a7b5b84f296d6e1a1a7424b5adc79c496b70d2339addf26ca6b70a4531adc591486b71e453eadc2514bab71e5736adc5f3c9ab71fcf3aadc7cbcaab717f132adc28248ab708633cadd096cb2b70c0134adc24b492b7093938adc34e4a2b716f730adc36dc82b73cb33f2dcc404bcb71fbb372dc21ec9cb717cb3b2dc20acacb70c1b332dc2cec8cb717eb3d2dc7964b4b71f29352dc22a494b70941392dc7db4a4b70be9312dc2af464a1425bb14d9f16e110a5c5b8f069b16ec5424c5b84979d16ed736545b865e9916e2cfa445b8fdd9e16e18f6585b8be59a16e1456485b86d59c16e1936505b8b759816e165e405baab59fe6eef365f9b8b279be6e13064f9b91bf95702ef370c012bcdc7ba4cf3715f923cdc3264f73716a104d856e6e3bd21fd8b5cddce6c973762eb06db5ce6e8b36539b858798e6e2ffa439b9f0d9f66e2fa65d9b85199b66e3f264d9b85a99d66e1916559b84659966e3e966292a2cdc3004f337769b2ccdc2aa4d3371e7d24cdc21ece3370c7b28cdc20acc3370a2b20cdc26acfd375b6b2f4dc5bacdd371e31274dc7b041531769b849695a6e3eda669b859d91a6e2f967a9b8f5596a6e3e366a9b8b3d92a6e1206729b997694a6e19521e78b14dc5a9485373dd304f25f26e3ce25c9b86919b26e95d64c9b85469d26e2d1a549b8f469926e17ae449b8b779e26e3fe2589ba44d9a26e5a661fcca44dc3004e13716a5284ddc46cc1370939204dc34e4fe371ff72f8dc79dcde373cb3278dcc404ee371fbb2b8dc21ecce370c7b238dc29ecf63717cb2d8dc20acd6370a2b258dc58ace6370c1b298dc2cecc6370aab218dc7d6cfa3716eb2e8dc24ecda3709d5268dc30b4ea370b112a8dc2594ca370941228dcd484f2370ce92c8dc2a84d2371f19248dc59642fb1711b8f389446e1a46611b8f069046e9e967e1b85869786e151a6e1b8b469386e3d1a761b85eb9586e19de661bb1509186e19be7a1bb4f59606ab4371f01350dc5cc413e14a1b86009c86e2dd2521b864c9886e2d421ff8a10dc5d74f83730cb2e0dcab2cd8371653260dc774ce8371fb32a0dc31ccc83708f3220dc2b2cf0373d9339f55606e2d4a681b84969206e137a701b8b3e9406e3f76601b853d9006e2f967feb8b1597fae13d66feb860d93fae15b6)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d2c73c31f4d1cf09931f9d5239e2ffe70e786459439e151660e79b579039e3f267f67862997d9e15be6f6784e993d9e2d6677678f6995d9e2eb267678b5291d9e2ffe7b67b1b396d9e13266b6786bf92d9e2eba73679e1194d9e14d25546b1b3c79c486cf16a53eb3c348cbacf0a7d36b3c7eec9acf087b3ab3c5f2caacf082b32b3c2f2c8acf17ab3cb3c306cb2cf165b34b3c2b6c92cf16fb38b3c5faca2cf426730b3c5c2482cf08493f33c2144bccf33c93733d699c9ccf0b593b33c5f14accf1f633333c33348ccf08b53d33cc7d42f295a6786009a99e10224a6785889c99e16a2526784a09899e3c420d90a133c5a94f8cf0bc52e33c5c4416b16c67b8339319e3c5a74678bff9519e1b5a646797579119e17da786784de9619e15be6867998f9219e156a1e54b833c5ffcff4d506784cc9819ef74e4067afd39069aff4f36af27d357e9e2ffe6fa7bbd393e9e137a0adebbd3cdabcaf4f0ab533d3cbabc8f4f79f119c75ee9e2d4a5ba78f169ae9e125a4ba786919ce9e2ffe53a7844998e9e132643a78f499f69e2d265da786bf9b69e3ec64da78bae9d69e13f655a7984b9969e145645a785619e69e3e7659a7ac639a69e3eda49a7850c9c69e11da51a78b599869e58a60daca0d3c2004fd4f16a52f53c78b4dd4f17ff2753dc89ced4f0d7f2b53dbc9ccd4f1fc92353c28a4f54f08292d53c30a4d54f0dad2553c363ce54f1e8b2953c2d4cc54f0d532153c7c04f94f1e212e53c5ce4d94f74a72653cdcc4618d74a786009529e125a64a78b3e9129e3f7678a7843d9629e2f9668a784159229e179670a7859d9429e2d7660a784a09029e3eda7f27858a97c9e2c061e1cb793c5a949e4f0d233b93c5ffcae4f7e273393c28648e4f08193d93c3174b64f2eaf3593c29a4964f36af3993c2b7ca64f17393193c59f4864f5af53e93c7eecba4f087b3693c5f2c9a4f082b3a93c2f2caa4f17ab3293c27ac8a4f0c1b3c93c79acb24f1f5b3493c7a64924f1fd93893c2994a24f09653093c3294824f73fb0fb15f89e3c5a5e2784969b89e2d664e278fc99d89e1916562786d69989e11da46278fb69e89e16765a278be59a89e3f764a2794d5829f2e44f16a52913c78b4c44f092d2113c2d0cf84f175d2e13cab2cd84f30972613c594ce84f0acb2a13c5ce4c84f3d932213c2b0cf04f58c72c13c2864d04f16b32413c7e4ce04f0c8b2813c36b4c04f08ed2013c7db4ff8f3f3b213157f1e10026fc78b3893f1e3c5a77c7849695f1e124667c78bff91f1e123a7bc7b74396f1e18ba6bc78f4e92f1e19ba73c7864e94f1e1afe63c7864f90f1e93327dc7856f9771e868e6dc7a5a39371e559675c7984b9571e843665c78b299171e3e6679c78bd99671e3f6669c784799271e159671c78b4c9471e7b2661c786619071e15867ec7ac6397b1e14326ec78b5993b1e176676c793f395b1e3f2666c785a991b1e3fc67ac7840996b1e2f266ac7864592b1e2be672c7863294b1e1b5a62c7846290b1e13da7cc78af69731e13e26cc78fcc9331e8cd674c7852a9531e3caa64c78b289131e3e0278c78f9082922b18f08013463c78b4918f0a293863c30a4a18f0dad3063c322c818f1e8b3fa3c7e4cbe8f0b5337a3c5acc9e8f0af33ba3c354cae8f0c1933a3c7c048e8f08a13da3c2954b68f1fb535a3c31d4f4d54b478b529cd1e2ffe5347840798d1e11725546a1a3c78b4fa8f1e332ea3cc92cda8f569326a3c594cea8f1ded15255551e2ce265478f389151e2d4a79478f169651e12466947afc39251e14fa71478fdd9451e10f661478be59051e10567e478bd59791e18366e478bf59391e679276478b849591e3e12664785e29191e2e227a4785ac9691e3f926a47850c9291e649672478b599491e3d66624784d99091e1b667c4793f39711e13e26c478fc99311e18a674478b299511e12a6644785919111e1926784786929611e1916684784659211e2ee6704784799411e2e96604786329011e1b5a7f87a8dc85b12bf0f0c0137c3c79c49f0f16a53bc3c348caf0f17ff33c3c224c8f0f0d653dc3c7d94b70f1e9335c3c5a4c970f1f6339c3c5beca70f1efb31c3c27ec870f1dfb3ec3c5f2cbb0f082b36c3c28ac9b0f092b3ac3c2facab0f0a1b32c3c30ac8b0f0a6b3cc3ccf24b30f0a3934c3c5c24930f1f9138c3c5c44a30f094130c3c2d64830f1ea93f43c363cbd0f504b361a5ba1e157a4e878bff9da1e193e56878b5299a1e2e727a86a343c5f2c13757a87b94392a1ab50f1e933543c5a4c3ec54a87b57d9121ae50f16a52943c348cc50f1e932143c5a4cf90f1f632e43c5becd90f17cb2643c7eec18f97487840887b52a90f17ff3243ceedc107d44878bff9e21ee3f65887a6fd9a21ef80e488786bf9c21e2eba5087855e9821e2cfa40878fdd9fc1e10f65f078be59bc1e10564f078bd59dc1e13d65707860d99c1e2df6470784039ec1e2fd65b07b1509ac1e15be4b07be839cc1e11c653078f0698c1e2ffe43079587820fafa0f1e712e83c348cda0f17ff2683c7d8cea0f0be32a83d041cca0f083f2283c7834f20f6f9b2c83c9f9cd20f08cf2483c2864e20f28132883c7f24c20f0ccd287d5041e12467e078bff9781e101e6e078f4c9381e559676078b299581e11e6660785659181e7b267a0784d19681e198a6a0786329281e184a7207841f9481e2fea6207b7cd9081eb73608cebe03c5a94b80f17ff3603d101c980f09853a03c5a14a80f0d8f3203d0bec119d44078bff9e01e3cfa5807863d9a01e14564807867d9c01e2c46500786219801e107e400784679ffeec9f65ffb8afa95702dff70c0127fdc79c4eff716a52bfdc2794cff74bfb23fdc5c24f7f70acd2dfdddcecd7f73155045a52feeefb61e70b9fdc3004a7f71e7131fdccf2487f708393efdc5c24bbf71f9136fdddcec12814dfb8bff9d7ee100a55fb8f82997ee140a45fb84829e7ee1afe59fb84679a7ee1b1e49fbb3d08a27ae3f769b90f3e547ee14d20c18b0fdc324c83f70a8306615fbee2d4a5efbbebd82792ddf7) (ReplayFast.packedGroup 6 0x17d329bbc7f4cc6ef0c3321bbc7e4cfaef0c532ebbc254cdaef0c8b26bbc32cceaef09732abbc27cccaef4e7722bbc7db4f2ef0b3b2cbbc5f2cd2ef1fbb24bbc7dece2ef087d28bbc788cc2ef28bf20bbc5bf4fcef1fc92f3bc5ca4dcef49d106c7539de3c5a76778bff959de11da66778454919de1b5a7a77864a969deb8ee6a778f11929de2dfa72778b01949de1b1e62778506909de14627c77b97e82152b8ef16a5363bc348c98ef1f7b3a3bc23eca8ef0cfb323bc2bec88ef17cb3c3bc20acb0ef0a2b343bc58ac90ef16fb383bc5faca0ef0c7b303bc7bac80ef087d3fdbc7c64bf6f1ebd37dbc7b649f6f1f633bdbc5f143cb157b78b5299ede125a47b786919eedec7ae5bb78fb69aede11524bb7be5b9cede10fa53b7a9a098ede3d7a43b78fb19f6de18065db78be29b6de3c464db7847d9d6de105655b78bf5996de2d7645b785ac9e6de19aa1e1cacdbc5ffcd36f453724dbc25dce36f48b728dbca6acc36f77d720dbc5a94fd6f17ff2f5bd358cdd6f52b7275bc5a14ed6f09852b5bc233ccd6f0d8f235bcf86cf56f0c332d5bd93ecd56f0953255bc7974e56f0d691adb54ade121a62b7b52b90ade3cba6956be5bc348cb96f1fbb365bc31ec996f17cb3a5bc28aca96f16fb325bc33ec896f16233c5bc788cb16f7dc1345bc300c3ec548b7848e9c2de157a50b794d5982de2ffe40b7b57d9fcde950e5f37865a9bcde136a4f37856f9dcde6d5e5737bc9699cdef38a473797579ecde2ca65b3784079acde3ba64b37950f9ccde11a253378bc998cde10fa433784089f4de3f265d37843d9b4de2d664d3784159d4de143255378bf5994de3f920b58a29bc79c4f26f16a52c9bc24b4d26f17ff249bc32e4e26f0d85289bd3f5cc26f2093209bcc404fc6f6fd72f1bc2b7cdc6f4037271bdabecec6f0cbd2b1bc59f4cc6f3319231bc7eecf46f087b2d1bc31ecd46f0a7b251bc5f2ce46f082b291bc28acc46f162b211bc5eacf86f0c3b2e1bc79acd86f1f5b261bc33ece86f1f9b2a1bde6e4c86f468d221bd5a34f06f16232c1bc5e74d06f0b9d241bc7c64e06f6ffb281bc8974c06f1e490566500de7ba67fd7ad7a9075abfaf69690f165bf5e156a47d6a7ebc5ffcefaf0cb52bebc26d4cfaf0adf23ebcd86ca7ad7bd78bc996f5e14a66bd78fc992f5e2ca673d784e99a7c2a7af0a0d3ad958f5e1a4643d78bff9f75e16765dd78f9d9b75e2f964dd785159d75e3ef655d784fd9975e2c4645d78f119e75efb8259d78fb19a75e1406483aa4ebc824ce3af3dd328ebd6bd4c3af310120ebc3004fdaf1e712f6bc5a94ddaf092d276bc348cedaf1e7d2b6bc7eeccdaf087b236bc5f2cf5af082b2d6bc2cecd5af1f5b256bc20ece5af16bb296bc7db4c5af70d7216bc7c64f9af0a992e6bc7a84d9af0941266bc2c54e9af16c12a6bc7874c9af1dd5226bc300cf1af1f632c6bc2934d1af0989246bc5e245a4170d784009435e180260d78bff9035e3f927f57845497d5e2d526f57855493d5e101e775784a095d5e1b1e67578f1091d5e7c367b57851896d5e2fa66b578fe992d5e3f267357862994d5e2f2663578ba990d5e3e027d5785089755e122a0ac0b6abc2cec7b114d5797319d55e1522555784e99955e3f2645578ef99e55e2fe65957a91a820d2d2af092d24abc5ffce2af29ab28abd88c4c2af1f6d20abc79f4fcaf0c7b2f2bc28acdcaf0cfb272bc788cecaf0c1d2b2bc20fcccaf15f5232bd8fe4f4af6257056f5695e5b261f3ab52bdf01c94af17ff392bd445ca4af15f5041f5895eb72e425786009f15e2d4a5c578bff9b15e14d24c5786b49d15e119e545785929915e2e72445784de9e15e3cfa58578fdd9a15e10f648578be59c15e1056505785e59815e13d64057860d9fe5e2fd65f978fad9be5e10764f978b5d9de5e3fb25797851c99e5e3d3247978fc89ee5eae2e0940adcbc5a94d72f0c1925cbc5acce72f09b329cbc36ccc72f1f9321cbc594cfb2f09532ecbc5e4cdb2f16d326cbc58cceb2f1dd32acbc30cccb2f17393ccb5165e17a209f0bccbc2004b32f0c0134cbc59c4932f17ff38cbc79f4a32f1fbb30cbc21ec832f17cb3f4bc20acbd2f0bcb374bc5fac9d2f1f5b3b4bc20ecad2f16bb334bde25c8d2f080f3d4bd925cb52f1e1d354bd525c952f0ba9394bc2504a52f1e21314bc7c04852f0a113e4bc2d44b92f0a71364bc31c4992f0bd13a4bc312413e154978bff920eac92f17ff224bc580c9075789784009625e18026897ab8b9225e128270978f109425e3e0260978bff9025e2eb27f1784de97c5ec6ce6f1784d493c5e1b1e77178418829c2ae2f0da9338bc2c448e2f1e1d3d8bd099cb62f1dd5358bc300c14994b178b599cc5ee6165317849198c5e2ffe43178b599f45e1b665d178fc99b45e12a64d1784659d45e2e96551786619945e1586451784419e45e2dfa591784d19a45e3c3a49178afe9c45e13520d8ea88bc5ffcc22f4e17064f5045e12ca68babf0bc27e42fd15e178b529b85eb50e0d22a70bc5a94ec2f17ff2b0bd419ccc2f080f230bc22e4f42f72e72d0bd305cd42f7067250bcbabce42f0a19290bc5accc42f09b3210bc7e4cf82f16532e0bc5e4cd82f2a1f27d35305e180274178f169505e125a64178bff9105ee3ce78178fdd9605e10f66817a7739205e2f96701784159405e179660178bd59005e18367fe7859d97f9e2df66fe78fad93f9e3eda77e7847695f9e1b5267e78b0e91f9e1b5a7be784a096f9e19166be79b5792f9e3f2673e7856f94f9e2d6663e7840c90f9e14d27de78f389779e2d4a6de786919379e3f2275e799e49579e147265e7841c9179e2e1279e786529679e2cb269e78fb19279e189a1dd4b8f3c5a94a3cf1e2d30f3c29f483cf0c7d3f73c264cbdcf0c5d3773d269c7e754ee78f169db9e125a56e78bff99b9e3f7646e78be59eb9e16765ae78fb69ab9e11da4ae7b873836b2e5cf1fc92973c5a94c5cf1e2d2173c24b4f9cf6c672e73d239cd9cf0dad2673c23b4e9cf1f6d2a73c2cecc9cf17cb2273c7eecf1cf)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bb20b7c5e6cfcdf42672f37c2d64dcdf09e52737c5c24ecdf0cd52b37c5924ccdf1e1d2337c780cf4df1eb92d37c57e4fa5d6a6f8600929be1a46726f8f50949be3db2626f84a0909be3cb27c6f858a971be16226c6f8ff5931be1036746f8515951be1256646f8f5d911be19b6786f8f0e961be3dc615d4b437c24b490df17ff3837c7eeca0df0c7b3037c5f2c80df0a2b3fd7c2cecbf5f16eb37d7c7db49f5f08a93bd7c7834af5f1f1933d7c23a4fa5d47af86009eebe3ce25baf8b529aebe125a4baf86919cebe175a53af855e98ebe15d243afb9879f6be3f765daf843d9b6be18f64daf8be59d6be105655af8515996be179645af8bd59e6be183659af84ad9a6be2df649af852d9c6be3eb651af8b75986be2eaa41af864c9fabe3e325eafa1bd9babe12824eaf85509dabe107256af851c99abe2cb246af86529eabe114a5aaf8fb19aabe2e124aaf86269cabe2e2a15d4a957c3004c55f16a52157c24b4f95f31012e57c824cd95f1e7d2657c7eece95f0a7b2a57c5f2cc95f162b2257c306cf15f0b3b2c57c7e6cd15f472f2457c2474e15f0bad2857dabecc15f0abd2057c2ba4fe5f0c992f97d0decde5f16612797c2504ee5f7efb2b97c2a84ce5f0965051c51cbe125a7b2f8bff96cbe3eda6b2f845492cbe1532732f8f8c94cbe2cc2632f847490cbe3c1a7d2f8467974bedf36083eb697c5a949a5f09933a97de704b25d552f8b549a83aca5f08012297c2d84f25f09610f80564be2ffe692fbda7924be18ba712f866e944be618e612f8eee904be193e7e2f859d978be2e766e2f8f9d938be12ee762f8be5958be1056662f8515918be1a727a2f85f5968be2eb66a2f8fdd928be1436722f86ad948bed39e622f94d5908be2d4a7c2f8bff970beeb9e6c2fbbe7930be196a742f84da950be2f7a642f856f910be6d5e782f8592960be2e0a682fbc96920be2ca6702f8ee9940be543e602f8fa8900be2f267fcf844897f3e3f266fcf851c93f3e2d6651fabbe7c5ffcaf9f170533e7def3c8f9f3a87056f5ef3e17aa5bcf855a9af3e6d5e4bcf998f9cf3e192a53cf913798f3e2eaa43cf862a9f73e2ca65dcf8b0a9b73e3ba64dcfba4382342eb9f17052ae7c5ffccb9f6ecf22e7c2b7cf39f09b52ce7c28349c2d69cf8bff9273e119e71cf85029473ec99e61cf94d59073edd9e7ecf856f97b3e136a3a86b767c78b49d9f17ff3b67c2ad4ad9f36af3367c89bc8d9f0dad3d67c594cb59f1dd33567c78cc959f2a1f3967c2344a59f3eab3167c5e4c859f08113e67c203cb99f1f933667c5acc999f0a193a67c7f24a99f6ef105ac5933e2d4a44cf8bff9e33e1ad258cf860c9a33e2d6648cf84d99c33e3f2650cf8b299833e2f2640cf950f9fd3e15be5f4f84da9bd3e2e723a86a7a7c2004ee9f16552ba7c7954ce9f0b2123a7c5d043e017b4f8b5296d3e2ffe6b4fa18792d3e100a734f8fd294d3ef61e634f865c90d3e193e7d4fb8479753e196a6d4f84da9353e15be754f9b0d9553e6d5e654f998f9153ead1e794fa3879653e1802694f8f389253e2d4a714f8f169453e125a614f86919053e2ffe7e4f86829793e1b1e6e4fa1c79393e3eda764f848e9593e1886664fb57d9193e3dd27a4f86d69693e809e6a4f944f9293e443e724fb3c79493e3ef6624f847d9093e86f67c4fa9a09713e117a6c4f8be59313e1056744f8fb19513e1796644f8bd59113e1936784f8bfd9613e1406684f8ef19213e189a704f84a09413e2e12604f8b929286a809f09f53fc7d7f5cbf1f1f1537c7c2af49f1f730f3bc7c2174af1f46870fdd59e3e1802478f944f9ee3e443e5b8f8fbd9ae3e86f64b8f8be59ce3e1796538f84dd98e3eb3760940a1c7c2cecfb1f173b2ec7c7cecdb1f0cbb26c7c5f2ceb1f082b2ac7c28accb1f092b22c7c33acf31f0a1b2cc7c57acd31f1e2b24c7ca44ce31f0c0128c7c5a94c31f0b2520c7c23a4fd1f1f192f47d0decdd1f17292747c2504ed1f1e9925f055a3e3c5a668f8bff91a3e11da7a8f86d696a3e192a6a8f8b0292a3e1a0a728f846794a3e1b1e628f847490a3e15527c8f8b019723e3e326c8f85759323e3dd6748f84159523e2c56648f8b5d9123e15f6788f8f0e9623e513e688f8b0a9223e13ea0854b847c5ffca11f4d633047c79f4811f0c7b3f87c28acbe1f0cfb3787c58149e1f08cf3b87c3414ae1f0d8f3387c2434513d470f8b028233af61f17ff2d87c5c1412ed6b0f8b5292c3ed5f609e4b987c5a94a61f17393187c2af410f9430f8bff9f43e193e5d0f8b529b43e2ffe4d0facdb9d43e2c72550f8f1c9943e1272450f869c9e43e134a590f85d29a43e101e490f84bb9c43e1b0a510fb3079843edc1e49d6a087c7eecfc1f70412f07c5f2cdaad6e0f8bff9383e196a760f84da9583e941e0adeb307c5ffc8c1f0a5131075e83e15325a0fadf283262d41f0ce904a05283e2ffe720f85289483eb7ee620f848e9083e157a7c0f85749703e10fa6c0f8fdd9303e18f6740f8be59503e1456640f84dd9103e1156780f8b759603e1932680fa1bd9203e19c2700f8f109403eb376600f8f819003ed9627ff7862197fde2fa66ff7841f93fde119e77f78fc995fde2d6267f7855991fde1ae67bf78bb487be2b7ef080135fbc78b497ef092d39fbd6ddca7ef09f531fbddbdc87ef1f6d3efbc23b4bbef548736fbc5f4c9bef0c333afbc7e4cabef095332fbc5e4c8bef1df33cfbc5fccb3ef0c8b34fbc27cc93ef523538fbc36b4a3ef0c9530fbc215483ef16553f7bc3474bdef0835377bc2a449def09150f805dbde180256f78bff99bde167646f78b9d9ebde19765af78be59abde10564af784959cbde3f7652f78fbd98bde16f642f78f159f3de10fa5cf78f5e9b3de517e4cf78fe49d3de3e5254f78b94993de128244f786c79e3de3c4258f79f0d9a3de100248f78be99c3de3fa650f78fc9983de18a640f78bc99fdde14e65f7784b99bdde3e024f7784189ddde10f2577785dc99dde2dfa47778b5c9edde4fda0c22adbbc24b4d6ef17ff25bbd5edce6ef) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c7f856f931fe3cfa747f8fdd951fe10f6647fbaef911fe2f96787f8415961fe1796687f8bd5921fe13d6707f860d941fe2fd6607fb7df901fe78467fbf853497efe137a595eb7dfc5a949f7f17ff3bdfc5accaf7f0db333dfc7e4c8f7f09533ddfc322cb77f08cb35dfc5d2c977f3d9339dfc2b0ca77f0cc331dfc7a0c877f5bd53edfc233cbb7f0c8506c75b6fe2d4a4dbf84919d6fe2ffe55bf8f42996fe150a45bf86c79e6fe119e59bfb89f9a6fef9f649bf86d29c6fe2c4a51bf8be9986fe146641bf8fc99fafe16a65ebf84659bafe3e964ebf98578268aed7f16a52b5fc5ffccd7f7af1235fc5d74f57f34532d5fc25dcd57f0c8b255fc7a14e57f0a85295fc7e4cc57f0d8f215fc233cf97f17d32e5fc7834f9f56cbf8b5887be2997f1e2d3a5fdbc2ca97f16ed325fc260c897f17b539f45e2fee87e58bf84499a2febc2e48bf8b7d9c2fe2f9650bf8fdd982feae7e40bfbb9f9fcfef5e25f3f8bff9bcfe68a64f3f9b57954faee7f17ff2e1f55cfe3c5a673f8bff91cfe2c1a7b3fba9f96cfe196a6b3f84da92cfe193e733f856f94cfe6d5e633f998f90cfe591e7d3fb1fc974fe3caa6d3f8561934fe2bda0dacba9fd94fcf5e1553fbc9f82b7aca7f17ff229fd6c7cf27f09bd063e564fe2d4a693f8f72924fe11ca743eb89fc248ca27f7cfb309fc5f4c827f08333f1fc28ccbc7f1f93371fc594c9c7f0b533b1fc232cac7f08f3331fc7d2c8c7f3d933d1fd87ecb47f0c65351fc7d1413454a3f86009c8fe1932523fa1bd988fe967615f8a11fc2b0cf87f5bd50661570fe136a6c3f864f930fe567e0adeba1fc5a94a87f1739321fd147cf07d443f84da9d47af07f092d2c1fc5ffcd07f1759241fd597ce07f0977281fc7c14c07f63df201fc2f2cffbf1e2b2fefc5f2cdfbf092b27efc7eecefbf0cbb2befd827ccfbf17ff23efc23b4f7bf1e7d2defc26d4d7bf0c9f25efc2b7ce7bf08e129efc5d749cbd63df8bff90f7e193e7ddf84709777e2eba6ddfaf6f9377ece3e75df84969577e2ffe65df8fdd9177e10f679df8be59677e105669df859d9277e2fd671df8fb69477e123a61dfa5439077e136a7edfb76782b7abdbf0c01376fc79c49dbf1e2d3b6fc24b4adbf17ff336fc2eb48dbf08ed3d6fd397cb5bf0adf356fc26d495bf09bd396fc824ca5bf739f316fc79f485bf1fbb3e6fc21ecb9bf17cb366fc20ac99bf17ab3a6fc23aca9bf09eb326fc306c89bf17eb3c6fc7d6cb1bf16bb346fd657c91bf0a69386fcf08ca1bf16b3306fc26cc81bf1f933fafc594cbebf16d337afc322c9ebf1dd33bafc36b4aebf555f33afc7a648ebf0c393dafc2244b6bf085135afc7e4496bf0b5139afc5c24a6bf094131afc5fa486bf08113eafc2c54babf1dd536afc31349abf09893aafc5e24abc9555f84969957ec6ce455f8b0e9e57e3c1a4b16acafc3004d2bf1e7124afccf24e2bf1fd928afc28e4c2bf170920afc7a64fcbf1f912f2fd099cdcbf0da904a05397e3c5a765f9b579ca7aacbf1e71332fc5a948cbf092d3d2fc5ffcb4bf529f352fc598494bf499f392fc327ca4bf0885312fd947c84bf0adf3e2fc26d4b8bf09bd362fc824c98bf2dc93a2fc59f4a8bf1fbb322fc21ec88bf0a7b3c2fc5f2cb0bf082b342fc58ac90bf17ab382fc27aca0bf0b3b302fc7d6c80bf1f9b3fcfd8e7cbf3f0bad37cfd4abc9f3f1e993bcfdce7caf3f0c3933cfc7f648f3f08513dcfc5c24b73f34e135cfc2624973f178904f25ce7e2d4a539f85329045ac73f0c0121cfc5a94fb3f092d2ecfc7db4db3f091d26cfdabeceb3f0ae92acfd0deccb3f52af22cfdfbecf33f09412ccfc7a64d33f096525f05267e125a719f8bff9467e1796619f8f159067e62027e9f8be597a7e12566e9f84da93a7e3f76769f865d95a7e193e669f856f91a7e6d5e7a9f9a2996a7ec13e6a9f8f1692a7e11da729fb99d836b2a53f17ff314fd327c853f0bcb3e4fc5f2cb93f1fbb364fd9c7c193d4c9f84969d27e2ffe549fb58f9927e193e449fa04f9e27e19d6589f8b759a27e2f96489f85159c27e1676509f863d9827ee61e1f6ca04fc24b4fe3f0c992f8fc2ba4de3f1f6d278fc2cecee3f17cb2b8fc7eecce3f17ff238fc79f4f63f09b52d8fd947c15bd6b1f860092c7eda3e731f843e94c7e18f6631f851590c7e2dd67d1f864c9747eaa5e0a98b68fc5ffc9a3f09bd3a8fc2b7caa3f0c9f328fc7d84c541451f86009e47e3ce2591f8b529a47e125a491f86919c47e2ffe511f849c9847e1a72411f8fd29f87e101e5e1f84bb9b87e193e4e1fa9579d87e136a561fa3d79987efbde461fadf79e87e3eda5a1f84549a87e15324a1f86759c87e15d6521f8b759887e2f96421f84159f07e14565c1f85e59b07e2e564c1f8bd59d07e2cb6541f8b7d9907e2fd6441f8bcd9e07e18f6581fa1339a07e10fa481f8b849c07e3d7a501f84529807e3ec6401f8be29ffbe3cb25fef85ac9bfbe13ca4fef8f6c9dfbe2bb257ef858899fbe2c9247ef84a09efbe172a0a60adf7c3004d7df0b3b25f7c32ece7df17cb29f7c24acc7df0ceb21f7c78acf41d7def8600977be2d4a6def8496937be1a4675ef8bff957be2cc265efb437917be10fa79ef8f5e967be9ede69ef8fb6927be167671ef8b9d947be3e7661ef845d907be19767eef8be597bbe10566eef851593bbe2c5676ef849595bbe17d666ef8b3d91bbe17f67aef945f96bbe15366aef843592bbe13f672ef8b8d94bbe3c5662ef8f0690bbe2e527cef8f94973be3c326cef8fb1933be1b1e74ef8f5c953be128264ef8be2913be2d4278efb077963be2bf268ef8467923bedf3670ef8581943befec61de2b077c79c481df16a53fb7c2294bedf09d937b7cca2c2e114f6f84549ddbe8ede576f85e599dbe2f9628bea3b7c79c4f6df16a52db7c348cd6df17ff25b7ca2fce6df1e0d29b7c5f2cc6df17ab21b7c346cfadf0c9b2eb7c256cdadf16fb26b7c5d54eadf1f632ab7c5f14cadf7d3b22b7da9bcf2df1f192cb7c2bacd2df16eb24b7c20ace2df0a2b28b7c5facc2df) (ReplayFast.packedGroup 6 0xe7418f06a9d06110ac741bdbf8b3f30e8316a57da0e81057683a1416da0f2d04ccd59b418606b3503d6830c7755a0c2b5c5101cb418b52a2d06125af341eea0acd063cdad34186cba4d067882e341865ca8d0614fac341b7b1af50306831f2b7ea0c33ac53e1bd41b28f82b5bba8316a54ea0ca205da831fb756a0c5ce51a81cd41b1fc90f431a83092d7aa0c348d6a830a7d6aa0c32752a831f6d72a0c7fb54a83a94162a0c5af50a831f637ca0c5e3572830ad56ca0c78d532833bcd74a0d23959281a941b28f831db9283162d44a0c2b55e2830a3b58a0c5f2da283095b48a0c5d55c2830bd5112068506125ac1418b1ca05061272fe418432af9063f4ade41a736a790618baee41853eab9071c82ce41864e8f1031c8316a57b20c24b56c830d236b20c29f52c830c9d7320ff1054c83aa416320c5e5d0c831ebd7d20c7d8d7483178d6d20c5f153483162d7520cb2ed5081aa418b52b2906125a8a418691bc9065102b2418fb6b4906156e92418bf6b89063d7aa2418fb1b09062f1a82418be28d2ebf88316a55e20c348db88317654e20d2395d88317ab5620c31ad988317cb4620c58ade8830beb5a20c2feda8830b5b4a20ea105c88328815220c8905888309bd4220c7af5f0830ab55c20c7835b08317554c20c7d8dd083178d73006a1061802c8418496a21061392f04185e4ac1063cb21796e820c7eed208348151040781063d721df8d020c5d6d80831f5b4020c5f2dff03082b5fc0c5eadbf03163b4fc0d23946601ef818f37b6e035f037b7f67c0dcffd1f030c197bc0e4c056f0317936bc0c294d2f030d5373c0c7e4d4f03165363c0c2d4d0f03094b7dc0c2b2d77031e8b20bf76e075b029b81869cbae061a46ab81a575b2e063f6e8b819440bce0613bab381859db4e063e7693818be5b8e061456a381862db0e062eb683818fddbf6061ab6bd81853eb76062eaa9d818f5ebb60658c2c580d6c0f0a059b03160d5ac06360615aaf5818bc68812b6b03092d6ac0d2bad2b030c9d72c0dedfd4b0373ff42c0716073e020c00c2c0c5a95f3030d235cc0c29c5b3030a314cc0c223dd303c18154c0cf10593031f3b44c0c28ade303086b58c0d2395a3031ebd48c0c7d8dc303178d50c0c3715dd01c1818f16a06063fd2fe81860cafa067e76de81c980a7a0611dab280f740c79c55d0316a56740c7edd1d033c417b40c27756d031e856b40c2ced2d031f3b7340c5f2d4d030a2b6340c59ad0d030d9b7d40c316d7503175b6d40c28ed3503086b7540c356d550309e56540c30b5150317557940c5d24c1b5b28186a9b4a066f46928185a9b8a063e3aa2818f45836b38503160d7e4060a06776e0a76fe40c30057903092d6e40c348d39030a7d7640c7eed5903087b6640c29ed190317cb7a40c20ad6903162b6a40c5aad290317ab7240c27ad49030c1b6240c256d09030b3b7c40c201d71030a5b6c40c7d6d3103093b7440d2395510317556440ccc0511034aeb7840ca20561037b7f6840dcffd21031fb77040c30654103e7016040cfced01030a9d7f80f3c057e031f636f80c5e353e030ad57780c27555e031fc10b8a73c063ce28f018b52bdc061a46b70186d1b5c06b6c69701950c95b0bce031e715380c5a958e03092d4380c348df6031fed5d80c2b55b603178d4d80c7e35d6031ecd5580c7d8d960317094580c2a95e6031f135980c7c0da60337a34980c2005c6030a715180c31c586030c314180c5c843e01fd018bffaf40618fedd018f3fa7406178eed01860bab4062faecd018457a34063ddef50184f7ad406167ed501b697a54061afee501bce0a9406110ac5018b06a1407b202f901bf3fae40618ba677eec80c5ffd320309397480c34e5520308656480c203d120309777880c327d6203da016880dd0fd22030c5d7080ca20542030b3b6080c5f2d02031fbb7f00e38057c0309b56f00c2b7d3c0317ff7700ef0055c037b7f6700c5ca490758e018691bd80614fab6018f5eb58063ec69601847198c1bcc030ad55300c778d8c0316154300c5bf5f4031e555d00c938c1585da018b52a68062ffeea018542aa8063d0aca018467a28061b1ef201be7dac8062fa6d2018519a48063f26e20185a9a88061916c2018465a08063e96fc019a29908fb780317ff6e00d547d380317ff7600c34e5580308656600c25dd180317ff7a00ec0056803743f6a00d0dfd28034dff7200c3175480328816200dedfd08030b3b7c00c29c570030c716c00c5f2d30031fd17400c30c550030ceb6400dd3ed100317197800c23a4119db0018b52b40063c5a90018bffb80063d0aa0018542b00061b1e800184679fffe2ffa5fffbe7d9bffe2fa64fff85199dffef6fe57ff8fc999ffe16a647ff85059effe19165bff8fa59affe3e864bffa65f89bb2e7ff16b329ffc36ccc7ff1f9321ffc254cfbff0c8b2effc232cdbff174b20bf537fe2ffe75ff864f957fe3c1a65ffb3bf917fe100279ff8600967fe2ffe69ff862e927fe68a671ffbf3f947fee87e61ff8645907fe3d167eff849c97bfebc2e6eff8fc993bfe16a676ff840795bfe2df666ff8be991bfe1aa67aff8be596bfe19d66affae7f92bfe138272ff8b9494bfe128262ff86c790bfe3c427cffbb8b87c02b9ff0c01367fde3fc99ff1f193a7fc2c447af954ff8b38993fe8db244ff84589165af1ff16a52c7fc5ffcd1ff1f65247fd785ce1ff16fb287fc27ecc1ff17cb207fc28acfeff0beb2fbfc7cecdeff288127bfdf9fceeff09392bbfc2d64101d677f8bff91dfec90e7b7f8be996dfe14666b7f8fc992dfe16a6737f864594dfe1196637f8fa5905fa86ff0c2b3ebfc78acbaff0a2b36bfc24ac9aff09fb3abfc32ecaaff288132bfd785ce87d457f8b7d9e5fe13f6597f8be59a5fe1456497f86759c5fe3e76517f94409c042c2ff345320bfcf64cf6657e7fac9f979fef3826e7f8b52939fe2ffe767fbc5f959fe15ca667f8b32919fe887e7a7f8bff969feed7e6a7f864f929fe181a727f8bff949fedb7e627f84bb909febf8e7c7fa70b971fec7f2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa56185e2b15866d7285619f2abe5863baab961860e8778bb2c316834cb0c844dd2c309d354b0c774d92c31f9344b0c594de2c308cb58b0c2d2c712dd161f550a458771428fa0f0b0c200542c3167160b0c248d02c393a17f30c952d7cc3a3a16f30c320d3cc316537730c9f9d5cc31fb36730c2b2d1cc30a197b30c268d6cc358c76b30c33152cc30ce37330c5b854cc309e1042c719863ce286618b52be986125aba61853eb69863f769a61843dba987a082aa618be5b298610568a618ae6bc9863d9ab2618bd5b49863cd692618bf5b898614b6a2618fadb09862e128261a133bf1862e22bc6185e2b7186103a9c619b5c8f953d8c308015630c59c598c31e714630c5b45e8c31ed15a30c269da8c315e74a30c34e5c8c31f055230f018588c316834230c320df0c327e75c30c2865b0c31fc94c30e8185d0c30ba75430c29f590c31fbb4430c21ede0c317cb5830c20ada0c317ab4830c5fadc0c342670b84681875f42a3a0e030c2bd500c30d0b7fd0c2c2d7f431f936fd0c314d3f43094b77d0c332c712dafa1c9d0b3e861906cba0c7d0c348def4383a15bd0c7d8daf4316fb4bd0c77edcf4317cb53d0c24ad8f431ddb43d0c28edf7430a6b5dd0d2395b7430d0d1fc566e861246eba18479aae8615962b62e5d0c78b51743092379d0c27f567431dfd69d0cf14c134593a1984bb8e86cff2254ad1d0cc25d87433ee712a560e863ce2fda18496af6862f1adda1853ea76863f76eda1843dab68614f6cda1e820a36862f96f5a18415ad6862c56d5a18ae6a56861796e5a18bd5a968613d6c5a1860da16861676f9a18f35ae68614b6d9a18fada66862ff6e9a1849daa6862e12c9a1b414a2686ee76f1a19ecaac6863edad1a19f2aa46863d3ae1a18b88a86863d3273fae0d0c300503431e717f50c348d7d430ae16f50c2f853d431fe17750c781d5d43eaa16750f5a851d43082b7b50c7d6d6d431efb541075a86125a96a18f2db9a862db6a6a1b79eb1a862d3a1734c350eaa85f5430ae15d50c781db543eaa14d50c2b751141eaa1a31a93d2b55431f616550e82851543a2a17950ca20565430b3b6950d74ad254317cb7150c5d6c6d61a2a1c250859f38543e4a14150c59f5f9431fbb5e50c31edb94317cb4e50c28add9430adb5650c5f6d994320c14650c3435a081f4a18568ad2862da20870ea50c269d29431f072575792876142a4a186aab128614fa84a1863dbe2864cbad040dc50c24b5b143086d4c50c79b417b9e8a18bddaa2861456c8a1863d829f311430c017850c21044661b0a1cf90b4286418290a1939882b6bc14337310fb6682861a0ec0a18553afc830143178d7f90f588414f9bf218ff4b7c878e42fcc0cf90c29f5de431fbb5790f58859e4317cb4790c7e35ee431e715b90c5eadae43165b4b90c2b6dce4317095390cca1cd1b5c7218b52a1c861972fb21dfe0aec8617aadb21d590a6c863f9eeb218b77ae70356431e716590c5a9516430d237990f348566430a8d6990c5a3526431e8d7190c371d464308176190c2f5d0643ad217e90c33957a4369796e90c30b53a4328817690cecec1475ad21d3e09176b9a430c014690c5a95ea43092d5a90f3085aa43ea214a90c2725ca430dc95290c5f258a431ea74290c795df24316815c90c2e05b2431e6d4c90f8085d2431f4d5490c5d3592431ed74490c2215e2436f9b5890c215da2430a854890e0485c24317cb5090c36ad824309b17f106048614a28340ff10c326d7c430d7b6f10c590c2ff19e21852dbb8863eb6c580d710c316d9c43175b4710c7eedec43c5815b10c78d414f9d6218fdda588614f6e6218be5a98862c56c6218bd5a188612769a20fd10c79c574431f8d6d10cfcc42e119a21a472830b3d4431e715510e7085944309674510c2825e443ffc15910c5735a4430b2f4910ff085c44345db5110ce84d844328814110cecec1b35fc218b52af086100adc21854297e6b3843630b7610ca205584327f7059d7308618028c218f38bd0861a46b4218420b50861a1294218604b9086c616a421b57ab108651028421859dbe0863e76b8218be5b6086145698218badba08613f6a8219630b3b0390430c014410c24b5e04308155810c2855a04332414810c9c4c14f9e0218600a8086125ac02186e4a008654823ba8ffe0c26f45db9bfc18f38b7f061a469fc1c5e0bbf077382afc18546b3f062d1a8fc18f46bdf061b8eb7c1840bb5f0617ae97c18b77b9f073782a7c184eeb1f06510287c1859dbef062f96bbc1862db6f062eb6c580cde0c5a95d78341db55e0c79f597830ce51e4462f063ce2f3c18691acf06148ad3c18f22a4f06128ae3c18423a8f0612cec3c18f2ba0f063f9efdc18497af7062d4addc1b150a77061272edc18fd2ab706b2b6cdc18b7ba370618baf5c19440ad706f6fed5c1859da57067c36e5c18538a97062f96c5c18587a17063ba2f9c18f8dabb037383630b6ce0c31753383080174e0c59c55383088564e0ede0513837b7f78e0c31c563830a7168e0c30c523831fd170e0c7c0543831f2160e0c5cc5038309f17f60c58cd7d8356936f60c7e4d3d830a757760c2bcc14a9aec18f4294fb39d830c014760c79c5ed831de15b60c7f8413a9d6c18be28778b2d831efd04d179b070d82a6c1853bb1b06110a308ec360c5a95f5830cb95d60ca205b5831f3b4d60c28add58309fb5560c2215df01cac18b52a2b076582f2c1865c93d2b65830c776960c7edd25830ab57160d2bad458316396160ccc7d058336af35317f3063ce2bcc1ae95b7307a0829cc1c3a0bb3062df6acc18f7db33063bf68cc18be5bd3061056b4c18495b5306147694c1850db930614d6a4c1a472b13066c6684c19fc5be306145ab8c18424b63062e9298c185a4ba3061802a8c18b52b2306125a88c1f060bc3061b92b0c185e4b43061b2e90c1865c85f63c183ef415060c7ef581830a7d4060c3175fe83eb415fa0ca205be8316394fa0e6d043f6def418b52abd06157acf418b9ca3d063cfaf74197c0add0618bad7419e20a5d0614ee) (ReplayFast.packedGroup 6 0x30c6e0a8df7743dad81518691bf9461676be518f9db7946ba569e518be5bb9461456ae5185e1b394614768e5185fdbd94610d6b65184fdb594691ca96518fb1b99462f1aa651b4148778b8ca30c014328c348df4a308415d28c2b85b4a31e074d28faa85d4a3842118636a9461802ca518f38a294761c2f251e408ac9470d22d251869ca494611c2e251c628a89461082c2518570a094617c2fc518ff0af1463c0edc518453a7147d542ec519863ab1462e76cc518415b5a8318a3df917a28f51458941b451bd5b9d703a8a30c014a28c24b5c8a337315228cc31d88a30dc94228c2f25f0a317c95c28c341db0a30aa74c28c29f5d0a3d0415428c5a9590a309c34428c208de0a31ed75828c5c15a0a33bb74828deaddc0a308575028c2c9580a31fd94028c77e5ff23161b5fc8c28ac2d35df918400a7e463c5aef918b3eabe463f76cf918be5a3e4613d6f791860dade461676d79184dda5e470122e7918b82a9e475322c791f550a1e461a0efb918b00aee46198edb919089a6e4613a6eb918ae9aae463ba6cb918fc9a2e4618a6f3918b29ace461916d3918659a4e461066e39184d9a8e463de6c391b17da0e467c36fd91aae0af6461432dd918534a76462d0eed9184c3ab6463f92cd91e2c8a36461b5af5918594ad646123ad59184cca5646e94ee5918f4ca96463f220838e2c8c24b50b2308ed7cc8c785573231f6d6cc8c295533230c4374c8c7c5410b9a9918400b26462ce289918f16bc64615a2b1918b68b46463da291918af3b86472dc2a1918be9b06463fa681918619bfa463f26be918629b7a4612a69e918685bba461916ae918485b3a461b668e91b17dbda47cd22b69186d6b5a46d49696918f0a835d3cd231e2d5348c5a558d231f1d0b7a61a477522fa918fb0b2a4375230ae16d48c781d352308a77548c221d55231ddd755072a47aa228a918b3ebca47a942b2918fddb4a4610f69291863db8a4614f6a291e820b0a462f9682918415bf2461456bc918b15b724617969c918bd5bb24613d6ac91860db32462cb68c9184adbd24615b6b491859db5246137694918b7db9246100ea4918555b12463cd684918bb5be2462fd6b89184cdb624614b698918fadba2462d76a8918bfdb2246115688918b75bc2462fb6b091867db42463f369091849db824691caa0919171b02477e2280918f93bfc462d2eeaa0df88c2005be2316714f88c5a95de2317ff5788c36159e23ab114788f6445ee23eaa15b88c7e95ae230ad14b88c5b45ce231ed15388c2dc58e2315e74388c5ec5f62317d35d88c7e4db6230d0b4d88c222dd6230c8b6a086ac46198ecb11d408a2c4755c2f3118496acc464226d31184e9a4c463ba6e3118fc9a8c462ca6c3118645a0c461066fd118f79af4470822dd119f0da7446123aed118b4aab4462d0ecd118fb6a344614aaf5118b01ad44615526262ea88e94452a230cf77288c365c994da5118496b14463bba8511856ebe44613bab911865bb8283b22308014c88c59c5d22316a55488c5ffd9223167d4488f5285e223eaa15888c7eeda223087b4888c31edc2230a7b5088e5b858223d0414088c5b45fc231ed15f08c2a9dbc230b714f08c5a5ddc2317cb5708c20ad9c230a2b4708c58adec2317d35b08c824dac236be54b08cf465cc2333195308cb7258c2331014308c3615f42317ab5d08c596db423095b4d08c2cedd42309bb5508c5bed942308074508c2aade4231e6b5908c5dada42317eb4908c266dc4230a5b5108c7d6d842316bb4108c5fedf82308ab5e08c5f6db8230cfb4e08c7e6dd8231f935608c579d98230d0b4608c222de8230c8b5a08ea045a82384114a08c5a55c82316f55208c33d588230d8305a6610463c5af8118496ae0461b5ad8118476a60463edae811f4f097ccb502385e10496720462d4a8811862ebc0462cfab0118fddb404610f69011863db804614f6a0118be5b0046105680118515bff862c56bfe185e5b7f862f569fe184f5bbf861836afe18b2db3f8612b68fe1856dbdf861676b7e184ddb5f862df697e18403b9f861556a7e18f35b1f862ed687e18bf5bef861336bbe1852db6f863eb69be18b5dbaf862ff6abe18455b2f862dd68be18bedbcf8619f6b3e18fcdb4f86127693e1d370b8f87bdc2a3e19171b0f87dbc283e1f550bf786134ebde18b4bb77861b0a9de18fb0acb83dbc316a556f0c24b59bc30ae146f0c7c1debc31f275af0f4105abc348e54af0c3615cbc30cc752f0c7d858bc3e1e142f0c24e5f3c3c9e15cf0c2475b3c30bad4cf0d0ccdd3c3178d54f0df0750141c9e18496a27861a46f1e18fb6ac786c9fad1e18fb1a47862f1a576cf0f0c844d43c31dd360f0c594d03c308337f70cf86d7dc355c1457077b861a729ee19757bbb8611c2aee18645b3b863f268ee184e9bdb862fa6b6e1cb70b5b864226eaa0cb70c2005cdc3f4a10b3869b86100ac6e18fb0a1b862e0afae19171aeb87a942dae1d970a6b87d542eae18570aab862c0acae18682a2b86130ef2e1a4c785a1b65c308016970c59c525c31e2d7170c2ffd45c30ad16170c5b4505c31ed17e70c5a5d79c315e76e70c5ec539c317d37670c7f4d59c30c336670c7e4d19c30c537a70c254d69c30d0b6a70c242d29c30b8b7270e638549c31f036270c2c7509c30c237c70c7d7571c316fd6c70c5bb41ae998e18f16ba38617fea8e18b7ab238667c688e18b4abc38615da1f5cd870c2d0da1c3c2a14870c7935c1c31f4d5070c5d3581c386a14070f0685fec3e8a15fb0e3d85bec30c5d4fb0c5d75dec3d4a157b0c269d9ec31f0712c963d863ec2e760fbb0c248d6ec30cc36bb0c2b0d2ec30c834b6079d863ce2a7618b52b1d86125a87618691bed87d8c2bb61e8b0b6d863e0e9b618663bad861a72ab618f82b2d87b2c28b61f0b0bcd86190eb361e330b4d8614fa9361b5f2b8d86a712a3618fddb0d8610f683618f66bf5862f96bd618415b75862f569d618b7dbb5863cd6ad618bf5b358614b68d618fadbd5862ff6b5618b84b55863ec69561a133b95862e22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a71852abc9c613e2b2718fbab49c6126692718661b89c616a6a2718b658f64b84e308014138c59c5f8e317935e38c58cdb8e345970f80671c63c5aec718be9ab1c61466cc719987a31c63f26f47185a9ad1c61526d4718645a51c61196e4718fa5a91c7eec20dace238c5a0d08e33bb77c38c28cd70e3330f6c38c2d4d30e30a937438c7d2c1985a8718579b21c6e07609f2c438c79c5e0e316fb5838c77eda0e317cb4838c24adc0e30a3b5038c29ac8051c07184dea01c74f62ffb1dbd8afec6c1f6dfb1a07da7ec6d02aefb1fbd8abec70d62cfb1e4a8a3ec62ceeb230fbd8c5d84132db7b1f3d8b5ec72d6297b18fb082d5bcf631f61054f69ec61002c7b18f16a1ec73d62fbb18b64aeec63d92dbb18483a6ec6194eebb1862baaec613aecbb18f00a2ec7fd62f3b19e8cacec66632d3b19858a4ec62cfae3b1b5f2a8ec64126c3b19880a0ec63f76fdb1843daf6c618f6ddb1853da76c62f96edb18415ab6c61456cdb18b15a36c62f56f5b1859dad6c61376d5b18b7da56c61556e5b18f35a96c63eb6c5b18bfda16c62fb6f9b18fcdae6c61a1ad9b18600a66c62d4ae9b186c2aa6c7aa62c9b1c050a26c64a72f1b1ad9dac6c6fef6d1b18424a46c61282e1b186a2a86c686f6c1b1a80aa06c63c322822ff58c59c57d6309976f58c34e4dbd19eb1dc58bbac61272aeb1869cb3ac7ed628eb1e0e882adbed633d195b58ccc65ad632dc95d5865ac61002e6b18b38a9ac70d62c6b1cd18bf0c30d6308017d58f18c42ce1bab1853eb6ac662029ab18fddbaac610f6aab1863db2ac614f68ab18be5bcac61056b2b18515b4ac62c5692b18bd5b8ac62cb6a2b1859db0ac6137682b18b7dbf2c6100ebcb18555b72c63cd69cb18fadbb2c62d76acb18bfdb32c62dd68cb18bedbd2c63f36b4b1a472b52c6510294b1972eb92c62d4aa4b186c2b12c7aa6284b1e4f0be2c701424332dc58c5a95b1631e2d4c58c24b5d16309235458c348d9163bc314458f58c5e1631ead5858c7f75a163083d4858c2a8dc16316a35058c7f1d816316174058c35ddfe633d195f98ccc65be632dc94f98cc2c5de63167d5798daf959e6320934798cc405ee631fbb5b98c21edae630a7b4b98c5f2dce63082b5398c58ad8e6317ab4398c596df6630b3b5d98c26edb66316fb4d98c201dd6630aab5598c79ad96631f5b4598c5aede66317fb5998c7e6da6632e5d4998c3615c6630c3f5198ea4c586633bb74198f54c5fa6380a15e98c94e5ba637f7b4e98c7d8dda6308495698c35159a630a654698dd9e5ea63f8d15a98d93f43ed9d5318f38a54c62d4ae5318496a94c61a46c5318fa6a14c62e9af9318b84ae4c63ec6d9318fe2a64c6ae76e931b77d87db352631e716498c5a9512630d237898c3415626316056898c2e3d22630ccf7098e78c542631f4d6098c5d3502631ecd7f18c5c257c631f636f18c7f14593d9e318b52bb8c61a46ae31c050b38c64a728e318fb1bd8c62e4ab63184219ac4bac6308014b18c59c5cc63ba315318f28c58c6317014318c23c5f4630cf156e86e8c61002da318b38a68c61602ea318578aa8c62de283d0e518ff0c5146316777918c26dd646382316918faa852463fc317118f544544631f776118ec3843f6d823185dbbf0c66162eaa0de18c2005b8631e2d4e18c7fa5d863b3d15618c779598630be54618c311de8630d675a18c773da86308ef4a18c57bdc8630c1f5218c240588630d014218c7cb5f0630aad5c18ee745b063091f4c18c7c15d063eaa15418c59bd90630c5d4418c2955e0630af35818c5bcda0631ef34818c27cdc06315f35018c7e4d80630c534018c594dffa309535fe8c2d4dbfa316334fe8c2acddfa3087357e8c232d9fa30cb347e8c774defa308f35be8c5d2dafa30bb34be8cf64dcfa33c2353e8c28658fa30cc343e8c2b0df7a3dbd15de8c5ff41651dbd1c5e8a6f463ed2ebd19429aaf463c4acbd1846c8d7f317a30a8379e8c23e53741b3d18b38b4f477ba293d1c6e8b8f4615e2a3d18b78b0f463f8e83d18493bf74754a20946dee8c59c5bba308f14ee8c33c5dba3161756e8c7c5d9ba3aa5104736374793a2f5d1dce88cb9b6ba31e2d6ae8c248d2ba30d7d72e8c2df54ba30ca362e8c57fd0ba31e3f7ce8f67441185b9d1a653baa83b3a326191ddb667461246e9d18f51ba54353a339f90496727463c5a89d18491bc7463fbab1d1841eb4746154691d18b51b87462e0aa1d1fe68b074614fa81d18fddbfb4610f6bed18be5b7b4610569ed18bd5bbb462df6aed18f35b3b462ed68ed18bf5bdb462ff6b6d1a472b5b47a5a296d18f38b9b462d4aa6d18496b1b461a4686d1eb10beb463e9abad18ba6b6b462e129ad18fb1bab4684ceaad185e2b2b462e228ad18ef1bcb46143ab2d19b5c962eba5a316a54968c5e35c5a31ecd5168fe88585a308514168c229579a1fcd1d2688303b79a30c016e68c24b539a3096b7668c23ad59a30c1b6668c2b6d19a334237a68c7d2569a333c96a68c22d529a308617268c5e74fc2da4d1e468b1347f1a284d19ddb830fbf1a316715c68c5f4db1a308334c68c7e4dd1a316535468c58cdf2a1c8d18424a2347f442f0d18496ac34766a2d0d185d6a4347fe42e0d18ba6a83462b9ac0d1dfa8a03462f56ff518be5ab8837ea31e716fa8c5c253ea30c0177a8c348d5ea30a7d67a8eb8851ea3087b7ba8c29ed6ea317cb6ba8c20ad2ea3162b73a8c2f2d4ea309eb63a8c306d0ea316fb7da8c79ad76a31f5b6da8c24ed36a31e9975a8c7d8d56a3682965a8dcfed16a351ed79a8c2fa41281b351ff90b4d462e9a93518ae6b8d46125aa3518691b0d4614fa83518fddbf54610f6bd51863db754614f69d518be5bb5461056ad518515b35462c568d518bd5bd5461676b5518b7db55462ff695518bedb95461276a5518fb6b15463ec68551d8a89ddb3f2a33a1f5ca8c59c5b2a31e334ca8c7ecc6315e9518fdfaa5463e0a45aae4a8c23849ac98951856abc5463c6a0c2cd8a8da0a47b29d15184fda4546b5eae1518515a85463e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7898542ade263f26d78985a9a5e26cb16e7898567a9e2614e6c78986b9a1e263e96fb898b41aee262e3af570edc4cc23c147d9b89862eb2223d7130a3f55c4d9e2c16edcb8985ffa2e262ffef389853face262cfed38984bfa4e26195ee3898b9fa8e27fb12c389862ea0e262ffefd08fec4d64fd7b1309bd6a447762617fe9d898bffbb6263d6aad8984da859fb9b1316a546c4c2ffdeb1396895ac4e6625ab13e5894ac4c2e4d4311e58985ffa96262ffec5898b3fa1626107ef989c4c4ae62618bad989f4848327b33130bff74c4c5ffd5313d18964c4f54242cfd8989bf3fbc626b27eb189869cbb223a3130bff48c4f6a25c313830950c4f7a242c7dc1898474a0627f412fe89a51fafa26e31e1eb8ef44c2ffd3d131e9f7744f59c56d11ae898508b3a262c228e898f80bda26192209f0db44c2ffdad13e9090f4f65a262d4ae68985ffa9a262ffec6898bbfa1a2614fefa8985c9aea270612da898f38a6a263f76ea89853daaa274512ca898be5a2a262c56f2898fa6aca262f56d289849da4a262e12e289a4728a74b45131fbb6144c29ed051317cb7e44c58ad791317ab6e44c24ed391348e505167b2262ffeac89c444b322612ee8c8984debd2270912b4899440b522618fa94898fddb92262f96a4898b7db1226bc2efd00c244c2cedf1131f3b5c44c5f2db1130a2b4c44c7eedd11309fb5444d785c14f9c889cce085a7b111316a57844c2e4df981b0898f4fb42272e1290899a29b82261916a0898b45b02263d1680898fc9bfc262ca6bf0985a9b7c262fa69f098f19bbc261aa6af098538b3c2618e28f098400bdc262ce2b7098fe8b5c2618625a1acb84c2ffdce1399c10f4f69c262ce2c70985ffa1c262ffefb098fffaec261916db098b45a6c263f26eb098b29aac2613a6cb098be9a2c261816f3098f19acc262d6ad3098fa8a4c2611a2e3098538a8c2618e2c30984449d25b06136f4f0b527f42733820c9ede84c5985ba13a2f13ce0674265dbaed098428830e35a130ae96684c36f51a1333c9176e7d4263d42b5098b6083383aa1316a54a84c5ce5ca13fd015284c9fdc2df5c509864e87db30a13175b7c84cd64d4081b9098561b64263e3a9909b525836b3d213de095484d94bd921308014484f11c5e2139c715884ea825a2130c714884c29c5c2131f935084c22c582130ab14084c2bcdfc13094b5f04e69c43e01de098bc9a782614a6ee0986a9ab8263f26ce098b29a382616a6f60984a5ad8261596d6098f45a58267b26dd70f304c31c54c130a716304c5c850c131f410f807e82611d2ba098b8cb682619329a098b94ba82753a2e040d504c31c594130a714504c22c5e4130ab161386c8263ce2d2098b52a482613cae2098452a88262e12c2098fc6a08262e22fc09a8f68f953781316a56e04c2b3d38130b2566047b02611a2ac09a7a787d439813092d4604c348de8130c3d5a04c58f5a813d5714a04c2b3dc8131fbb5204c23a5881317cb4204c306c3fb1f80986069eccb70130bd54cb876027bde29809a736ba026ba56a8099863833db90131e714404c7dede0130cfb5804c5f2da0130a2b4804c5eadc0131e3b5004c28b58013162d4004c7d345865fff18691affc63d7adff19630b67c33fe3092d77f8c788d5fe33cf367f8d2a151fe3348b7bf8d7f244395b7f18691b5fc63ec697f18ba68d08bcfe30ab553f8ccc7d8fe30c0d43f8c7955f7e316555df8c2255b7e30a954df8c2005d7e3167155f8c7ffd97e3091545f8c7c05e7e3179359f8c794da7e31f9349f8c254dc7e308d351f8c274d87e308b341f8c5acdfbe31e0b5ef8c582dbbe30a194ef8c5ed5dbe308d156f8def5d9be31e1146f8c2ca5ebe316315af8c2a25abe317fd04ba657c7e5e20a9ef2f8c26cd4be31653150f717c62f1a3d94c2f8c35a41b59f9f18afa9477373e309bd4628767c62c5a99f1851dba7c62c76a9f18be5b27c6105689f184adbc7c63eb65e6ad8f8c5bdda3e31fc90f2c647c61802e1f18496a87c6102ac1f1860aa07c6142afef18f23afbc74de2176eef78c369d3de308f77778c5edd5de30db76778c221d1de316777e607dbc6c7f26498db78c303533a1d6f1855aa5bc6663ee6f19b579f98b4de30d236378cfe2d0de30a3b7d78c58ed75e317cb6d78c20ad35e30adb7578c5bed55e31f5b6578f83c515e34a8510587cbc613eab2f1abe4b4bc732e216dec978c5985c5e3e7b15178c5a9585e369514178f13c5f9e322595e78e93c5b9e34ca14e78cc3add9e358155678ed3c599e30b934678e03c5e9e3537b6a786d3c617fe3614ea78c5a9529e30cb97278c2ed4d469a4f18fb08251b89e30c5d4278d6055f1e30bff5c78e63c46c29d8f1851585e6b31e316a57478c7ffd51e30b936478c2b7511e309dd7878c777561e390f16878c2ed441d590f1b812a83c3c1e3178d056a683c701e2c0f1a650bfdc301e31f610b4f7fdc7bee2bf718fb08351bbee31fff4fb8c83addee35de557b8c24b59ee31f6d47b8c8965eee3537b5bb8d74adaee309f54bb8c7d85cee3094763b869dc732e21f46e3b8c20050ee31f617db8c267d76e31f1f6db8e75c4173d9b718bc6badc78b02ab71853eb2dc6185a8b718f1a85d53e6e3092359b8c348da6e316fd49b8c27f5c6e345e551b8c5e3586e3c58141b8c778dfae368290baa6f5c732e20bdeeeb8ee5c419859d7186b0bb5c63cc2ad718442b35c76f021f00c6b8c2ce42d49f5718b588d58b6ae30aa90f0e755c6125a95718691b95c6187a0a7cd2b8c5a958ae30bff42b8c364df2e30b9304ff6e5c63c5ad971fbb08e20332e329ab60387a5c63ce2a9718691b25c62f1a89718fc6bc5c63ec6b1718b84b45c670c61efac8b8c77ec3ec5e1718496a85c61a46c1718fb6a05c61676fe718f9daf9c62f96de718515a79c618b6ee718badab9c61476ce7184fda39c63ec6f6718bc6ad9c7e2a2c580eb38cd14d2ce30c8b7338c5a2d4ce31f936338c594d0ce317d37d38c78cd74e30c716d38d53fc14e19a718400ba9c62ce2aa718460b29c617a2) (ReplayFast.packedGroup 6 0xdda98b4687f333b53160d76d4c20055b53167166d4c5a951b530bff7ad4c5ffd6b531fff6ad4e4aa52b530ae172d4c5b854b531ee162d4c581d0b530d077cd4c5e1d73530a476cd4c2d1d33531ec774d4c2f1d5353082764d4c589d13530d2778d4e4bc563530b9368d4c2ed52353094770d4f9aa543531f0760d4c32e50353d6a97f54e9dc57d530ab56f54c5d453d5309d37754c774d5d531f936754c594d1d530c8b7b54c232d6d530b4b30bf75aa6ba5696a99440910d3cd531e2d5354c34e58d53175d4354c844df55309d35d54c774db553e9614d54c7e4dd55316535554c322d955308cb4554c26cde5530b4b5954cf64da553b909060c64aa617fee2a98bffa8aa63ffec2a9de84a0aa7a392fca9f794af2a614fedca98b3fa72a612feeca98be3ab2a6142ecca98feba32a6195ef4a984f7ad2a62e7ed4a9852fa52a615bee4a98600a92a62ffec4a9864fa12a75a52f8a98b1cae2a61272d8a9869ca62a610cae8a98407aa2a612eec8a9ed00a22a686fef0a9a6ffac2a78912d0a98b7da42a613f6e0a9a2bfa82a62f96c0a98515a02a61282ff298675afca63e76df298f94a7ca651020a98f794c5a955e53f7296794c2e4d1e530bff40a47dca617feb729dc14b5ca63dfe97298f13b9ca62e2ea729849bb1ca61b5e8729840fbeca63d7ebb298bbfb6ca613be9b29de94baca62eeeab29869cb2ca68f168b298638bcca614e2b329d7c0b4ca65ea693298b45b8ca63d16a3298b29b0ca616a683298f19bf4a61aa68f08de94c2ffdba531e9f4e94eb4a5da53163966946b4a6567e99c0e694c5a951a530bff7a94c2ad56a53651f6a94c24e52a53160f7294f14a54a530a854f14714a62ce2852985ffbe4a78c52b929ece0b64a7338299299a29ba4a61916a9298b45b24a7985289298fc9bc4a62ca6b1298b67b44a62fa691298f19b84a618e2a1298538b04a7e05281298bc7bf8a6ee2ebe298be8b78a7dc5209f0cf14fb0a42d9dee298400ab8a63ffece298f48a38a62e62f6298f80ad8a62f26d6298fc9a58a611a6e62984e9a98a63c221750e314c5a950c530bff7d14c2595745348e56d14c5ead34531fab7514c21ad54530c6b6514c5f2d1453082b7914c28ad6453162b6914c33ad24530a1b7114c2a6d44530c2b6114c2c6d04531f3b7e14c77ad7853ec296e14c5b3d3853d9c160c47b0a79852ac299a29a670398530c8b4614c5a2de8531e8b5a14c7e4da85316534a14c2d4dc85317d35214c78cd88530d534214c31c5f053e82905386e0a77f92d8299c47a60a721122b3af414c2005505316716414c7cc510530cb16e387c0a62d4ab0298b94b40a63d8a90298b52b80a611d2a0298592b00a63e32802984f2bff27b1e216eadfe4c5a95bf930bb54fe4e8f25df93bbc957e4c32e59f93db8947e4e2125ef93f3495be4e5f25af9399c1044f65f273382e7c986a3a9f26185ec7c98baba1f263cdefbc9c360baa83779399c16de4f8f253793db8975e4fcd255793b34965e4c5edd1793088779e4c365d67930db769e4c79dd2793e6c1596078f27669208f6d1e4c31758793f04941e4c5a95fb9399c95ee4c7fa5bb930cb94ee4e3725db930a2756e4c345d9b93804924ed637262d4af5c9d2e4ad7279582d5c98423a572612cee5c9e9249edeb4b931e7162e4c348d0b930a8d7ce4c5a3573930dc76ce4c205d378199c9f5c4ba7279392a9c9d8e4879db9393f1c944e4ec7241b6df1c9d960ac727c1122f52e8e4c300523931e7170e4c5a9543930bff60e4c5ffd03931fff7f64c2f557d9392c96f64c21053d930c417764c34255d930b096764c5d1d1d9317c77b64c289d6d931e276b64c5c9d2d930c097364f76254d930b936364e6b250d9308877d64c34e57593af816d64c5d7564919ac98b52bab261972aac9b57ab2b2765928ac9856ebcb26137a88a0d964c348da5936cad3d7a64b262d4ae2c985ffa8b262ffec2c98fffa0b27de92fcc9862faf32614bedcc98f2fa732612beecc985afab3262dceccc9846ba33262c5ef4c986b7ad3261b6ad4c985c9a5326624ee4c98fcfa9326776ec4c9b3c5a1326711ef8c98be9ae32610eed8c9862ea63263f26e8c9865caa3262c66c8c98b38a2326137af0c9998cac3266112d0c98b3ea432613e2e0c98fdda83263e12c0c98be5a03262f56ff4984adafd266682df4985aaa7d263e9a38bcf7a4c79c55e9316a567a4c2ffd1e9317ff7ba4f76256e93d3496ba4c78252e93090973a4c285d4e930d1763a4c5c5d0e930a977da4c2e4d76930ce76da4e6705369316a575a4c31755693175d65a4d3d2d16930cb906d37cd26611e1de6d9a4c34e55f01d3498b52a4d2617fee3498bffa8d278a92c3498fe7a0d262ddefd4984f7af5262fdedd49840fa75263c3eed4985c9ab5262d4acd498f37a35274a92f549865cad5278e42d549c8f8a552691cae54999208fcc34a9334d34ce0715262d4a854985ffbe5262ffeb949d0a4b65263cae994985ebba5263faea9498b1bb2526126e89498f9bbc5261726b1498f6bb4527c2929149d05085d5bc293678b06cb685279712c149cb24bd9230293163f7f24cc23d7c9396716f24c2ffd3c9334530f4f7b926125aae4998a6b392650da8e4986de87db3ec930bff58446d9261002d649d744859c32c9316a57324c2e4d4c938a496324c5efd0c93089f7d24e6705749316a56d24c317534933cd37524c32e55493637b6524c3394d2f18a49d424bc92610defc48d924e9c245ea5d2498f42a4926150ae2498587a89262c9ec2498597a0926ed1a55c0fe24c5a9578931e2d6e24c2cbd38933bb77624d9e2d589317d36624c28cd18937b7f7a24c36dd68931f936a24c2d4d28930c5d7224c32e548930a736224c35cd08931f4b7c24deded70931e856c24c2a153093658b7424fee242c9da849d824b2127e0928849cce08367be093908906cf6c1279b12d049ccb8a41265356e049cdc4a81268bb6c049edc4a01262d4aff898f16afe26147edf89b3c5a7e26776eef8985bbabe262fa6cf898519a3e263d0a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2378ccf466563335c630fb1746662d4a91998496b86662f1aa1998be2b06672fd28199dcb0b83c3fd33da1906916fa67cd32de99ae95a7a67a082ee9998d5aba6618bace999440a3a661aeef699854fada665356d6999d43a5a67cfe216def34ce84654d3386990b6f71a6618ba1654c34cdbf5c153dfa998b52aea663c5ada998491a6a6617feea998bffaaa663ffeca99c98ca2a66135af29984beaca661afad29985bea4a663efae2998651a8a66124ec2998593a0a663e2efc99864baf2662e6edc998fd7a72662c3eec9985dfab26611fecc998b7fa32663cfef49986afad26725e2d49985c9a5266176ae499e58ca9266110ac4998b52a12662e72f899e84cae26613ead8998f1fa6266776ee8998519aa26616a6c8998fa5a22663e86f09986d2ac2662f4ac718e84cc200521335d2b704cd39b54133cfa9604cc267d01330c5d7f8cc7ddd7e331e0d6f8cc230d3e33094b778cc5d2d5e331f4b678cc7e4d1e3309537b8cc2d4d6e3317936b8cc36cd2e330a33738ccf08d4e33e609050c71c662d4a871984fabec66ae16bb19dae8b6c66e8329b19862ebac663f1eab1986429276b96330d23458cc58e5e6330d39598cc7ddda633da19257564c662ce2e3198b52a8c661246c31985ffa0c662ffefd198fffaf467fed2dd1985c2a74662f0aed198fc2ab466108acd198622a3466170ef5198fc3ad46614ced5198f33a54662caee5198ee7a9466179ec5198517a14662e5ef9198457ae4662d5ed91984d7a64662f5ee9198b91aa4661726c91985daa246701d2f119c70cac4678232d11994d5a44669cdae11984faa7863423309f55c04704662d4a81198402bf8663e0abe19a2edb7866197209b6cf0cc5a95dc3329ab570cd176d9c33b0e906976386618baf619d074ad866105ed6198b52a58661a46e619cb74a98677012c6198f17a1866156afa19ce0cae8661972da199440a686613baea19859daa8663e76ca198be5a28661456f219862dac8662eb6d219851da48663f76e2198435a88661ab6c21984fda086691cafc19cdb8af0663ec6dc198f5ea12233833092d760cc26dd58330d39660cc7c151833338f7a0cc594d68331dd36a0cc7ecd28331f8b720cca6ad4833e7e9620cc7eed0833087b7c0cc5f2d7033082b6c0cc256d30330b3b740cc7d6d50331755640cfc06510331fed26e77c066125ab0198fb6b4066123a90198697b8066112aa0198b2ab006615e680198af9bffa63f26bfe985a9b7fa62f269fe98559bbfa61916afe985d9b3fa614328fe9860cbdfa6f156b7e99b27b5fa65cc61f68cbf4c5e358b01e7e9f1f4a9fa61676c7e98f9da1fa62f96fbe98515aefa62eb6dbe985dda6fa61ab6ebe984fdaafa62eaacbe9853ea2fa6125af3e98691acfa6193ad3e985eea4fa63fda8d80f1f4c24b547d30bff61f4c7ffd07d30a7d7ef4c32757bd31f6d6ef4c23b53bd31fed76f4c7af55bd31e3d66f4ea7a51bd30af77af4e57a56bd39ee96af4c204411a195e98b52b97a61a46a5e98badb17a611b685e98be5be7a62c56b9e98b7db67a63ff699e98fb1ba7a62f8ac5f0d4f4c348d93d3179944f4c2165e3d3082958f4c2045a3d30d0f48f4e7ba5c3d3175b50f4c236d83d317cb40f4c58adfdd316fb5f74c7fedbdd36e6b0fb167ba61a46eee98eeaabba63daacee98bc6a3ba62eaaf6e98fb1adba616b6d6e98b15857eb2dd316a57374d74ad4dd3d0416374f3ea50dd309b77d74c34e575d31f056d74c5ce535d316a57574c348d55d3fce96574c5d9515d348e57974c5ead65d30a6b6974c5f2d25d3092b7174c2fed45d31dfb6174f23a505d326870fb17f3a6750ebce98f17b73a6156a9ce999c7bb3a62ca6ace985f9b33a610168ce9a91abd3a614fab4e98496b53a61a7a94e9864eb93a63edaa4e98ff6b13a7ffe284e98b7dbe3a62f96b8e9851db63a6145a98e98f26ba3a61a5ea8e9844a85f5391d3092d4474f17c5e1d3c509053e6c3a6e832d0e9a6c5a43a61a1ee0e986428293b41d30c0d0417703a7a9e26814c074c7d84105dff698400afda62d4adf698f16a7da617feef698bffabda63ffecf69dbd4a3da62bcaf7698ef2adda617cad7698623a5da62c8ee76986b3a9da62ecec76986aba1da62f9efb6984b7aeda619dedb698f77a6da63bdeeb698ff7aada6143ecb698480a2da61a02f3698f96acda6155ad36985c9a4da6176ae369c334a8da613eac369ad1aa0da62cdefd698b52af5a6110add69eab4a75a69e96ed698b1cab5a61972cd69845ca35a6176ef5698f7bad5a62ebaaa68eab4c31752ad30a5572b4c2bcd4ad316f362b4c27cd0ad315f37cb4c7e4d72d30c536cb4c254d32d30b5374b4c232d52d30cb364b4c30cd12d3174b78b4c2ecd62d33d9368b4c29c522d30ac370b4ef9a542d30bb760b4c34e502d30a197f34ea9a55f51be699440b79a613ba9e69859dbb9a63e76ae698be5b39a614568e69862dbd9a62eb6b669851db59a617f696698435b99a61ab6a66984fdb19a691caf370c334d74adf4d35a355d34f3ea5b4d30bb74d34c34e5d4d31f0566346a9a614aaca698579a29a63de6f2698af9ac9a750e2d2698fc9a49a62ca6e26985a9a89a62c66c2698559a09a610e6fc698465af1a63ba6dc698479a71a61766ec699ec9ab1a7b7a23c22e634c59bd18d31e0d7a34c5d7568d30a556a34c2bcd28d316f37234c7bcd48d309f36234c57cd08d3a8717c34c7e4d70d30c536c34c594d30d309537434c2d4d50d316336434c2acd10d308737834c232d60d30cb36834c774d20d308f37034c30cd40d3174b6034c2ecd00d33d937fd4c29c57f533c236fd4c28653f530ac377d4f6f455f530db9059473ea62d4a8fa9865cbdea651024d8cdbd4c2005af5316714bd4f0ea5cf530ad153d4c5b458f53fba943d4c7d8411cdfba98442aeea61762dba98be9a6ea61466eba98fc9aaea616a6cba98645a2ea61196f3a98fa5acea67b26d3a98473a4ea668a6f808f1d4e65c43dcda3a9841582a6b875308854ed460ea63ce2fda98691af6a6151a) (ReplayFast.packedGroup 6 0x17056b5cc2ad52d730895735cd566414e1a6b98f16b1ae6124686b9f95cbeae63d5abab98b51b6ae63f8e9ab98613baae6122eaab98f57b2ae617de8ab9caf8835dbe5730c01595cc79c5a57316a5495cf52e5c5731f81515cc310585730ae1415cc3425f9731f875e5cc591db9730b274e5cc221dd9730d47565cc2b1d997351dd465cc231de97317395a5cc26f554a1d4b98b52a52e7de72e4b98af2a92e6148ec4b985e7a12e63f9ef8b98b0fae2e62f6ed8b98f37a62e63edee8b98b82aa2e6a3bac8b99ddba22e62edef0b98be9ac2e61866d0b98fc9a42e612a6e0b99920a82e61916c0b986d9a02e62e72ff39b17dafce614d2df3995d4a7ce63d9ac820f79cc5a955e73db39679cc369d1e731f077b9cc36dd6e730bb76b9cc26dd2e730a77739ce84654e731fb7639cc31dd0e730ab57d9ccd27d76730c5d711c76ce618029b398f38bace62d4aab39e46cb2ce7d2728b3984e8bcce62ba2b3398f04b4ce62c0e93398f33b8ce62ecea339864bb0ce63d2e83398b82bf4e619cebd398ef3b74e768a29d399ddbbb4e618cead398be9b34e618668d398b42bd4e63f26b53984a9b54e61916953986d9b94e62e72a5398592b14e6c5f68539a575be4e614d2b9399863b64e62bf29939d1d485cebd2730801549ce10e59273ce39449cc2c05e2731787589cc249da2732113489ce9dc5c27309d3509cc774d82730947409cc331dfc731f935f1cc594dbc730ab54f1cc2255dc730c8b571cc7bcc8891ce39db1ca38e62d4af6398617b88e36c7316a56b1cf98e52c730b85711c798e62d4aa639c31cb18e62f9ee238c31cf08e5f4739a395d1cc577db473170537eb668e62e0aea39e91caa8e65d5eca398645a28e66d5ef2398fc9ac8e6771e1f5ee91cc5a952473a239711cc5ce49e95a239fb78824bb847316a5411ce8465f8731faf5e1cc5c15b873677b4e1cc5f4dd8730c33561cc7e4d98730953461cc322de8730db35a1cc5ce5a87309bd4a1ccbabdc8730c19521cc59f588730a692dbd610e63ce2f8398691ae0e791b2d839862ea60e7afb2e8398b22aa0e63c8ac8398bc3a20e62f9ef0398fd7ac0e61412d0398537a40e6618ee0398411a80e61386c0398b82a00e6185effd98597aff662e76dfd9da28a7f661056efd98b27abf661756cfd9854da3f663bf2f7d985fcadf662bd209b0ebece84652fb3abd973ecc844d4fb3a77163ecc774d0fb309477decc331d77b316536decc2ad537b3089575ecc7bcc2ca9abd9f9ecb2f662d4a8bd98b9cba763e7b3080159ecc78b5a7b31de549ecc2f95c7b31dcf51ecc240587b31f2d41ecc2dbdfbb3166f5eecc5c15bbb30a554eecc2bcddbb316f356ecc7bcd9bb309f346ecc57cdebb31f935aecc314dabb316534aecc254dcbb30b5352ecc58cd8bb30cb342ecc774df3b30c335cecc2ecdb3b33eab4ceccf86c571de9d9e46caa76763b2c9d98637a2766173ef1d9eb7882f7b63b30d2368eccc31d23b31edd70ecc2ced43b31f3b60ecf454503b317cb7f6cc28ad7db30c5b6f6cc5d6d3db30a3b776cc7eed5db3086b676cc356d04318ed98fffbdb6791b2b6d98586b5b662d8e96d984e3b9b6617cea6d98ff3b1b663bae86d98f97beb6611debad98577b6b663e7e9ad9845fbab66137eaad986dfb2b6610be8ad98fdfbcb662ceeb2d985dab4b661a7292d9cc6cb8b6613eaa2d9d08cb0b663e3e82d98befbf36611bebcd98b82b7366156a9cd9844abb3665356acd9a575b336618ba8cd98b2abd36615e6b4d984f9b53662be694d98fc9b936612a6a4d985a9b13662f2684d98645be3661866b8d985d9b6367260262facc6cd74add1b3d041546ccc31c6355c8d98b52a23661246f0d985ffac3662ffed0d98fffa43661686e0d9d1aca8366161ac0d98f51a03662d8eff5984e3afd6617cedf598ff3a7d6613aeef598eebabd663e5ecf598477a3d6615def759859fadd663e7ed759845fa5d662d7ee75986dfa9d6610bec759c978a1d661726fb5985daaed6796b2db598b1ca6d661972eb598b3baad662c1a99d0e5acd2bad16b3d35979acc34e566b3fe990b3b74d663e3e9359ff4cb8d676de21676d1acc200586b316a541acc78b5fab30bff5eacc5ffdbab31fff4eace3e65dab30ac956acc5b259ab31ec946acc241deab30b075aacc329daab316a74aacc315dcab30a5752acc255d8ab31f5742acc575df2b317d75cacc20ddb2b30c374cacc78ddd2b30d3754acc2cdd92b30b9344acc2ed5e2b3c65958acd74ada2b3d04148ace7965c2b3815950acd10d582b328815f2c605662d4afe59865caf966132ede59847082d5b3cb331ab772cca2055cb30997672cc2d5d1cb30d397b2cc7c156cb329ab6b2cc30352cb33a87732cc335d4cb30ab5682c7196613ea8659d08cbe96619aeba59c12cb69672f629a598b52ba96616aeaa59855ab2967e4b28a598b1ca6163e4b30885592cf8965a4b30d39492cffa64132de2598691a8967a0b2c259ed0c8265b04b30b577e2cc7d8578b30d236e2cee16538b31639762cc24e558b30b97662ccc6ad18b31fbb7a2cc21ed68b317cb6a2cc20ad28b3095b722cc5bed48b30a5b622cc7d6d08b317fb7c2cc5d55e331b8598b52b61666fee9859865cba1661172a85984cbb21663e0a4698c42cc24b5e0b3178d582cde3a58331d059840ca41662ebae0598b59a81661366c05986d9a01663f26ff998b29afe6612a6df998465a7e662e96ef999ec9abe661586cf9984fe8d63b1f3316a57bccc78b56f3309236bccc2ffd2f3317ff73ccc7ffd4f33fa9963ccc5ab50f331ead7dccc5f75773316a36dccc7f1d37330c2775ccc585d5733091765ccc28dd17331eaf79ccc2fbd67330cbf69ccc2dfd27331f7f71ccc2cb547330c7f61ccc597d073392f17eccc2e4d7b330bb56eccc22153b33be9976ccc58e55b33093966ccc34e51b330c0f7accc35dd6b33fe996acccc6ad2b331fbb72ccc21ed4b33d04162ccc5f2d0b33082b7ccce84657333095b6cccc5bed33330a5b74ccc7d6d533317fb64ccc5d551333)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2858beea8a16187ac2858b1ea0a161ac6fc8585b1af216104edc858513a72163c2eec85868bab2162d5ecc858ef7a321611fef4858f2fad21616eed48585daa52177e0ae48584faa92162d3ec485851fa12162e0af8859ddbae216a3bad885da28a62162fa6e8858619aa2163dbec8858567a22163f26f08584a9ac216164ad0858645a42161b66e0858b9ca82170612c085b17da02163f76ff058534b10237e0bba896f82f3c143dbd9f058b52bbc162dcaaf059f98923939e0b169f4782c2ad5ee0b36af5b82cbabdae0b349f051f65c161802e7058b52a9c163ffec705dc82a1c163c82fb058683aec162e0edb058553a6c163d4eeb058b2baac163caecb0586aba2c1611aef30585ebacc16146ed3058b9ba4c163e6ee30586cba8c16176ac3058b82a0c176a0afd05b335af41618badd058baba74175a0aed05b7eb82b5b5a0b0a0d6682c5a951a0bc8d97a82c5ce573e1b5058b52b541613ea95058babb94163daea505e0a8b1416a3ba8505856bbe4162e72aa50dc82c79c5b20b16a54c82c24b5d20b0d235482c7ffd920bc8d94482effe5e20b097d5882c23f5a20b0cfd4882c2bf5c20b1e635082c258d820b0d274082c5c9dfc0b08975f02c2a5dbc0b17af4f02c287ddc0b1f7f5702c2d7d9c0b1dff4702c23ddec0b0bb55b02c5c15ac0bb8054b02c27d5cc0b0d9f5302c24fd8c0bb4514302d4775f40b3bb75d02c273db40b1ddf4d02c5f4dd40b0c335502c5a15940b1f934502c254de40b17935902c322da40b0db34902c5ce5c40b09bd5102c2c95840b2eaf4102d8bedf80b0a195e02c29a5b80b1fc94e02cf6bdd80b1df95602c213d980b0c9b4602c2a6de80b169b5a02c5f2da80b082b4a02c28adc80b1f1b5202c7ead880b161b4202c79e5f00b33c93e146e0162d4ad80586cfa6017e00ae8058672aa01691cac8058511a20165c6617aaf802c5a95600bfff96802f2025200b0a237002c2615400b16856002c213d000b46b704e77ffe6dfae1ddedffcc7ffdbff387f94ffcc317ddff3165f57fcc357d9ff30b4747fcc5d1deff30ae75bfcc5b9daff30a2f4bfcc58bdcff3096f53fcc35bd8ff3389f043b61fe791b2fbf985daaefe74772dbf9d9fca6fe619a2ebf98f03aafe62ccecbf985b3a2fe62fcef3f9cc6c85a5b67f3c8d969fcef7e527f315e571fcc591d47f3176761fcc5f3d07f30cef7efce6364123dbdf98b52b77e74bf29df986bbbb7e63eeeadf98f3bb37e61b4e8df98f83bd7e62f6eb5f986dbb57e6110e95f984dbb97e62e72d808d2fcf23658bf3d1f942fcc31bdf3f3087f5cfcc7c9db3f308a74cfcc7a5dd3f30a6f54fcf410593f3170544fcc2e7de3f3830958fcdbf5c17bdd1f9f77ca47e63cdee1f984a3a87e6153ec1f98617a07e6113efef98673afbe6acd6def99863a7be61a8e5d2af77cf3be55df30a0d4b7c73be615c28ef98b03bdbe62f0eb6f98523b5be63d8e98d8cb7ceebe5cdf30b85537cc7e1d8df31e67437cc2f3df5f3172f4c6c6ebe715f2daf98613a6be6122eeaf98f57aabe617decaf9865fa636315f30801797cc300565f31671697cc79c525f31fff717ce7ee545f388f9617cc7e0505f30c417e7cc342579f30b276e7cc5c1539f3b4f9767cc231d59f3331f667ccdabd19f30ab57a7cdde9d70f1b4f98b52b53e617aa94f9efdcb93e6618ea4f9859db13e63e7684f98be5be3e61456b8f9851db63e613f698f9c0bcba3e62dcaa8f9d528b23e62d7ac650c47ce71e5e1f3e0f9587cc325da1f31faf487cc587d3cf1e0f98600a83e63ce2c0f98b52a03e61a46ff79ecbcafde6148adf798b22a7de6128aef7984b3abde63f9ecf798b82a3de78af2f7798b9cadde6137ad7798b3ea5de63f76e779843da9de62f96c7798415a1de61796fb79860daede62fd6db799928a6de61872eb798534aade61122cb798fc8a2de61282f37986a0acde746f2d379b17da4de61032e3799555ac7c346f3080161bcc59c506f316b37ebcc26cd7af30db36ebcc7e4d3af3165376bcc254d5af3179366bcc58cd1af31dd37abcc30cd6af31f016abcc2d452af30a7172bcc31c54af317311e6f715e6618e8579859dbe5e62f96b9798fdda0c23b2f316a54cbcf69e5d2f3dfb954bccc31d92f30b3b44bcc7cede2f317cb58bcc28ada2f30a3b48bcc7eedc2f309fb50bce05e582f316e51d43605e61a46fe798b16af9e6145ade798bc68bcc33cf316a5773cf41055cf35d2b673ccc31d1cf34f4b7b3cc5b956cf31e656b3cc23952cf32bf3733ccfe2d4cf3c809633cc28ad0cf30a3b7d3cc5f2d74f316fb4ff8769e618029a798b52ba9e6125aaa798691b29e6102a8a79860abc9e6142ab2798fb3b49e74de29279c284b89e62dcaa279a472b09e7c1e282798535bf1e67e62bc798495b71e62d7a9170ce3ce31e5d8f3e079563cc587d98f345830bb7631e61002f4798b38ad1e63ffed4798fd7a51e6125ee479bce2a91e62e0ac479998fa11e66d5ef879855aae1e66c36d8799757a61e6f25ae8798538aa1e63caac8798b29a21e61182f0798569ac1e63ba6d0798468a41e611121e10f03cee8e540f3dfb9603cc317500f330c77fdcd74ad7f73f6f104f377ee7c47216a4cfdcc79c5df73092d57dcc348d9f730a8d47dcc7a35ef730dc75bdcc5bbdaf731ff14bdce0ea5cf730a3b53dcc58ed8f73093b43dcc5f2df773082b5ddcc58adb7730b3b4ddcc2aadd7731f5b55dcc29ed977330c745dccf2cde77325c759dcc2945a7730ad549dcc2755c7730b150f8868ee63ce2c3b98b52a0ee61a46fdb9e46caf6e613eaddb9e8dca76e6151aedb98b46ab6e63d1acdb98bb1a36e63d8ef5b986e3ad6e62fced5b9840ba56e62e5ee5b98677a96e62ddec5b9865fa16e6177ef9b9843fae6e63ceed9b9844fa66e63fbee9b9a8eeaa6e619bec9b98b9ca26e6f436f1b98f6eac6e70f8230c6e8dcc20052373167170dce9ae54373170160dcc334503730ad17f5cc781d7d7316676f5cc2d9d3d731617775cc7c5d5d7309a7675cf8ea51d7308e77b5cc579d6d73) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2f6a52c58bd294b096f7252c35bd494b175f6252c3615094b1ddd7c52caced714b1f9f6c52f9c95314b09397452c7e95514b15f76452ceedd114ba3257852c5f4d614b0c336852c5e7d214b1f937052c254d414b0ab56052c2255014b17937f92c77cd7e4b17f36f92c27cd3e4b0b8b7792c59555e4b5fd76792c21551e4b52357b92dfbdc3eb9b725868eb5c963e0297258548820d3ce4b1fff5392fa4958e4b15f74392e8c95f64b179f5d92c2ad5b64b361b4d92d4f5dd64b55c15592c3415964b0d4f4592c323de64b08e95992c5ca5a64bf0294992c7c65c64b3d631e9d68c9617aac3259880a0c962d4afd258fffaf4979192dd2584dea74962c66ed258b3eab4965b92cd258fc9a34963f76f525863dad4962fa6d5258be5a54961456e525aae0a949613d6c525868da14961936f925859dae4962dd6d92586a7a6496164ac188f492c5a95524b1fff6492f9095124b179f7892f2325624b09bd6892c58cd224b167d7092cb725424b1f936092c7eed024b0c7b7f12c29ed7c4b17d36f12c5f2d3c4b0a2b7712c58ad5c4b55c16712c5ead1c4b09eb7b12c5bad6c4b1f9b6b12c353d2c4b3d3b7312c2c954c4b08e916c4718963ce286258691be89791b2ba25c7e2b6896161a9a258546ba8962d1aaa258f46b28962ec68a258f63bc8961b8eb2258bf3b4896102e922585ebb88962e5ea2258677b08962dde8225865fbf096157ebc2585dfb70962f7e9c25843fbb0963bbaac25844fb30963fbe8c25c412bd097f04ab4258ffbb5097c84a9425ac0d8337bc84b1e2d5212dd265884b63f94212c34750889f8259e59ae096d3d6d825843da609619bee8258415aa0968902c8258fad9a693104b09397812c7e95604b1ff76812ceedd204b3cb37012da7ad404b0c336012c21ed004b0cdf7fe2c254d7f8b082b6fe2c2ad53f8b089577e2c27cd5f8b1f5b67e2da69410a98fc58f38bdf1791b2b7c5e3e2b5f161a1297c58613b9f16144ea7c58b93aea438f8b16a543e2c24b5f78b0d235de2f2365b78be6c54de2c25b5d78b0d6d55e2c30f5978b0a3d45e2c2d8de78b082759e2c785da78b0d1749e2c5abdc78b1def51e2c22fd878b17ad41e2c31b5fb8b17a35ee2c318dbb8b0aff4ee2f55c5db8b9f0556e2c36159b8b1ddd46e2c7eedeb8b087b5ae2c31edab8b0a7b4ae2c5a7dcb8b0a3f52e2c5f2d8b8b082b42e2c28adf38b162b5ce2c5eadb38b165b4ce2c2b6dd38b0d7b54e2c79ad938b0a5b44e2c7d6de38b1e7b58e2c5bada38b0cfb48e2c7e6dc38b4ddb50e2f1605838b1ecd40e2c34d5fd8b1edf5f62f5b15bd8b09394f62ef025dd8b0a0f5762c7de59d8bb2094762c350ded8b1ec55b62c5c0c1845d6c59b0da5b16ab82bc08f362c79c54d8b16a56362c348d0d8bc8d97d62e7d15758b0b856d62c2915358b09457562c5e1d558b16676562c259d158b1e577962c5f3d658b1fcf6962c7cbd258b1eaf7162c7ebd458b086f6162c2825058b0a6f7e62c30bd798b0d856e62c7775398b595b7662c2cbd598b98c56662c24bd198b3dd37a62ce84d698b15cd7fe075316125a94c59e59b93163f76a4c5843db13162f9684c58415be3161676b8c58bf5b6316a5d61f6ccc62c78b5d18b0ab55462dd265918b361b4462d4f5de18b349f5862d5705a18b0d054862c3475c18b164f5062c2c3d818b84454062c23a5fe8b16f75fa2cf2cdbe8b17291df667d1791b2ef45cba2abd1619a2cf458b03a3d16122ef745854badd163d2ed7458eee92bab2e8b080173a2c59c54e8b1e2d63a2ed5150e8b17017da2c2b45768b16d16da2c7b45368b0aa775a2c2d9d568b161765a2c7c5d168b089779a2f8ea5668b08e769a2c579d268b0ab571a2c2255468b17b161a2c5f4d068b0c337ea2c7e4d7a8b09536ea2c342d3a8b0c8b76a2c27cd5a8b16f566a2d7f5d1a8b16557aa2c2c741b59b5458400b55162ce295458f16b95176f0aa545d722b1516160285458f70be5162bc2b9458683b6516148e99458fe3ba516124ea9458693b25174ee2894584a3bc516198eb145855ab4516112a91459089b851613a6a1458ee9b0516dad281458fc9bf9162ca6be458bf9b79163de69e45841abb9161a3a1654d722f23659c8ba8454722f4915ec8b091f5b22c31bdac8b1fbf4b22c347dcc8b1dff5322c57fd8c8b0cb74322ef5c5f48b1e2d5d22f2365b48b0b9f4d22e0245d48b0ab55522ccc7d948b36af4522c3175e48b63f95922cfe8c3ca9d2458b52a4916125ae2458691a89161b0ac2458eeea09176b0afc45f550af11611fadc45867ea71162f5eec45850fab1161b7ecc4586cfa3116127ef4458611ad11619f6d4458515a511618f6e4458b3ea91161a7ac445ab70a11161002f845bdebae116156ad845a240a6116112ae845a6ab93bdb508b1e2d6422c248d108b0bff7822f2365608b1ead6822c2a8d208b16a37022c28dd408b0bef6022c7dfd008b0b2d7fc2c22b57f0ba1196fc2c5b7d3f0b0a9f77c2c30fd5f0b0ab567c2ccc7d1f0b08957bc2d4c0c2ca9b7858b52b5e16125a9785e46cb9e161272a785f5c2b1e177b0a8785851bbee1617debb858fbfb6e1619fe9b85f1c28303bd70b16a555c2c24b5970bc8d945c2c341de70b0a4759c2c349da70b1f2749c2c321dc70ba11951c2c3615870b1ddd41c2cf2cdfb0b47af20876f61791b2dd85f6c2a76176b0a0cb6f6c2f23655b0bb58566c2c347d1b0b1dff7ac2ffa650121b5858b52b5616125a95858691b96161b0aa5858eeeb161695d68585847ebe61619fab9858f07b6616184699859a158f2cbd30b1fff54c2e3b65930b8a8544c2c58e5e30b0d3958c2c7e95a30b09a748c2c35ddc30b1f7750c2c2ddd830b1e7740c2c369dfd0b08f75f42c21ddbd0b0d974f42c7c1ddd0b17b75742c36dd9d0b08874742c2edded0b09b75b42c2ed5ad0bd8094b42c27d5cd0b0a775342e84658d0b1fb74342faa85f50b0c775d42c3175b50b82814d42c2ad5d50b08955542c30cd950b38e30b2a62a162d4af2858496aca161a46d2858fffa4a172e0a) (ReplayFast.packedGroup 6 0x90958f50b825611d2a0958b84b025710e2809586d8bfc563e9abf158452b7c5610a2e970cf8ac59c5de2b16a5578ac248d9e2b0bff478ac2f8dee2b0ca55b8ac5d35ae2b09a34b8acbb75ce2b0849538ac23258e2b09f1438ac7f45f62b0d8d5d8ac7a25b62b16e34d8ac2045d62b1ffd558aca90d962b1ec50bc762c562d4af3158691acc561676d3158b9da4c563e76e3158be5a8c561056c3158515a0c5619d6fd1586cdaf4561436dd158f2da74562db6ed158435ab4562bd6cd1584fda34569bb6f515a472ad4563ec6d5158652a5456177ae5158ba6a94565b12c515ce84a14562db208b4fc8ac2005722b1e2d6c8ac2ad5322b0895748ac2155522b1655648ad7f5d122b0915788aedc941b59b1158400b44562d4a91158f16b845617fea1158fffb045791b28115f4c2bf8563fd2be15865cb78574eca9e15865abb856176aae1586dab385610be8e15862fbd8562cbeb6158f2fb58561abe961585afb9856168ea6158ba3b185615ce86158b73be85611aeba158517b68562c5e9a1584b7ba8561adeaa158bafb2856163e8a158bcfbc8561b0ab2158eeeb4857082a921584fab88562f9aa2158fcfb0856112a8215e60abf0563f4abc159ddbb70562fa69c158619bb0563f26ac1584a9a0293982b1fff460af9095e82b361b5a0ac57dda82b3bb74a0ad5705c82b0d05520ac353d882bf02906476105797caf815cbf2ae0562d4ad8158691a6056157ae815fbf2aa0563ec6c815b987a20563f76f015863dac05614f6d0158be5a40561456e0158b15a80562f56c015861da005619f6ffe58fcdaff961276dfe5a472a7f963c46efe5b587abf963dc6cfe58452a3f962d9a082cfbf2c5bed6fcb17cb6bf2c7eec10f997e58b52b9f963f06a7e58b11b1f963ef687e5867dbef962f96bbe58515b6f962f569be58bcdbaf9691caabe586529ac3b97cb16a545f2c24b5e7cb0d2359f2e9795a7cb1fbb49f2c31edc7cb0a7b51f2c5f2d87cb0a2b41f2c58adfbcb17ab5ef2c2cedbbcb16fb4ef2c33eddbcb1f9b56f2d23959bcb1f6d46f2c788debcb16235af2c300dabcb1f634af2c244dcbcb482504f269797e5cac5e5fcf2a17975dca087cfcf2c5a9573cb0d236cf2c8d7d33cbfee574f2c788d53cb1f7b64f2c33ed13cb17cb78f2c28ad63cb17ab68f2c5bed23cb179b70f2d239543cb1f6360f2ce97d03cb0a6520b57fb963ffebee58b01b7b96191e9ee58682bbb966c363d9ed772c5a959dcb092d4772c348dedcb1f6d5b72cbecdadcb0b3b4b72c5cedcdcb0a2b5372c5f2d8dcb082b4372c21adf5cb179b5d72c7dedb5cb0b7b4d72d2395d5cb16235572d05ad95cb16134572c2c941a85f2e58496acb963ffed2e5849ca4b96174ae2e58fd2a8b962beec2e5cfb2a0b962f96fce58675af39617d6dce586cda73963ef6ece58f11ab3962dfacce5c872a33963edaf4e58f9dad3961456d4e58435a539613f6e4e5a472a939610fac4e58b52a13961a46f8e58fffae3963d7ad8e58fb1a63962f8ae8e58501aa39613cac8e58647a23967abef0e58518ac3967c36d0e58fe48fea321cb16a57072c22a541cb087d6072c7c6501cb0bd97fb2c7b657ecb1e596fb2c5d9490499f658496bbd961a46af65859db3d962df68f658fb6bdd961152b765843eb5d96b8ee97658f5eb9d96d16e1e22d3b2c79c58ecb1fff43b2f2365f6cbcaa55db2f8d95b6cbf5654db2c2b85d6cb0d0955b2c2c2596cb1e0745b2c5d1de6cb0c2759b2c289da6cb172749b2f7a94114de3658f38a8d963ffec365e46ca0d9619a2fd658f04af5961212dd658b03a75962dceed65848bab5961a2ecd65854ba3597bd4a1e96fab2c7ffd6acbc8d96ab2fa5952acb8e6572b2c291d4acb0b6762b2c7f3d0acb0d6f7cb2c5bbd72cb0bef6cb2c787d32cbdea5068f7a5962d4aa9658496b25961a468965e46cbc59612dab1658636b459618c69165857fb8597aae2a16586c2b05963bba81658fddbf99618f6be658be5b799614569e6586bdbb99619f6ae65de04b39964fda1622c732c79c5eccb16a55b32c348daccbc8d94b32f5a95cccbe3a55332c2e158ccb0a454332c5915f4cb1e455d32c2515b4cb17874d32c599dd4cb1e575532c5f3d94cb1f2f4532c7abde4cb1faf5932c21bda4cb08634932c298dc4cb0a6f5132c361584cb1ddd4132d656df8cb0c2f5e32f3e95b8cb3dd34e32ce84dd8cbbfa55632ca62d98cb0c014632c24b5e8cb1fbb5a32c21eda8cb0c7b4a32c5f2dc8cb082b5232c28ad88cb0bcb4232c306df0cb0adb5c32c2cedb0cb1f5b4c32c5badd0cb0cfb5432c7db590cb1e234432d10c5e0cb0c1d5832c7c65a0cb0a994832c7a85c0cb09415032c5b0580cb1dd54032c2735ff4b09bd1cce6fe96125edfa58506abe933f4b437b77d2c31a43e31afa5edd282cbb9f4b091d47d2ede95ef4b737b04976de96125ad7a5865ea5e962cfae7a596e4a9e9618f6c7a58515a1e9619f6fba58b11aee962f3a3250edd2c78b5374b331f75d2c2ad5574b089565d2dd265174b165579d2c2475674b0d1d69d2f5315274b84450b7b78e962d4aa3a58691b0e9791b283a5c4d2bf69612fabda58f31b76961a4e9da5844bbb6962f5eada5850fb36961b7e8da58fbfbd6963bfeb5a586c2b56963bba95a59a99b96963ef6a5a58be5b16962f5685a5a472be696127eb9a5dac2b66961b3e99a5e404ba6961272a9a58eefb2696141ae424c4d2e4695e34ba1a558d2c2a9da34b17e76b54646961a0ee1a58f63b5aa3434bc8d960d2e7a95034b0bd77f52c28dd7d4b0cb76f52c77749b199ea5e46cbba97ed4aaea58eeeb3a9651028ea5843f974abed4bd6a95b52cb4cd0751d6a58fffa5a9610bee6a5862fa9a962cbec6a586afa1a9616befaa585a3aea9615cedaa5846ba6a96145eeaa58b17aaa9612de3126e552c2005154b16a57952c78b5654b0bff6952c7ffd254bc8d97152c27d5454bc6256152c217d054b0c5f7e52c597d794b1e5f6e52c357d394b0b5f7652c2d1d594b17476652c2b9d194b16e77a52c235d694b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97358ee6b9cd7a1aaa73585deb9b538e6b16a5439ac2ffdf66b0ca55d9ac2ef585a9db358f38a6cd62d4aeb358691aacd7aa6acb358fb1a2cd6194af33585deaccd62e9ad335976ea4cd62be2e3358428a8cd7c9aac3358be5a0cd619d6fd358f4daf4d61b36dd35855da74d613caed358412ab4d62c06cd358554a34d63c3af5358f8cad4d6162a2ffcea9ac79c52a6b16a5729ac5bed4a6b1efb629ac27ed0a6b15fb7c9ac77ed726b17cb6c9ac20ad326b0a2b749ac58ad526b092b649ac33ad126b1e9b789ac366d626b175b689ac28ed226b0abb709ac286d426b1e5b609ac5b6d026b0c2b7f1ac77ad7c6b0a6b6f1ad376d3c6b1e99771ae18d55c6b1ecd671ac7e351c6b17097b1ac22956c6b08516b1ac27952c6b0b35731ac20954c6b1f55631ac580d6ae186358600be8d6125aba35c438b68d669c29a358f8cba8d686f6aa35864cb28d62c3a8a3584a0bc8d61542b235c4a8820e3a46b0c01491ac24b5c46b0d23511ac368d846b178d411af9b55f86b9bd55e1ae40d5b86b1f6d4e1ac300dd86bc9d5561ac7d35986bf835461ac5f2de86b0bcb5a1ac27ada86b0c1b4a1afe755c86b1e99521ac5aa5886b0941421ac33a54b21f8358528ae0d63e56d8358655a60d619d6e8358badaa0d61576c83585fda20d65416f0358f0eac0d63e32d035e2ea82a63206b0c01701ac79c5406b0b3b601ac5ced006b1f3b7feac32ed7fab17cb6feac20ad3fab0a2b77eac24ad5fab166b67eac5d6d1fab0a3b7beac286d6fab086b6beac57ad2fab1e2b73eac30b54fab682963eac7a650fab73fb7deac7d3577ab0ce96deadb7ec2e119bd5f0b8baf56125aabd58601b2f5793aa8bd58fa6bcf563c6ab3d5d6eab4f562c3a93d5856ab8f562eb6a3d58fadb0f5611b683d58be5bf7561056bdd58b15b77562f569dd58b1dbb7563ff6a650d6eac29459babf9d546eac5f2debab1f2b5aeac33adabab175b4aeac7c65cbab0a9952eac2b558bab0ce942eac2c5419c1f9d58f38ae7562d4ad9d58bd5a67561af6e9d58b84aa7563f8a8694e4eac868d13ab0c2d78eac28ed63ab163b68eac78ed23ab17cb70eac20ad43ab0a2b60eac35ed03ab0aab7f6ac7d6d7dab17fb6f6ac33ed3dab2a0b776ac308d5dab72010f8c73b5741aa8ed5cd6abdb56177ab6d5c36ab5b562f1a96d5d46ab9b5691caa6d58ae6b1b56759ab194c36ac24b5f5ab8b155d6ac7db5b5ab08a97a4a66b562d4aead58496aab5617fecad5e86aa2b5751aaf2d5c58aacb563edad2d58476a4b561152e2d5fa4aa8b56194ac2d58ba6a0b565dbafcd58424af35610a2dcd5f26aa73562f96ecd58675ab3563e32ccd58534a335611d2f4d597fead3562d9ed4d586a0a53562c0a3782f26ac36ad49ab096b626ac306d09ab16fb7c6aedfc571ab1f496c6accf2531ab0843746ac33a41b61a8d58b52b23561a4688d586d1bc3562f8ab0d58bc6a3a53a1ab16a5486ac2325c1ab15cd1436683563ce2c0d58b52a0356125aff558691afd56123adf5585d6a7d5615d2ef5586deabd57632acf55f92aa3d5742aaf7558fb1add562f8ad7558bc6a5d578aaae7558be5a9d561796c7558bd5a1d561836fb5584ddaed566792db558b84a6d562e22eb55c5aaaad563e32cb559a2f82d6316ab0c0179aac5a9566ab0bff69aac5ca526ab1f2971aac5e3d46ab094161aac341506ab3e1b7eaac78857aab1f916eaac36553aab17d376aac28e55aab085d66aac7e4d1aab0c257aaac2c956aab1f036aaac2acd2aab0d7372aac5b3d4aab1769365f715562cd6855586cdbe55618b6b9558badb65561476995585fdba5576412a955cbf4b2556185a89558ef1bc5563f56b1558b1ab45563d8691558415b85561b76085cd0aac79c582ab16a540aac5bedfcab1efb5f2ac57edbcab1dfb4f2ac5f2ddcab082b572ac58ad9cab092b472ac7aadecab166b5b2ac33adacab0d9b4b2ac286dccab1deb532ac29ad8cab1f19432ad0dedf4abad095d2accf25b4ab2d894d2ac5ca5d4ab0d31552ac7b3594ab1709452ac29947b21f2558b52ac956194ad2558ba6a49563f06e255d684a89563e26c2558f0da09562c560a06fe2ac5a9578ab1e2d6e2ac348d38ab0bff762ac78e558ab0939662ac219518ab09a57a2ac2e9568ab1fa56a2ac583d28ab3bb7722ac5f4d48ab1fd3622ac30cd08ab1f937c2ac314d70ab09536c2ac5e4d30ab1633742ac2ccd50ab1df3642ac5fcd10ab0c8b782ac212d60ab08cb682ac372d20ab0d33702ac25cd40ab178b602ac272d00ab09f37fcad48d57f2bf9156fcac277d3f2bdd8977caf86555f2b091d67cac2ba51f2b0dbd7bcac36b56f2b1f3d6bcaf2e552f2bbb9573cac7c654f2b0ceb63cac5f2d0f2b16fb7dcacf904bf91bb9585ffb6e563f929b958b94bae562f1eab95840192743972b16a545cac248de72b0bff59cac238da72b17c549cac5e35c72b09a351cae3655872b17cb41cac33adfb2b0bfb5ecac7c65bb2b1de34ecac7f25db2b172956cac5bf59b2b49d10bc7636562ce2f5958f38ad6562f56d595860da56561376e595d684a96566792c5958f26a16562e12f9958509ae6563e12d9958f81a665613e2e995842eaa6561162c9958524a26563e2af19584a897f5b632b16a568cac2325232b15cd7724786562d4aa1958691b0657852a819586d1bfa562f8abe958bc6b7a571d2a9e958464bba5691caae958ae6b3a56759aee48c74ac24b5ed2bea955b4ac5f2dad2b0b3b4b4ac35edcd2b1f6d534ac22a58d2b0c03434ae40a5f52b1de35d4ac350db52b17fb4d4adc3c41845ea958496aaa562cd6ca9586cda2a5618b6f2958badaca5617f6d2958ef1a4a561806e2958fb6a8a56b4aeb208e14ac24b5052b0bff7e4ac7ffd792b8b156e4ac7db5392b08ed764ac22a5592b093d664afd255192b0bbd4f8a7d2561802b4958f38b52562d4a94958691b92563ec6a4958b7db12563df684958efdbe2562f96b8958415b6256125698958675ba25617d6a89585d5b225614d688958f8cbc2561532b095a133b425691ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd0d8496a743617feed0de286ab4362eeecd0d8b6ea34363edaf50dae95ad436196ad50deec4a543613bee50d998fa9436773e163ee286c5a950a1b092d7c86e2035721b1f6d6c86c2475321b0c9d7486c7a75521bf60d6486c2595121b16e57886c2325621b48e56886c7ead221b17057086c20ad421b0bab6086c286d021b0a9b7f06c30057c1b0bff6f06c58fd3c1bb4517706c5b3d5c1b1ff96706c26c51c1b0da1051c7d8362d4ab60d8691b583617fe960dfe06b98361916a60d9b57b18363f26860d84efbe8362fa6ba0deec4b68367f169a0d851dba8362f96aa0d8b7db28362c7e8a0d8afabc836776eb20d8482b4836140a920d8bc7b88362d9ea20d8501b08376fe2820d8f9287d8bf81b1e2d5e06c36b5b81b0bff4e06f67d5d81b09df5606f7625981b3f8b4606c28ede81b17cb5a06c5beda81b163f4a06c57d5c81bb80d5206c36cd881b09534206c30cdf01b17051ddb6e0362d4ad80d8691a603617fee80df006aa0362f1ec80d8501bee53101b0bff7806d74ad601bdd896806c277d201bf9f10b1f78036120a5a1cd006c2ffd801bedf54006f3fd5ffebdd895ffac277dbfebeff54ffac34e5f3e9eff58b52abfd617fe97f4e7fac5a951feb0bff7bfae39d56feb5d2b6bfaf1fd52feb177773fac36154feb0b3957ba71fd62d4a87f585ffbefd61a72bbf5c5fab6fd6100a9bf584c2bafd62d0aabf58bc7b2fd68d6e16cec5fac348de7eb0bff59fac588da7eb163f49fafe7c5c7eb09df51facfe2d87eb0a3b41fac5f2dfbeb16fb5efaf03d5bbeb092d4efac2ffde1e9edf5e6fa85a935beb0bff0f4f737d619ca8df58b72bd7d617feb5f5d7bab57d62eee95f5869cb97d63d3ea5f585ffb17d7b5ea85f5d4fa858fbf3eb36af5cfacbabdb3eb0a0d7b78667d62d66e9f59cd5b97c353eb092d64fac348d13eb0bff78faf5bd563ebc6f568fad239523eb17ab70fac21ad43eb0a6b60fac5c1503ebb4517f7ac5f2d7deb0a2b6f7ac24ad3deb16cf777ac7ded5deb1f3b677ac77ed1deb16237b7ac210d6deb0c43713a75bd617fe96f58f11b9bd71ceaa6f5eec4bebd38deb0bff437aeebd5f5ebf9f104ef6ebd7bb12a4f4ed7ac200535eb0bff757ac27d555eb163f657ac5c1515ebb451797aceedd65eb17d3697ac30cd25eb5ddd717ac7e4d45eb0953617ac5e4d05eb0ab37e7ac322d79eb0db36e7ac27cd39eb2eaf767ad8bed59ebb4f5667ac5a5519eb0b697a7ad3bdc14a9b4f58f16b53d61b5a94f58fb4b93d63c2a2662d27ac24b589eb0bff427ae39d5f1eb3f8b5c7ad74adb1eb16234c7ac28edd1eb163f547ac5f2d91eb16fb447af83d5e1eb1f6d587ac310da1eb16cf487ac281568a1e0f58691a83d617fec0f58b01a03d61806ff758bc7afdd63ec6df758482a7dd61086ef75da2885b3b5eeb092d67bac348d1eeb0bff7bbac7fa56eebcbb56bbac7a7d2eebb27573bad74ad4eeb8e7563bac788d0eeb16237dbaed9d576eb09df6dbaf95d536eb2bf375bacfe2d56eb0a2b65bac58fd16eb0a3b79bac7dad66eb16eb69bac57d526eb17cb71bac5bed46ebdd7561bac23b506eb0c037ebac28757aebc7350fb1775d6125a9d758691bb5d63edaad75848eb35d63f068d758bcebd5d63ec6b5758f8cb55d686f695758471b46d3caeb16a552bac24b58aeb0d2342bac2ffdf2eb08c95cbad2395b2eb17ab4cbac29add2eb17cb54bac24ad92eb0ceb44bac77ede2eb163f58bac7fd5a2ebee7548bac7d8dc2eb08e350bac5e3582eb0c0340bac7db5fceb091d5f3ac5e75bceb1f194f3af86d5c969ee758691ab9d63c26ce758b098a1b31ceb1f7b7b3ad30d419f5b6758496b59d617fe9675c03ab99d691caa6758bd5b19d62f9686758fbdbe9d62c46ba75d83ab69d62c7e9a758fb6ba9d63feaaa758b01b29d62f1e8a758682bc9d7cf6a3bb6d93ac2ffda4ebdd89493ae89d413bde275b45b87db344eb0c01613ac24b504eb0a517e3ae01d578eb48e56e3ac2f3538eb17ab763ac21ad58eb0c6b663ac5f2d18eb0a2b7a3ac58ad68eb1f2b6a3ac33ad28eb175b723ac7ded48eb1f3b623ac2d6d08eb1e237c3ac588d70eb17556c3aec1d530eb1f6d743ac307550eb0a1d643ac7c6510eb0a99783afd4242ba9b07585ffb41d6188690758b67b81d62c7ea075bae0b01d63feae7b4c03ac2ffdff6b163f5fdac7fd5bf6b0bff4fdaf9ed5df6b3bb757dad57059f6b1fa547dac3415ef6b16cf5bdaf9095af6b178f4bdafc0a42c1de7b58be9a9ed61866c7b58fc9a1ed612a6fbb58bc9aeed63be6dbb58bf9a6ed61916ebb584f9aaed6a46af914e5dac2ffd176b09f579dac7a7d676b163f69daff155276b8db571daf7625476b17cd61dac277d076be4257edacd86d7b6b160f6edaceedd3b6b55c176dac34155b6b16cf66dafc0a42f1d8db58b52bd6d617feb5b5f8dab56d7c84a95b59b0db96d62c1ea5b59ddbb16d6ab8285b58682be6d62d9eb9b58474b66d62f1e99b5f814ba6d62e52a9b58464b26d62b9a89b5947187c63e36b0bff58dae6ad413bdd1b5f0daa46d614060c68f0dac78b5436b0bff60dac5ffd036b1fff7f5ac5ca57d6b178f6f5ac34153d6b0a31775aceedd5d6b17d3675ac7f4d1d6b1f937b5ac314d6d6b0c8b6b5ac25cd2d6b090b735ac7c2d4d6b0dad635aeee550d6b1e157d5ac200d756b17456d5ac2e342ee99ab58496baad62eb2aab5e76ab2ad72e6a8ab5ec5abcad62f1ab2b5e91ab4ad6175a92b58574b8ad61b7aa2b58600b0ad7c96a82b58be5bf2d61796bcb584f5b72d618369cb58f4cbb2d75a12acb5841cb32d6126a8cb58fc8bd2d73c42b4b584a0b52d6105694b5857590debc96b16a5525ac2dad896b0ceb425ac2fedf16b9fa55c5ac3714593dd8b58600a62d61a46e8b5fb9aaa2d615d2c8b586dea22d7e4aaf0b58fb1ac2d62df6d0b58f7da42d613f6e0b58afda82d62f96c0b58415a02d61456ff358b15afcd619d6df35850da7cd61856ef358ef5abcd686f6cf358f4ca3cd74b220940fb9ac24b56e6b8b156b9af6cd43ed9) (ReplayFast.packedGroup 6 0x9d34496c2bcde25b0a5376046c4b62fa6d12d8419a44b61866e12d8fc9a84b62ca6c12d84a9a04b62f26fe2d8ee9af8b613e6ec08ef16c5a953c5b092d7716c348d5c5b0bff6716c58e51c5b09397b16c34e56c5b1fa56b16c583d2c5b17777316ceedd4c5b0d856316ebdd50c5be7b57d16c2f0d745b09c36d16c5775345b16dd7516c277d545b1f6d6516c2ced145b173b7916c7ced645b17cb6916c20ad245b0a2b7116c2fed445b0c076116c27ed045bb24d7e16c7d8d785b174d6e16c329469c59c2d8400bb0b62d4aac2d8f16b30b617fe8c2d8fffbd0b791b2b42d8564b50b62d92942d8f64b90b6120ea42d8583b10b6194e842d8b53be0b618aeb82d852bb60b612ae982d8fabba0b613aea82d8aebb20b6186e882d8f1bbc0b63c02b02d845bb40b6176a902dd08cb80b616aea02d866bb00b6156a802de5e6bff37579abfcd84cbb7f361b0a9fcd8eeebbf361972afcd8f3eb3f362d4a8fcd8fddbdf3610f6b7cd8be5b5f36105697cd84adb9f3614b6a7cd8fadb1f362ff687cd8baabef3710b2bbcdab72b6f361a8a9bcd8532baf36ecf27d02d5e6c34e5c799cbcd8b52a2f362dcaf3cd8464acf36d7cad3cd8ae6a4f36629a30c6f1e6c7ffd479b170561e6c2065079b46997ee6c7acd7b9b09b36ee6c36cd3b9b099976e6c314d5b9b165366e6c254d1b9b0cd37ae6c774d6b9b0c336ae6c23452b9b0a7172e6c7f443c21a5cd8b30b1737059a85cdeb66be737159ab9cd84fab67370f5299cdcbd8ba73617fea9cde6c6b2736176a89cdd166bc73791b2b1cddf66b473725e291cd85c2b8736170ea1cd8557b073618de81cdb40abfb363bbac0e8df66c5a95bd9bc8d94f66c311ddd9b17cf5766c57bd9d9b091f4766de165ed9b1ddd5b66c32e5d541d6cd8fffa5b362cbee6cd8573a9b363eaec6cd8517a1b3612dea2f0fd66c2ffd759b08976d66c2cdd359b17af7566c287d559b1eff6566e4bc562298acdf666bcb362cc2b2cdc166b4b37bb1a92cd8bf3b8b362baea2cd8b97b0b3619de92f0c166c5f75f99b1e175e66c30ddb99b16af4e66c77bd45e1eccd85ffab337e99acccd861ba3337622a177efa66c5a95699b0bff6a66f2365299be0cd7266c2b25499b0b076266c5a9d099b0a577c66c255d719b15d76c66c78dd319b08b77466e6a35519b0bb56466d74ad119bd0417866e39d5619b30c76866c788d219b08e50f3e783362d4aa0cd8496b03361a4680cd85ffbfd37622abf4dec46b7d362dfe9f4d8b13bbd363c4eaf4d858bb3d362e2e8f4d849bbdd36135eb74d86d7b5d363fde974d840fb9d362d7ea74d8f5fb1d3616fe874dcd46bed37249abb4d865ab6d37bb129b4d8f4fbad3613beab4dd4a6b2d362c728b4d849cbcd361a72b34d8fd2b4d362c1e934d8bbbb8d361b0aa34dd93ab0d362bba834d8b6ebf5363edabd4d859db75363e769d4d8be5bb5361456ad4d86cdb35363ef68d4d85fdbd53610d6b54d84fdb55361446954dd926b953691caa54d8fb1b15361226854d8b1fbe53613cab94d8afab65363d8a994d8bc7ba537cf6a3e1ad4a6c5a95929b1e2d44a6c2ffde29b331f58a6cdabda29b99f548a6f3935c29b080550a6c3615829b098540a6c5a15fc9b17775f26c5e3dbc9b16cf4f26cbabddc9b62fb5726f80350be1ce4d85ffa39362c7ef64d844aad9370c9ad64d859da59362f96e64d8fbda99363c46c64d8afab1a630c9b092d7d26c2ffd749b15f56d26d4775349b74997526c5ddd549b091d6526c7db5149b16a57926c57754fe9b24d8b52b49362f1ad6c0c926d74adc49b8e755126c5a95849b0bff4126f5135f89b08055e26c3615b89b09854e26c5a15d89b17775626c5e3d989b16cf4626c34e5e89b0bff5a26d1adc3d3dd44d8b52a5136125ae44d8691a913617fec44d8f11a11361446f84d862eae136153ad84d8f4fa61363edae84d8aeeaa1362eeec84d869ca21379f1af04d8bb2ac13691cad04d8bd5a413614d6e04d8b82a81362f96c04d8495a013617f6ff8d8efdafe378be2df8d8fb1a7e361086ef8d8b67abe3768a2163ee7c6c5a951f1b0bff7bc6eae356f1b178d6bc6cd2ed2f1b0dc573c6c5f154f1b178f63c6c583d0f1b09057dc6c20a5771b0a196dc6c36cd371b095375c6c30cc7c35ab8d8691b2e3617fe8b8dfec6bce367f16b38d851db4e362f96938d8b7db8e363ec6a38d8421b0e362d9e838dc87a858fbfb1b0bff5ec6f67d413bddd8d85ffa7637eb1aed8d858bab6363c6ecd8d84d7a36363fde92f0fac6c2ed56b1bb68d6ac6f7a352b1b818d72c6e26354b1bd98d62c6ea6350b1b0b857cc6c599d731b17cf49787663619a2998d8f33ba6362ece92f0d4c6d74ad931bd04168c6626362bcaf18d85b3ac636179e92f0e8c6f2365231b5a3570c6eba35431b169760c6c31bd25e1818d8f03bfa363f0ebe8d8b23a4bc3bd1b0aa74f46c595ddd1b0d5749786ba362d4ace8d9863a3a363cfaf68d865c960536d1bc8d96b46c2b252d1b0b077346c5a9d4d1b0a576346c255d0d1b08b77d46d74ad751b30c76d46e056488699a8d85ffbaa362ffeaa8de46cb2a37f91a8a8d8564bca36160eb28d8b53b4a3614ae928d84abb8a362faea28d8f1bb0a36116e828d85daa6363f91b17ff5e46f6235b91bc48d4e46ec455d91b0c7f5646c79fd991b0bc74646c5f1de91b0c175a46c285da91b1fd74a46c22bdc91b0caf5246c7bbdbe19c48d85ffa12362dfef88d8ff7ae23616fe888cec46c2ffd311b17ff7446f2365511b09ff6446ec4541afd888d85ffbc2362ffeb08df786b42362cfe908d85e3b82362f8ea08d860bb0236142e808d8febbfc36115ebf0d8657b7c3613de9f0d859f9b4bbde1b092d5786c2ffd9e1bb1154786c589dee1b1e275b86c2c5dae1b17174b86c24ddce1b09af5386c36bd8e1b081f4386c5afdf61badf55d86e8035b61b0c5d4d86c5b0dd61b17ed5586c5f0d961bdd0d4586c34e5e61b1fa55986c5ddda61b16dd4986c7db5c61b5d2b5186f7625861b09df4186c2ffdfa1b163f5e86c57d5e4e9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x93748d6c26bdc35b1fef50d6c207d835b16bf40d6c2dfdfd5b177f5f56c257dbd5bb2ad4f56fb335dd5b0cb55756f76259d5b09f54756c7a7ded5b09df5b56c58fdad5be7b54b56ceeddcd5bde2d5356f90958d5b08054356c5c15f55b349f5d56c583db55b17774d56c3175d55b1f397afa6aab63ffecaad8faba2ab7d99af2ad84faa70b3655b16a56956c2ffd255b1fff7156ec455455bd88d6156c5bfd055b09377e56c26bd795b1fef6e56c207d395b16bf7656c2dfd595b095f6656fb335195b09f57a56c7a7d695b163f6a56f78b5295bdaf57256c5ddd495b0d856256e9fd5095b092d7c56c2ffd715b0c5d6c56c270d315b15dd7456c5b75515b1f6d6456c2ced115b173b7856c7ced615b17cb6856c20ad215b0a2b7056c366d415b0a3b6056c301d015b086b7f96c27ed7e5b48e56f96facb53e5b0ab57796c277d5e5b8f2d6796e35c58e598f2deb96bdcb6629ab72d8ba6a0543ae5b16a54b96c348dce5b1f4d5396c2a946545c72d8b52a1cb61a46fb2d84f2aecb6d052db2d8fb1a6cb62e9a34e2f596c5a95565b0bff6596ec4b5165b55c17996ceedd665b16cf6996c3415265b178f7196f64b5465bd52d6196c2bcd065b1ef37e96c7e4d7a5b16536e96c5e4d3a5b1dd37696c23455a5b1f516696ed9251a5b160f7a96c2ce56a5b0b252ec5754b61002952d8f16b94b62caaa52d8f2ab14b62d2a852d8f4abe4b63c2ab92d848a8ba4bb25b16334c96c78cdd25b1f935496c594d925b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa175036c5f5d80db1fd74036c22bdff5b0caf5fd6c7bbdbf5b09ef4fd6c2cfddf5b173f4ad66beb617fecfad8bffa3eb70f5af7adc5d6adeb6170ad7ad8b33a5eb614aee7ad8be7a9eb6195ec7ade566836bb0f5b0bff7dd6c5ffd775b17e76dd6c575d375b172f75d6c33bd575b173f65d6f2b343d7d8bad85ffbceb62ffeb3ad8fffb4eb791b293add2d6b8eb618fea3ad853fb0eb62cfe83ad8f3fbf6b612febdad85e3b76b62f8e9dad860bbb6b6142eadad8bebb36b63fae8dad8457bd6b63ddeb5ad84f7b56b6167e95ad852fb96b6da5e0d7ed2d6c5a958b5b0bff42d6c7ffdf35bfacd5cd6e9735b35baaad4cd6ec455d35bd88d54d6c5bfd935b162744d6c789de35b0b1758d6c5c5da35b) (ReplayFast.packedGroup 1 0x188db0bff4236c5ffdf0db1fff5c36f2365b0dbafad4c36e95c5d0db0c7f5436c29fd90db167f4436c79fde0db097f5836c2f1da0db17c74836c305dc0db)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| pos 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| pos 107 ||| pos 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 152 ||| 2 ^ 175 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 214 ||| 2 ^ 236).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h236 : (2 ^ 236 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h65, h85, h152, h175, h200, h212, h214, h236]
      rfl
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b32 b42 b76 b87 b100 b106 b107 b118
