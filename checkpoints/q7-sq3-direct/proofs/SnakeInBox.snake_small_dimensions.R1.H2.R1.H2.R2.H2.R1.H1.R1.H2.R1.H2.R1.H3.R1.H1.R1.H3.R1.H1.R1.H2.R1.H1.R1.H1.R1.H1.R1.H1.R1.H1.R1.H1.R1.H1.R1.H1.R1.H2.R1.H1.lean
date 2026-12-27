import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863667727)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 120294539230241169366663302)))))) (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751)))) (.fork (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 48930482233365) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 119309428007063)) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (.fork (leaf 6107127827) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633258007) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 105015642841239)))))) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 66524816023607) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217785703672605851654) (leaf 113812943986823))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 99135164195684672269221896) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128107668906181) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 44535523139655)) (.fork (leaf 52232238784587) (.fork (leaf 61028331806795) (leaf 44535523139599))))) (.fork (.fork (.fork (leaf 44535523106831) (leaf 61028331806735)) (.fork (leaf 43435743043599) (.fork (leaf 61028197556239) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (leaf 51132995624981)) (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704738771141) (leaf 121510330671253)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 65426781003799))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (leaf 140202833862863)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025179345) (leaf 141302345441489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 140204310323383)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 70926621122665) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615731) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303419248833)) (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4301323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4366867)) (.fork (leaf 4227333) (leaf 4243717))) (.fork (.fork (leaf 4309253) (leaf 4260111)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 4210975)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4260135)))) (.fork (.fork (leaf 4309287) (leaf 4227369)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (leaf 4325683))) (.fork (.fork (leaf 4358451) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455)))) (.fork (.fork (leaf 4227393) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4260177))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4342099) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (leaf 4325719))) (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4227433) (leaf 4260201)))) (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4211055) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 4424073)) (.fork (leaf 4424077) (leaf 4440461))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4505999) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4555175) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473273))) (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4555199))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4538823)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4407759) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4456921)))) (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4587993) (.fork (leaf 4424157) (leaf 4440541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4538847) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))) (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (leaf 1597459))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (leaf 100067638165556))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 14227767355) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (leaf 876603))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13825171534) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 14227824724) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 131955623329876)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffc82b88a5f0298050b14b68bf4844b70cb1482ce171b0e4107fe20ae2297c0a60142c52da2fd2112dc32c51dfd863183b35043477c0bbe61df81049d09ea052e052f0fd210af8414a1d9f2d370678085880b35a6c6977f704261ffc410b04b701400827a0fef038a81d340ef407c107d383f5c6c781d8e0ffc1bbc209826c6977f607fc038d01d480efa0f8e07d701fe47db21d9a1ffe410b071f01c841c9e0729039901c006c781c820ffc0ffe07ff9042c821e0452071f01c841c9e07290396839790e62873203800fda07f268ace02be059ad78bec10b20878161608243ff879c81d3a1ffc41081ded0ffe1f5e87f883ff3d2583ff03ffc0efcbbfb0e4507fe07ff825b828583be042b08ef9837909bbc059f82cf881ec877e42b4872287ff9010d69920569071f01c841c9e0728039481cb80e640700072b21cb10a7040e542163d8287ff8fd9080e48917205d21a611a7c8699069f81ad41bae12a4025ea12f1094240d144f7027bc1c9c9ba40e4d05a647ff8fd903d388d0f434421a250d14863e063f031fc0c80066503408325c0cc610635fe00393909bc1ba4025a0ff24393410011ffe3f642046017480baa1e9c4687a1a210d12868a431f031f818fe06400337019f41a3c066a03408325c1a4c0663188ca418d4a7c3fc007272137837184095039321824184ea7bf45938209c2b9410057ec8046202891014511ee846c203c212a4208c10051ffe3f6404f7027bc1c9c87264dc6011880a2408f742360104509524078025ea12e9254884f10dcc86e9835b235b91a6c069c036001b29975c3ffc7ec8192c0bec017481ffe3f64048b235792fac0699072721ad4183c1e9c4a168343d0d10868943452efa80c7c0c7e063f819000cfa066a064b8198c20c6981103932137408028fff1fb2012f509789ba40254812b41c9c8411460f012c813ae8a2f0e4b07fe07ff81ff00e34075203be83e381f1e0fae03f881fe40e6287e043f4a10e814fe053808e61000c801605d20f4e2343d0d1086894345218f818fc0c7f0320034780cd40d260331894f832581068030aa1ff87ec806b5025e212b4122c86b0434e0375829d40f6e460f0309d0c120606026e818750a32275e0ffc3f6404f7027bc1edc87ad42e90fc9cdd241ff87ec809171ff9227b813de0f6e43d6affe40ba46e927ec806b546b7a1a640d3c069803561ab8847fa16990ffc3f6402e9017543d388d0f434421a250d14863e063f031fc0c800665033e834780d020c9706930198c090aa53e059b8ff001edc84de1fe221a611a7c8699069f81ad41bae04bd425e26e90094204b403d6a2ddd0c1204e2425401430e03cfd907f7e86aa5a6806ac860f3bea83ff0fea10d320df706ff8fecd119e08f7422c81188449e86090f5b061643ff050f52938060c13dfa3db9189e0c4e428e841d0637c10050ffc3f64035a812f5097884a11f89023dd119e08560a1ea527008228612026f012a4129e07ad4e03a143027141ff81ffe3f641fa4229780a601013431e8ef811bee86fc437ea1ff00e34075203be81df81f1c0fae03f801fe80e628699069b01a7036348565035501ad40d4a0d3706eb0fdb92108047e45d78f41478fc1ff80eccb4dc427d0160c12dcd8f27ec80531052f8fd89df043ff87db01f520ffc0fff1fabafaf4093204980dde038f80e420e4f0394beb187ff03ffc1fde07f8038a81d340ef407c107d383f5c1cbcbb3e5a77a24bc12dcfc2e0ffc0ffe07ff8fc000fea07f607f723fbc0ff00715038b01d340e9c077a077b01f040f840fa703ea03f5c0fd80e5e52da0ecf969debbe044b7015981f8ebf081f85a10e87e4cf3e620d01ad6122e05d207ff0fc410d3206981f8e81ed515fcfc6208029b8c047f211f908c267f211fe8c1e1a69250b40d12bbea2eab04014230945b8355023f908fc846102473ea687ff01d8d09f4efde1ffc04f50280027dc09fc076343daacfa87ab4efe479c83ebd1f6c0fb5109ea052d1df026ef07dcc07fe07ff838f80e420e4f03948397c0e628732038002b381cacbee703902d339a6e411b9f4fc1ff877f61b1a43fe01c680ea4077d07c703eb80ff23ed903b321401e92cd0099ddc1ff81ffe0faf5dfd872a83ff03ffc7d860e3e039081c881c9e0728039481cb40e5c0e5f039801cc50e6407001f463c5f83ff0efec0efc0f8f03fd0fab9f5cc1ff81ffe07fd5dfd8e6683ff03ffc7d4e0e3e03908393c0e52072d0398a1cc80e00f17e0ffc046e1f4faefec0ffa077e07d781845ebcc10050d6a06c8025e214c9085004d235d107fe07ff81c840e440728039481ca80e5c0e5f039801cc50e640e66031e8fa310a5a05001df02cda8de043ffc0c223ce003962f7f8776e942c44db8136409b43e491f2e0f521080285a6430b22a787c048698434d234dd1a7c8699069b01a701a7e06aa036601b480dca06f2190321bc40d6006fd06eb811f55ed4061e17d1020dc2cd6903c05fb22fbd16be0b9e053f05499ecd064b01ffe0baf072b2245908028d5e435821a640d3806aa03690375811fc903c0c2d2153110ae61aa1ffe3e1f5ecd0f4b10d32069806cf01ba42e348401481e0f8e011fc9561423083739569e1046080285a6430b22a781aac8d5743562cdc81a6c069c034f037781b9c0de7036a016910b46985a4840a166010ae0545431a82d7c17bc2fda7c008699034c01ba40b4c8616454f0f80808fc8d5646aba1ab166e40d36034e01a781bbc0dce06f381b500b4885a35dfb259ad0b300635081e015314bde2fda1ffe195e2e3506aa03729c01830b23ffc0ac80ace072b22ebc285807235ece2f7647bcc9beb434c21a690d320d36035501b200dca06e2023ea2478091c146c0b43047e4355235590d589b85034c834d80d3c06e90351835bc25483c44097b04015ecd0f6f47b808699035401b840dd212a41ee5023f90d589b8c034f035bca594123879e08d6e46b7a1a700d3c06ca06e701ab077dc14ca0d5406b51e7888fe82d3218590d30869a469ba34f90d320d36034e034fc0d5406b5036401b940de40d8e037e8375c11fc92a4048f01238097885a14299231b809e20a3e462722598134c0b7742f60bf79ec72f6650858f632122c8d5e435821a640d3806aa035a834dc1bac08fe49523cf09ea4264b0df5c10051ffe08ef04270f5f937908ace072b216040a701e9c4687a18f80cdcc466776e84da0c69a1a610d32f0260ffc3bfb03fe01c680ea4077d07c703eb80fe007f11e7001fa579d6bd2a4a162136079123d66443b18c59ea38f5217ab88698469ba1a640d3806aa037281ac1876c1005122c8d5e46afa1a641a6c06aa036901b940d4a08fe42d1a6655080287fe02048108408a0855e02a518c59e06047e8200a1ff87a588699034c01a907a64047e46ab21ab166e40d36034f01b340da80450421501024318a85a6454f194a8200af4b966e4042808a10401596488fe835501b94ab0c1ff877c085650d8d2f490175e3c7e0802843a1e7caf44d0d308699035501ad40d9008fe423f2123808c20532421406ba109a4f2ee080285a65e7e21aa90d588699034f01a900dd20d6f02e9012f1097a902879ff05d20200a1699097884bd442b0104512ac1b6008a10401447f2cb2423f464b0122c8d5e434c81aa80d6a08fe423f21748080284bc425ea2158084010460ffc076659dda13e80b04096e04db362083ff03ffc1d4cbbfb1c7f07fe1e432efec0ff8071a03a901df41f1c0fae03f80f3340eccb3bb427d025b8136c363c5df02160cd8d4f27d136c043a0f93215947974192c0200af030357e88fe423f2357908c806990208a1ad410ac05d2097905a6430b22cbc08c608fe4355235591aae8699069b01a701b5e06e1036d01bd40d940dce02d0a16790c3c0c6e029922b580a2433ae42bb22e3860bc1ff81e3ebc9643552355d0d32069c06e70f2252f54100579201084047f211f908c866560d308d37434c81a700dca06b01e4422ebcd8d41ff851b663160ffc0fff071f01c841c9e0729039681cc50e6407001e2faf15978d83c0b1ddba1368780c8b2f1e06064b01ffe169a072b265782078b509357f09b709522ef811bac8dd742fc817e80d380d3f0dbd01ac01a7c1beb357f0fff03902d37909f4096e04db8d8f177c085836bdd3c1d44db8ef810ac80ace1e2121aa91aac86ac434c834d80d3c06980351835bc37d604bd4dc281005153cef9e0802bc370df5823f908fc9abf42320357908228699042b29e4834c21a691a6e869d434c834d80d38069e036601b640dca06f2037101ac00db00916430b22cbc08c605a1447f216790c6a0ad605fbac3799d74f02c776e84da1e0322cbc7818192c07ff85a681cac995e047f26afd15ce0d5e42a621a64369441a035543ffc159c59aa0d4406aa19ba08fe82d221b950dcc8dce434c834d80d380d5e03518355c66e86afe09b8056977c125af0ef33be0857fb63c82cf26fe50dc28598034c81b942d243ff83bcc1c5a0c2c88fe448f051ac2d0c29fc166e08d715ef083e089307fe07ff03ffc0ff487f642b4873082d3218590ffc0ffe07ff8eedd16dc0b6f02dc02f180c4a0626071781c641d3e0751077b81f100faa07ee03fd21fd90e60863d024c8424d0de48699034c0eeec1e3cb2c503b2a421033f6858805d78fbf8f930cf700ecab63d1f7f0ffe07ff8ee4d0a6232951dd301fe00e9c0ef603e101f500fd80e5e5d9f2bd753608849630c107fe07ff8126466788e3e03908393c0e52072a039681cc50e640e6603800d37967b80e5642c1813e9a70ce50075f03b3e5d810ec997662063d1dbe0ee1d1dbe0f7719ef8f0e87ff8ee0876fe87451dbc872a87ff839b876f21c8a67be33c6439c3b7983bc83e9867be1e32080285a65da52ed4d0820049e049f024fc0814040c1c400ec110b1008761d982295c09f83b54048b2eb4d1abc8d5f4358a1a641a6c0d3f06bb01b940de406a5035e81bf8132eb1f657b52c80066ea11422638652e080285a65da6a14d814dc38bf0f1138800d2921621d824ecd06780b2c503c40e2007608afb9481e2375d1a7e0d3e0d32bb3d9a6abb0a9d810ec99766233c0431e8cb140f1038801d993b0483b4acb14757cc9f19084eca4200c100508dc3b0a5d810ec990c7a3b2542070207867be383e0ffcec22080285a65d83810050b4cb4585c400ec110b1033b61ba022459093c093e049f8102808180d5e5d69adf290d32337219ba835381aec0d7f1d7f9aba87ff03bd9c6c41df9c65414d814dc33b80f110ee619ef878982d3216e40b74cf82080285a6424f024fc09400ee642c437b28200a16990ffc0ffe07ff825b874d48a66029b029b816ec0e1e038801d0c0e8a077003dd03ddc0fa40fa603ea21f581f5e87d903ed02058081a05b202da81ca90c7a3a6d1d37210e8677207cc42e93ad1854f05f102254e9c90b0a058907cfaeae41e9c89ef1d61817f9754804bd5d62013283ca414312a8c1bc91bcc8de7434c834d80d380d5e06b3035b835e012f6754e3ab3437921a640d50046d282705fe42feaea900978baa9434c81b94305490d55a3c140b86b38269c25b4ea0c0bfcba99435aa1ad91adc8699069b01a701abc06e10351837781b9cd442097884bd44a70b7943056851202310ea200a6486c94365234d80d3806c006ab8139909e023de09e209de047ba139938b2355a153c0de646f3a1bd11a6c069c034f01a8c1adc0d96025e212f5129c044a42890504d09e214ca676c3477048b242182ff4e5043af413d40a00363c0ebd258503ff03ffc72c439735cdf038f81c7e072103910393c0e500729039681cb81cbe07314399039980e0033dc072b2e7087388b9e40df581748080285a65d0c0e8f10de48de7434c81a700d5006e906ab835b816ee94ea025e212f5096a1ae042101ae782ff217f574428699035a81b200dca06ee025e299410dd48dd6469b01a701b1c06b0037e8c7d968d8a5761bdb02fb836900532448b228f909e25bce0dc206e912bc0bba04ca086b6469b0cf6c1bbca6620b4c8b5f1cf4a1a640dd206f006fb8e83c67b6e7fa08028de646f3a34d80d380d4f06ab835b8097884bd44ab012a808228856023f223dd2f3257b20c2c8a9e02ff217f54af031f65328217b035080bef42c281ad91adc8635031b034d80d3805a246df81b28687616660b4c86b50379012f50b8c17fa0b4c8616434c21a691a6e8d3e434c834d80d380d3f036401b940ddc06f2037101bc40dfa0dd70952097985f7605fe42fea6a1053308b5f05f7a18d40c6c05a2429921244be443ffc6c7a1c821ffe04f502800d1f4390416990c2c87fe1cc1a16e817fc0623031201c700ea80756077f81f240fb00fe607fb016c4187c07fd5cc4ae65c0fc4887702f0016200b080ecf47eb213e8733884fe04fb83d7953be1ee268f41e305cc702a780ddc42ee6c7a0ecf4280010e80b0a05d21a3d078c1731886991a133423854f01bb834a860aa71f00ecf5b1e81f8910ee05e067ed345859ee0e2000fb8071103b901ef00e8c07e107cb83a380fba07bd077307c9872823afa1ffc0fff07f781fe00e2a074d03a701de81dec07c103e103e9c1fae07ec072f27c9872821d8e1ffc0fff052f0404d69080df7437ea1a640d3806b5069b8375872a4074e077b0d1fc72f41ff81ffe063d03fe01c680ea40ea603be81df81f1c0f8f07d701fc00fe207314f9301d9909f4d882080287fe07ff815f071b8b8f55c99a10400e0c077e43c081c890c7ae3da0ffc0fff1c9381ff41c6c0ea607c783ebc0fe207314f93016003b3410050b4c8fff031e8e4110a6c0a6e038801d141eee0fa603ed020580e54b9171a8507cc9c8a82bfc3af41400087433b6048b235790d628699069f81b200dca06f20e0ba1bf80b46b7ba02fe22afc962c96141ffe38ff07330cf71837c185971ec8623031201d5871f005801d9f0500021d33149c40388783ff03ff81ffe0fee43fc01c540e2c074d03a701de81dec07c103e103e9c0fa80fd703f6039793e4c07635c6ea404d64de36590fbd0aff69df0ffe1c5e0e35c69aa32e40f1b0fff1c65218f4719c871003a283ddc1f4c38c70e550fff19ef81c8d1c1ee2fa0ffc07fd07d7b3bf8200a1699717c8536053701e21658a075e59dcb3b799ef81e45c45410050b4c87fe07ff03ffc0820049e049f024fc0e0c0e6e076f81de41dec877e43c0810280818072243b4a18f4710032c5077323abd10ec389619db024591abc8699035501b94382e88fe42d1adf290abc63a609f8057d03bb2e22d66e4337518c9224590d320463035413158985132999ef869480b001d6267b834f61a7c83a381dcc1f2602c00ebe847fa18550a8c3864428201418141c074003b683b780f720f7f03e181f2070e033df0f0d1f260f8583add09f4345b1c15a27dc1ebeb1434335231f80d107a72080085a55c08214d00a6a05ae038701d080e88077107bb01f400fa2040605ab0e04512dc1f260f858950909f405831a2d81f35705684fe04fb81e990f62b83542340146009280c1e059b8d3a10d0486834342231fc0c80064103290195019ae31aa04af84ee846b0307815ec86804340a18f818fc0646064b0ad4081fc78984af435360ea60e08c122cb56b459785a2830b2e0682e4c859e4377218d40d3205fd437492a48370a1b890d320d36034d0357c0dd41a600952341499ef8f0f8200223fd0c2cb7d842040229808a80456024201cd41cfe0e96074f03a9c090037d94f9307c2c1cce8583027d0d16c1d1e9ea642b1010b06fba159a12bd0d4d80e728443048b21240123e05a24bf12166818dc3568456b86fe514fe05794627850f50d00a7bf431f017a80a7275b613ee073e453f830792cb4cf7c737c10050b4cb79c424d01278127c0704073703b7c0ef0077903be0102816ccdece0890091646af2357d0d628699069b034fc1aec06e5037901a940d7a06fe18fb2c800228418590bdc0996083b0c4e830b218780bea6ff26f5c4a160a2209974272211959014de750a00043a025d21ad50d6c8d6e434c834d80d380d5e037081a8c1bbc0dce06f381749a884d8f4757c100111feb75e4407021f810fe0441038101c301c4e0e2e071b8dd7d12dc254042c18ddd109fc09f7070b2da0c5dd62eec03892ddf10de8869e06e7829fc29c4859a084785a282ff217f50bd00bdf13772bb29111c044d597525970f13095e80e2485621bb2856682fc205d202ff217f50bd00bdf1a36229fda4746f440bfa8bdf053f87a7120f2157267be383a6e5633df03c701da01e2e078c078701ce06ea4857c0d2902bfd9e04dcb16e9a9bdf4d29223d8d5a4dd2d0ba4bbb26e7e15a61ba0216146e84140b02ff243550d32478e66d2b35266b733b633ab1084434c21a691a6e8699069b01a700d9006e5037701bc80dc406b00858224590c2c972642cf2289c83b4d8f59e0410010b4a896e1b50a24d8126e049c024e81cd80edc0eee077783bf83e4c0eae42c1813e868b60ee742e9016990c2caeeb03b52dbc43c4c257a0f18217f56d8e85e805ef8d95434c08698434d234dd1a7c8699069b01a701a7e06c8037701bc40dfa0dd714cc26a1016be0ed645f7a13580c6c0532450b82258365a130e09fc09f7076ba1db10a1836df4d3021a611a6e8d3e434c81a701a7e06f2037e8375c0bfcb6cf0bfb36c74221822580dca8dcf434c81a780d300d5e037a09ce40bfc85fd476b217a017be9b920bd00bdf0d4203b5909ac0a2f0261a44fc2674110c112c36b1427f027dc1dae876c4286029fc183c08d60276a19a50cd48cd7431f031f80c8223f2433d01a1008bc6b023c4c1e305a3d05f840bfa85e805ef876690cb2863e032e8d1b10d320698139c8903c76b42bf86d34369243a081f00332836590eb9058c03a603f78364ca57a427a8140068f81d8a6d0e8e9703f681fc84a7a84fa1a2d8da205dd6042e3d75346f2549364e0f8587c986d0292a452b6346f97758d97d09ea04fe04fb8d3501d9c076403aca3ad90eb4850c1a2d03afd0c2a8a7f060f050b43d38a5510687a1a250d14863e063f819001a3c0d26067b894f80ad40c2742bc23038e2c478984af425950f182d1e86cb017f609f4d3166ad6b4fe0bf0b5898370a1b890d320d3603640d1b10d346982080288ae045781d406c7a07344280010e8283408f7435521ab10d32069e0374835bc2548a62209f4d1f60b4c87fe07ff03ffc6c5c8b6f038c81fe90fec8730431e815a467b834db1f7f040143ff03ff81ffe25851b102207c0e9c8ea6471fa18f40ad233dc1a720e8e87ff0d87169c807f567bb0ffe07ff8d8301dec07d4072f2d3bd14bc101346fba1bf50d32069c035a834dc1bacd1fe0ffc0fff1afc229782026863d06fba1bf50efc0faf03fc81cc50fc08699034e0d0180d6a0d3706eb0cfaca6141ff81ffe35f407d7b50887ff8d4b069ec34f91af6a6c68159c395a080085a542d3218591ffe33dc077303ef81cacb4f0024c8d16c1f6cb53e12bd078986a6c07955aaf83d3d6ad68ad71ac7a23580f6484451acda10b037a21a6052d4078c10bfab4e6034c21a691a7c85e805ef81a641a6c0d3f035a81b200ddc06e203788375c53309a8405af816f00b8c079e45f7a2d7912ec84d6031b018380a8004ad02992285c112c35a3431f019180cb2098e4417823b94556052109a1064a1aa329f613e301bfe422d03239456abf522fc2159a02e9078c10bfa9ba45a3621ad90d320d360370837798b9cd6142fc2159a02e9078c10bfab46c434c8d098210e168a0b4a842c0de8869814b5021420f1821a610d34856a034c834d80ddc06e214cc216f016bc860e02a002bd90d008681431f031f80c8c0c9637fd35684de88d3f82fec5668209c8b1746db21b750d32069e0374835bca81c13806a8007b242e9078c10bfab4e61aa8269810862069a469f234d81a7e06a5596917e11a36287800d3206a4035f01b040de009be0db231af847fa19280cf206800242a15a9a7442358183cd4d609fc09f707a7a1ec911ac0c1e1a9a81e550ba4bbae6a0a050c02d2a1ff808b82467149828b810c108b52080285a647ff814d814dc0f7707d3020580b64072a43e6215a4093205e0043b82a590da48da646d3a1a641a6c069c06af01b840d460dde06e70379c0bfc85fd454f042e80894b478533105e0644f1abc1bad0731424c86c69a2c411780c12050c15d6a1254458ca49048f51a60421881a691a6eacb91a7d0fff03972d3c43eec1ff81ffe0f8f439421ef53634cf7236347c2e0ffc0ffe07ff83fb91cbc87de42b42ecc859b811a42bcc1bf53a946e820ffc34e103fcb3dd87ff8d3501cbecf761ffe32c50e4732c5378107fe07ff03ffc0ff487f65a6a073087ff3480824c815a5a62c3ff80fea7a720d32069e372b0fff027f027dc0e4cb3ea1c9d0ffe07ff81fd50ad2397e0b4a861543ff03ff81ffe347d45ab82f18178e05e402f281c600ea0077c03e281f581fbc07f947fb01fd51cbe84dc031e8d2150b06345b03f221588693684fe04fb83d5d0f6c88d6060f029fc085c345c50a1014e00ad42fd215ed257a0f13010b814fe05d20f182d1e80bfab4870bf08d1b108860896034c81571684c067542d1218f8164cbf1e34c0afbb3d9f32c50f1d07fe07ff01ff50c7a1fe2658a1e3634c01b04298505831766a174926441ac13a94532209209776153c091646af21a640d4406b5025ea132822541ba50dd4b17b1bad05a6430b21ad40ddc04bd5328217180dd48dd6469b01a700dc406fd14cc217b8099249ce5f8cc4664ad825e60dafa5e883ff03ffc0ff8071a071b01d481d4c077d03bf03e381f1e0fae03f801fc40ff2073159dfa25b83e4c07665a02a15f0687484f5176681ff80fc0858419f887e982488532827d0d0185d9a05a643ff02a780fc0858402e9053206846891644470d0990d3206b5036601b486828b409097b06980370840e5a0e4d0790d30869903728d01c2d14cff4209a168a0c2ca739048b21679362e091f063706e4c25e410050d6a06c8025ea12f10852083e048b26ba1123e04d20a65055e16fa8a968823108e83ff33c383ff0cfe867c21f820ffc04fe04fb81eb567d43dba1b9c869c06b714c282a3021dc366833eb0c5f8c6490d32069819f6104e83ff013f813ee07ad54ef8f6e98cc840185df1b2b82c187a711a1e8689431f031fc0c8c0c9702171f1e82c1b3dd83c8acb14675acd1a09f4bb360a8cb0fe1ffe06e546e72373d0d32069c034f01a600dd20d6e037a04a900bfca650421606fac4bdc0720472b213e80b06968a1ffe07235962b3bc8216021dc4b201f82668c1d620ffc0f1f59dd8ce9d9a341ff8658a3c7e10ec4b36259a0baf0f9912a948782355d66e4069c036503738611c169208c615d60c2cb3a74311818900e3c075666d5258503ff03ffc67288a5e0809a18f41bee86fe475303e3c0fe20731434c834fc37d415b403588551c48b41ff81ffe337c19bca1d040edc0f8f448701ca134a4840142be016200b0a07bd4def81048336286c8434c81a60210804114214180f8e0f21620175e1f761ffe336b071f85a6999ccc4e830b42a7834cc11260d548d57434c81a701abc0df706e72fa299a402ebd99cccd9023ee891646af2cd7c6afc569865d291f7434c21a690d320d36037701b88b934112037be0401448b21ac10d380d370d54210a0be1c100533ee85850224024590d60869c069b86aa108505f060ffc2fd01d4d07fe07ff81d990ec4075c03af03b3c0e40863d02b4b15687ff8126009321c820ffc0fff199801d991d9e0ebe4390218f4159cc6020ffc0fff199401cc51ccc0e56431e82b398ab41ff8363432fd03fe01ff40efa0f8e07d701fc00ff207e0443b01620662a8a5e0809a6acd1bee95b42c8133120cf00584482741ff809ea04fc04ff06f7d1edc87ad4ca3816914baa8b2f0687a1a253844863e063f818241a3c0d26060f015f548e418f4636a32f2197c26530defc67800b48b2f40b08904d843b01f88d29416200e2207e107cb81f8809f205d25f89053244ef84e4996521a641abc1c240aaf969583ff03ff81ffe0fee43fc01c580e9c07c203ea01fb01cbc876344978cb2114bc101346fba1bf50dfc8699034e034fc1a6e06b10842024592abe551e08c266561ffc32ad42b4161683ff03ff81ffe04f81948a14c414be32ab03fa83fb91fde07f8038a81d340ef40ef603e081f081f4e07d407eb81fb01cbcb2ac02e92f5d87ff327283ff03ffc09320e3e039081c881c9e0728039481ca80e5a072e072f81cc00e628732073301c0062ac8ace072b2217d8f1c3ff81ffe0701424c871692c2810010ffc0ffe07ff8c9ed101c080f038021c100e180e1e071381c551c5e071a438e013700c7a056902e9312198bf903c87ff0c98c0fea0fef03a681de80f820fa707ebaf6382b401f7910bec4ca08028df7437ea1a640d3806d2069b8375834ca103c0c2d266882a6410050ffc0fff1918216301d2c074c077781de41efe07d107d303f781fbe07f147f381fd00e5c863d02b481370364c86e54373237391b9e8699069b01a700d3c0698037481b341b4e06f4191aa10b010be07dd4e262223c207832324208a1610089c8afe64503232177507dd8d32840f17f7cc86114cc074303b801ee80fa407d603ecaf6382be2f61830b215250da48da7434c81a701abc0df706e70379c0b4885a357d1017f55ed817fa641c8504073f81db81eec07c003e281f297b1c10055ebcb93e63e8849a039a83b780ee2077803be01e017b1c2a781b7c06e502cc85a48372811217b54185963f485f802fb0265d0a28313a0c2c85fc426aa17b8d5cc17f95f9a17f663d888a6039b01d000e880e9703a801d557b1c3ffc63c00e3e03908393c0e52072d072f81cc97b1c3ffc159c31321cad07fe18eaa6c6937780569042f81ff00ea4077d07c703eb989dc1ff863709013431e831d81bee86fd437f21ff00ea4077d07c703eb80fe007f9034c81a701a7e06e5069b81ac45f5a103918dda41bc210e16820ffc07e942c12fac98b40c6d40b00c6c20ffc0ef703bea3bfc63561dca085ac69e08029b450228210a04f3413718c04146808d20897124d07fe02e90c68509b807fc03a9319d83ff0c6104990318d07c703eb80fe007f95ec331910208a10051b9c869c06d3820fc2a641b94827410051b9c869c06d3912898c421f240fb00fe607fb2f619898a3efd58c8b17034cb07fe074f81d490ea8c4c662d286e94375237592a120699069b01a700dca06ee037901b880d600916422401240f6841a611a7c8699069f81bc81bae1093081e313183ff0151810be3160426e01ff00ea4077d627d25e702002c505080a315945ff03fdd8ab4c555178c0ff602e9313182002100c0ba425844687a1a250c7c0c7f03230325c15fe08ff4d538c5150902048237fd10960822afdd846b0307827641ff80ff8075207c703eb80fe007f962650d5e4358a1a641a7e06e5037f016914ba4168e15febba61ffe31281890a1c140e6c0721424c8bee4175e1dca1ffe0e1f03a201ca509322fb905d78f9787ff8c461087c07004381012645f720baf0e2305623a430fff188521c741d4e07550399212645f7207e15886a15f12644c42d15fe932234a43b3a1ffe2fdd071f038fc1c9e072d072f81c0409f20fff187501c915d8e2fc0187d224b848b43ffc61ee857c617f0fff02d22c3cc5ec61c8208dc30eb084383ffc0e58b0ec2cd51561122d300a61150fff61c30fff0260826bc618a89271869a15f061b00720586a23ffc61b2c1be080285a6454f01714083a14fa6014bfc211cc047102390bdcd2eac15f43964c3001ffe166b586501cb1618c072058050bfbd84543ffc5fe0b00a03902b40cf8c43ffc60ee072c585e215f01ffe166b42c40beb039043ffc6150849804970c1880e40891646af21ac10d32069c036901bc81bac05fe42fea2ebc1cac9a81421625d69849815f41ffe2f6103902c254613e309757f7966a87ff813f013fc0e4e4393212880a18306c4bab0fff131b166a87ff8c028b35410b00afa307957f7810b5845418590b300491083b1bf987ff81c811ffe2636427e027f81c9c8726460f018244baa8d0f4344a18f818fe0d1e0693291c87ff8217872b4c0810af8306207ff8c1c45fe0c1be1ffe306e057f0e5687ff81601805c343d0d12863e063f819540cb20caf025ca12b812fc898208028fff052b014b00a5c0498049701c81122c8d5e46afa1ac10d628699069b01a701a7e06b206bf81b480ddc06f2036101bc41a6e0d7e06eb01bf80b0605fe42fea5c3435080e5642f406fb8350287254db2010b06042303003932bad909ca883704dfa1045109c084f5d4d04a20286097551a1e8689431f031fc0caa0659033603498097284c3529f013302944bfc4200c3ffc2d3425d5472b2343d0b08063e03230c05508582fe65fe10fff1807214b809303009039026a7439343ffc5fe0a5a803902656ccaf410051ffe052c024c024b80e4089164477235790d608459034c81a700d640d7f036901bb80de40dd602ff217f537dc1a814274210712dc4984d0dca8dce46e7a1a640d38069e03748369c0de89e4e1ffe0498049701c81122c885f06af21ac14f30395a0932258517e5222980e800e9703a80bf4109f0bd8e088c05950919068053060681839a269490b1067fa0c2c85a4483d85a397dc813e4175ebf120ce42a9a0cdca59419bd07bc03a301f701f7cbee20dca8dcf434c81a780de8bba20d30a5b55f072ee25ec12f9e437921bd10d32069e034c035781b9e2fab57d68423c2d2415f0085abd865f482f600827215f05ef295a64d5a09168842069957bcc18590b4885a342ce904782feabe1134a4858817c7242110d30869a52f30be0c0d320d36037281bb80dc41726216108ff575a0bb29122e0baf07db2b411166e12b049f1940b97b1af7d869ba34f90d380d3f037e8375d75f4bad05ef42f605ef32f7805d78ebe8d32a21b808640d3755c00d3e8687a1a250c7c0c7f03230325c3e30239e0c5c063537f30616454f016910c5c05994833a1a646df410b40b0025a84bab0401565921025752c1ff81ffc0fff03fa81fd81fdc8fef038a81c580e9a074e03bd01f041f4e0fd7072f2bc31124e0a560296014b8125e049603b1a24591abc8d5f435821ac55d8e0699069b01a701a7e0798435a835fc0da406ee037901b080de20d3706bf037580dfc04fa02ff217f52e1a1a840df701e8136c804d6178681e35175e07de4d3286a050af825d54687a18f80c8c06550216811d911dc9ac30467811641eac84e8427321284137e84b9425689e78d30265087ff0bb295e08af07027d076387ff07c9809f21e361ffc2eee03b1a7c980f1aaefc05d78bb383ef410c021089aad034c21a691a6ea5e6034c834d80d3806f2035281bf4596617f65da62eea5dcd1b5f5d69088f5baf0aff4b2125a84b0906e906fbaebe87ff01f795d982ece4437010c834ca8698469ba34f94bcc0699034e034fc0de406fd06eb817f535086ba21ffc042c021701f795d98088e5be9042e4b210ffe161f87de8200abaf10812ad8a1abc86b04358a1a640d380d3f0379037580dfc05fe533305fd95df224591abc869903790bad17584273d5cea13a24bcc1509081ca6ac4b86c24591abe86b04358a34d80d380d3f0352837580dfcb2ce13ec279e0b4cae765747817f5173c2bb944870ba610b08053d02a621b49157caede157c054546cf21b410d32069c06df01b941b8cb9f6080286f246f32379d0de88699069b01a700d3c06e106df8369c1b9e088e041f815310b081069430b22a780c40062202cc816890abc167a5cb6b9d213ec26fe0802888e041f8223c152c86d246d32369d0d320d36034e035780dc20dbf06ef037381bce05fd448b21859153c062002cc81689157e5c9a0c2c8584054ba1b491b4e8699034e01b841b9c0de702d1a409c2fec10050c2c8ffe16fa214200a12050a050b01db81eec07c243e281f28121c0f0e5705ab8c90b082b460208ab8cc152e8da7434e0379c0bfa889605efae25821504019708017f517be0401444b0b89408228698434c81b48227c2604455f119a8200a10a8089c044d0214010a44c08879d434c826b80d8206f00db2013d00f6084ae0517813410cbc8c7e034425d58200a1bc95bd28699034c187d8200a1699153c05fe4379237991bce8699069b01a700d3006a306bb81b341b4e0411421501129152e8a9644cba1610171e29fa1ffc2cb203fa83fbc0e2a074d03bd01f041f4e0fd716eb078d82d322a781bccaddd1bcf05a6430b26fb90c5805c406efa30590d381bda1a6c069c03668369c152c85c514fd044856c5040142d3218591ffc0a9e16b2a1bc91bcc8de7437a26d7c0d320d36034e01a781f8e869806af01af80d8206e90376037dc0d460d66036001b341bfc06c306d381b700df20d960208a110c2174042a0226810a008520798422522a5d152c87a04847826bc123e048d02be0b61508dc04f816c5014c95b288ae6029e02ddd12ae04e807ab2b5bd0c2c8636031a05d182d321859153c0b16453f21714171c0630030a218d062743ff80a542d6b07ab214316c1c3ff82f321d8e1ffc046e16bc03f3d162c845e027e81ed5145e08d60216a70482d32185915cc0586029e0b3090a068b77460f831390c60ad0002f41a9c84ff827f8162c8ae6029e0255d660417f90bfa85e805ef8b2e956c489170227010051ffc0fc7569fa1a641afe06d20377040d023348443048f8123408900896021501134227c87984df702a5d0f4089af058701d8d09f42d000d4e03d5959ec13a21ffc0698035f01b040dd206f006fb89998350807984db201e81135e155f0d8b8110c123e048d044b0b3f45998acf042700b4940ec6973b2c35061647ff013e059ae07b544f3a28b80c6c0bef4627217200c582cda469b036983502857c16800128c131c852416830b4210c7c064a032889c39202e8b36124d064602168476847fa11a4090a8c97463f81a252eac19650c7c0d0f4bab0ffe027a814a859ec09be07ab213d166443ff809c009f604ff01ed559ae1d8e599884e01675a58690af85e660c2c8ffe03b1a13e059ae07b544f3a18d8189c862c166d234d81b4c0db7037c06a0525402c5a1acc06c012dc04e88257028bc11ac04d052af832fd202e9f18032002cdc194c249a1ffc09be07ab227980944050c03daa2639095c0a2f22810b0e02c32c6684fb027fc13fc09bf058b211984e7cae10200c34d80d380d3f035281bf41bae1a8408a1040142d328648594a0411434c21a694bcc0699069b01bc84c088d9f302704014227010a80850042915b129811123e04480246812400d3220b7435f01b040dc206e902c402c3c59120a9646d32369d1a6c069c06ef037381bce7b420b4cac7e02ff217f5223885c50366a2ddd1a6c0be603731b0082d321859153c0de646f3a1bd11a6c069c034f01b000d9a06c306e7829f90b448b8e05c78167937ea8c6706370b19913ec09bf139f050344df04f48200a16990c2c8ffe054f018940c4c075102d802d9c0fec9093424c81bc91bcc8de7437a26d7c0d320d36034e01a780d300d5e06cf01b341b4e0dcf08272161058840411453f010a854b410050812083f55d7040142d3218591ffc0fff04b701780584285b805e702f3c0c4a062603a8816c00fec87304849a21dc0de48de752ac21a640d3804e006af035b835fc09774214abbe830b23ff81ffe2bf015f021d041dbe07c24487018800c440728424c821dc08240401560321a640da406f21302217f5157c042a08cd21045151ead1a0802869803708104508028a9e0227010a84cc8059e02d1a16890b08059946dfa1b811a6c069c06d3037980d9c111c152d040147ff03ffc0e98077903f621cb9093208770d93271310dca8699034c09991089c40621ffc0fff157501fd41fde071503a681d380ef40ef603e083e9c1fae0e5e443b8af2d0a5c0496048b2357955181ac21ffc1f260f8581d8d09f42b3f44fb813f80f6a8f5642c00ad4d0824aec20bfa86f2434c83578355e245a0b4c8b9e576b069906cf0545844702af8122c854548640d5f95b12245c5716ae960a18247a423409e85524a863e0275019951edc3ff811ac2b9e022401e610a180443571304014379237991bce8699069b01a700d300d6606b701b7008228b164215010a408900a9644bba14f025641b493576ad2e080285fe42fea17a056f60411469ba34f94bcc069c069f86ba10dfa0dd73509040142d323ff808540429022682a590f40a73b02e28135856c88699037482ddd0b902b68424a011711704405d08b8064a431f2738835901ad4d4d42a78122c8d5e435821ac50d32069c069f81a880de40dd6037f017f90bfaa666089518bf15a30ad3848b47c60ddc4215cc3e4100535001a7946d3a1a701bce05fe4d4c05fd834c234f90d320d3f036901bc81bae9e4e1ffc1e305156095483c4c17e10acd017a00f308fc742fea110c112c0bdf1594a15f0565a9a80122d26504d40a1ae11a7e1b56080285a6430aa18591ffc0916448b8247c111c05324517018d809a807a04d8b86ba109ac04bc4211010a80d6a86b6435c297e90d320d36069f8313c0bd806c6037481b340daa0b77451f22a590b9004e905378447136288ad7063f0325819cc067a034301a48202e9f1802b5016580c3a846902ce02a9d0aa8860d0493215540af090b10ca50545152d040142d323ffc5598849e049f039b8081805b603912126410ee0977435aa1ad91adc86b8434c834d80d380d3f06af036780d9a0dce06f381b5451b605fd488e1c288200a3ffc53b888a60457022bc08b00702039b01d000e880e9703a801d54090c0e3f424c821dc556a84fa04f781cd10b10675254dc2ab142c00aabd543c1cd10b10694a0c2a850004fb813f80e688e7e439eaa78c11ac0c1e03a5216100b4885a345970166855262a99431881875181c045c526106164dfca31394bbe8df752daa57683492349918fc0c7f0340833d80ad415ea0d32069c035a81bc81baca6220c2caa6f03a5216100b4885a345970a9d10b3a063502fea37991bce9bf5469b01a700d460d6e0d7784bd830b26fe537508c4e485906f2856baa6d8dd7a6649500a1814181e0606030489efc0e7aaa25431f019180c9c0d1615260a97808ba11d20b4a861543ff0293c3e308c964326a1761172c0c7e032081a041a5e0d27057ba1875166c2a0c0e9105a5430aa1ff808d208d6146f039f954661066464b2193518fc06410613017610b920d2f06938187554180748459b018c9145c0a3654230400424a8165011dc882602462285c143c04e6439d21b01129c0d36035b04bd82d2a18550d000d0f0348834b816bca53e030eaa8300e908b3602a0017c015ee8632446b028b8146c0e7e473ba12c4097884f24e0006b5844f039dd146c05f10319216680b44a5cb52e10379938b2139a11fe861554f2a11a451bc29ed0242a165053dc863e03488a3d54a7c067e5477a31f80a200d1f1009061d833ea0148325219350c7c0641033e834781a4e28f05239045d529f06b5097909f7027f039f90e7a88d60304811794a7ca739125c052e048b235790d608699034e01ad40de40d3706eb017f94bdc99421ffe263414ca210b0087825ee443b81a610d348d37469f238f80e420e4f039481cb41cbe0732038001c810d320d36034e034fc0d9006e5037701bc80dc406f1035801bf41bae05fe42fea6a1051b62666039621c9109f4058212e2016990c2ca60814cc22d7c17de8635031b016890a64849137b30616454f02f790c5c7b421ffe264b1332098c04c262957072781cb40e6407204396215f94c3c99402ff418550ffc0fff14aaaa55c1c7c072103948397c0e000e5743962a46c52c08c0f030309efc08ba246714b5011d13e308c964326a31f80c8205d843408349d4b1c18550ffc0646431f017610d00069102a001875166c2bde08ba0fff14a78a4c10e588c1e0727227dc2faca36e4c8289f752a10fff039029f9d4c8284e9027f279182d2a185548ce2930430701834527a863e03250343c0d221f1805af2187508e88a76059386e38647416950c2a87fe0323019f408e89f184326a17610c820b7e069384f0c2b94a4ac08e88a4f0f8c26edc613c19190c92863e032081a440d20a47211fea8ef0242aa3d50c9a863e0320834781a4e253e184f0fff04678a1b05228a79e427f099053cdc100111fe8fff12d589e954fcea641072725f5808d228db03962a378514c28e114778a3c051ea863e0323019381a3c0c274527894f911dc8d274413019044788064d090b08ff43250121514ee05940ae50aef51cb08ff433ea33f90c7c0c7f03250327c090a9f18022223c482b8a15c114ec0b274f7f0c0f030309efd46d4237811be08b73f1d0584382508ff54458100111fe8fff0323019381a2c28c80242a7c6011dc882611e2012310e588b2602c205a482d2a18550ffc0fff064b2325d0c9a8c7e063f819040d020d2f067b0349c4a7c05be02ec215000b9228ad030ea18180ad4072c42bc216100b34168e1ffe0631059b018c9145c0a360db98725847fa16950c2a87fe029201494147e288f43150a220090a864a464b219350c7c0c7e0320834581a5e0d27030ea18480b7ca07611fea8870613a34790c7c064a0242a245c48b423fd0c2a860e03068a1f50c7c064a0348812150a201876080087fe07ff819180cfa0d16068f023b9082a05d842090893c0b7810250396212f12d3697ae09c0279e13d2a9f9d11fe8615423481170507c860e03068a16450ae850d0287012150c3a864d43208d278304030393dfc23fd0b4a86155422218f80c940660068781a44090a84de05af294f80c3a89c642f481654199c9a5318af0400433282719138e84de420a22b494190a0cd0c12281a033283478138c8c27426f294f935fe198a4fd0a07211fe861543ff01494147e050d0287012150c948c964326a18f818fc0641068b034781a5e0d270613a18750c101b970bb1280a1409a18f80cc00691026f094f8138c9699184f05a5433283478138e89c64613a2dfc09bc86394fa5040043ff03ff80c100c0e13e909f6109bc063e0323019940ce40685068b01a3409c28bd704170106408281bfe4d62075b5192c8c9742cb0176118fc0c7f0553a15000d020cf602ab10cc828627e487ff81c814f443ada088a27a813dea1820181c27bf13e9013784fb0863e033281290270c16950c2a867903400343c0d229f120b4a86154330a19890cc68664463f031fc0c8006410340834980d14067c030ea2d790ad40b3602a0057882d2a52e830ac1ff84ee4863e032b019800d2204de129f01290138c86664667231f818fe0d17068f832d8184e9ac84307017a82ec418244f42863e4ee50fff072ba3d9913ee99060c941f180252248d87ff813a44f3408d60e411f2613c8a641834c81a700da406f206eb017f9350217f611fea19213a28399c0ec8070303b083b381d6e075a43b023ad90c12057d060f09d300eb2850c13b8a235c08c02772431f019280d220485529f029dc184e98114fb68d1f8332a7598221823fd4ec48521029101460184e8d1e468fa18f818fc064a064f01215117e8f1208c02758431f01a444a7c0c27468fa31f80ccc04a4138f05a543ff019941a2c0d1e04e3a309d094a253e42ec21a49172e8b3e45ac05fe42fea9c8d0d3206e906fba6669397a1bc90d32069806af0413945ac057c139c890fd37dc11784ce69a82368810060b4a8646032c811d1131c9f1842528325d296a2d7a0c2c85fe42fea17a017be2723434c89c4d0af805a442d1a18b90e9c10050b4c86b50369044f8152c919a441f010a8173c097742a2a269c096c86d1469f86b48374837dc35082666137726fb82d2a16990c2a8616468781a4416bc861d42de0313cc25c23fd458c047552e1812150c8c9f18059b8225ce33c9aec4dee26f653718749936b0fce937903df80fd407e84d5926c843dc81f0c0f908a92080088ff443f021fc088007084385238590e12850c0517a27f8200223fd114e0454022a81ce51cec873c439f228bc183c050c0304a203847fa18550b1a058e058f0941d4590845e030482358183c057042bd247e033ec16950ffc26bd446b093204d588b4f02d483d5d0bb0845e48cf07b607b7a6ac820021695126e049d03baa3b590ed48ed743b62235808bc050c05178275944028f6e4d0c26a007cf03cb90f528f6752d40143011ac213d424a822d917049a5c0f468792422f018240a1822b412ee013784e342358183c23c3023b219190c92863e0320819800cd206910348094f8184ea3b74304828bc79bc924c080088270413010504cee0f2e43d4a3d9d1e7c84d602860945811ac1f1845c1267303d1a1e490a1894ee11ac23c311ed211d10a4a0a3f0323219250c7c06410330019a40d208ede0b4c984d0c2d040142d321b950dcc8dce46e7a1a641a6c069c034f036780dd206cd06d381bd00bfc85fd4d40a16102238467e0b4c84bc425ea71700b8c2dde1ffe04f51322a6e484af409ee1c9d0fff131b0990409f41c820c2c9e260acd017f5122ca2be431b0135009201b17119205a282c4067f531246ebc4bcc25ee1309a62e82c4067f5313498651bcc8de7469b01a700d9a0d6e06d3a6238280016202ac261fa080285a6454f0104808228543054b229f9171e042912ef2578434c810480802841142a1a60482c2097ad0b4885a3434c82cbc0de461e20c7c0c7e032303258f8f43ffc13ee20a0446b0e4e82d322a780d9806d2037902a59152e85fe42e28161053f416990c2c8a9e0627237dd0d3206d2037701bc8152c85fe42e28bde8200a10e4086810460b0805a4459790678bef90398c080772834c234dd1a7c8699034e034fc0de47c7e0c2c859d4ba30abf0b4506654333218f818fc064a064722a592c081695174e05d616bd0b2e4b6d0c4e46fba1a640ddc06f2055f9bfc830b22a784af085fe434c818b81b7c1666143c8b1a42e4192a0c2c8a9e02948317c37b28599434c836fd4af08d361bcd05a642e3095782ce8c4e834c86f283ff03ff81ffe0fee426e0e5e83ff03ffc0e0284dc1c6d1bca03c2a27d83c24343d0d12863e063f81918192e6ffa11fe861547ff896144b20858d058f81cb54ad68baf078ba78992cac50b457b495b12c3418f80c80064a03241bfe847fa7a711a1e86895053a18f818fe046903230325cdc847c912a941108200c16950ba80bae16bd0d0f4344a18f818fe0646064b87c60e2ec1b953c48373a0dd20df72e1b05a6430b217f90bfa85ee02f6817d417ce0c4e4dd28b778a8492a487e3215880a7405d205d787a711e2e8d0f4f18218f80bd006720aa10c96464ba31f818fe066a0331013744eb416990c2c8bce078f21eb109fc78c22a127b920c2a9e9c43048343d0d12863e063f834780d280d26129f0309d0c1a061d4593a02a8787a7c983aec38393e4c1c0e2fe218561e2e9f260ec30400447fa16950c2aa4c442200179849c42509446f81048104c04141293025f90cac8658431f019000c9c064c490504d6128b094740bfc85e804c7232dd0c800650490508ff454f037991a6c06a302252245ce1341929192c8c974326a18f818fc0c7f0320819640cbc06890693893944c741001104e93d60c2c8f1743ee21ea909fc23ee4acd078c13c4c22be4dd006e480bfa851d048b231390920088e465104005271011d10c8c8c8e431f031f80cac065d068781a440cb4097e426b09394104c933e0c2a8bd60d54a4ce8290814983e30864a464b2325d0c98863e063f031fc0c800659032f01a240cb0097e526701001088a0414131d05a542de82d790b920b97044b04d082d2a18550b58061a3f990400447fa18554936858d058f01f400fda0f17421701f71476624a903d5213f847dc9e304f1308af9104c05e802fea28b80a38089605ef889fc79fc169508bc06091230215c10c7c0cff43400343c0c8220ef033402d7916fe271e48fc8470046f89248492a842e490d042e11c8a43c820284008217092180800841403048271d0cca8cce431f031fc0c940c9f490504004407838b847661c4608d208ff4242a11151e2490f908bc042e121f816950ffc24670304891810c7c064a033007c6008e88c8e463f0199847b689c7426f22dfc48a88b970bb10d164346218f80c80064a032407c6023a416950ffc06460332834581a3c047444e3a293c16fe0c2742e505d882d2a1ff80c8c8c8e4324219250c7c0c7e0320019040cd20666034601a400c1209c745bf817610b9404ee42910c27820104009215010b81e9e8789427f056682fc21e304f13017a00bfa8443044b0245917be05120299228b809a8227f0f3d040042a3010144820242203c70383847b4903a0800a414115f28fb53c608a2e028e013a40bd00402041301050112c1b11481d04fe0de523d5c0e148f6a104e100209ac267a080085a5430aa2098082823f2431f019281a1e0691069707c6008e8a37f4647231f80cb421df4261216f417ac0a4e029002d790c3a85ca02e481670319419180cb20474429304c2827f01859457c959a0f13017f5122c84d4031b02238147c86c646c721a641a6c06d2089f01a682072466a0c12271a080088ff430aa8f0c08e886464647219250c7c0c7e0320819280cc006690348832780d20082611e2012150a3017f1476f059409190a4f029087c610c948c96464ba18f818fc0c7f068f019a80cc40c1e0613a13b10c12137608e008df100988e98475823a8446b2390878ba3cbd455888d6459108d60234a37f91d183c5c1c1c8e46473c8469046b08b2047208dfe3c60a2be4f13017a0145c05fd42218225817be04d4113f83cfc0e12046946390400447fa21f810fe0e0e470b227dc457c9e261157278c1145c051c02fea17a00e128bdf44ff0400447fa16950c2a87fe118e08c850bd02348431f019280cba0660066f81a44090a84de0209010540888041402ca01231193c8c9f4328231f818fe064006778345c199c0cfe067381384467005724553a81d90aa8878443c121e150b7c0aae0557827d80a2205d850b782e5c0c0c0783430ea28d8268c10010c2c86650209010504670078243c2a17b80890233a1161a14743564313a13ec23360f0923354de5218244e3c1859457c9e260acd08ab00bfa8792431b0245937241ba00627212400bd805a2481282afc0b3c84bc4b4d86e182ff28b580f24878244fb9e308200210050b4a85a643ff01304088a22ee42f4016f40bfc86f246f32379d0d320d36034e01a600dd206a306b70369c45e8863e032c834580bb08412020a01720082284c245bba10a40854044d026b02a590f068b8f12ef08ff454f01928090a8412048b844a8200223fd45c4863e03250121508280594026321231196e86400ca10400432ca1dd82d2a11d10c8c8c8e431f031f8459c866605bf816f84e3c1bc9210a42ea0bb085210f8c22e5c192c982d09dd05a5433c81a001a1e0b5e42b520ef878ba27dc3da41118092a08b74573044804cb014c920d01b222238466a10ee159a0bf0814c9123e245a0b2808ee42462323918fc327a0cc08662431f031fc0c8c0c97454b0e0e43842566885d419750cbc863e063f01918192c1f1811dd08ff430aa18590a0a050605070283c1c2e076d0241818601efc84fa1114211a811ac0f5f5122089f00f0c887704fb86e803c4c1e304bf0817f50bd00bdf10f00110c112c079c513f83c990bdc099637ff04d6084ca44fc262c1ff8449a05d605d3841291a1e8688431f031f80c840646032c819c80cfa068d068f019140cbc045d053b823b9149e05261127a18240f48a26005eba25e825181114261489401e4c851110b781e7108860fff020d225bc099a84ce422622ad80ab2154a088a1316184e8aef0ae309f603d22182408bc09c642eb02e9c0cca976c2095042c1120a27dd0fe410b40f0c9e260f1825668374005fd42f40878017be0443044b01e710b4aa22c45cb813450cbc8c7e10ef842e8793442e81e4ca1df463f221290ee210b04400220b0216816950f0c9e260f18256680bfa85e805ef8110c112c10ba07932877d18fc221245a7017290fcc16990ffc065e068b817610b78109942b7042d03c3213f813ee07a447afa1178183c09c642762425c332c16950b7c21fb50e9010b43c341848085a05a543ff01e193c4c1e304acd017f50bd00bdf0221842e8112c0f2650efa31f80cbc066a068b813b00bb08f5f45cb86e8009a2079c4da11a848200219680828131a0b4aa18f42e501724172e219410daa874543a4864e0c6a42d209fc41c2174e07864f13078c12b3405fd42f40110c217408960793286ed0c8c863e032e819a409a204ec03ce23d7d36841ba035090476423aa149815bc04c548b9a0ef90cf02e9c0f0c9e304acd017a0088610ba07932869808ec8a4f02930309d26da1316191c8649463f019040cb406900262a2938613c2e9c0f0c84fe04fb81e911ebe845e0276211d5358a19a610ee0ba70f0d0584105ba2cbd0a04169542f004764323232390c7c0c7e068781968209485bd05bf816f842b207a442eb01e1910ee04fe0acd0110c217404c61e4d05a545278149842dc0b5e4687a18f80c8c045d08eb051c412305a542d3216f00b7a0b7f02df085590c7c065d10ac81e910bac0786427f078980bfa8bdf044b0267c0f389b4231a5045e02712698823ac19640cca0d1e0261813881e4c87a4430b2309d0bac0c1e03c326f281ebe88770d6d278c13740051d02f70c4e833ca829467b4656c122c9a65317f08ff42d2a18550c2c8ffe1077011d90c8c8c8e4647a19250c7c0c7e063f819040c940651066f819e40d0006910333033980d0c0695033c01a40090a856a107782d7916fc05bd05bf816f841fc210545930165918ac0628105ba313c138e058402eb0309d183c0f164de503d9d10ee1e260dd006e484172431e0c2aa076459b815e540f4855802ad05508200283d80af2a0f910552076830aa3ff841e2165a0c2a8b3702ce081d90c3a8c56031420d0906905a582d2a293c0a481f18432523259192e864c4326a18f818fc0c7f0320019040c8c0672067701a141a3c06940340833d80ce20d27023aa15a841a00b5e42e502e5857b416950c2c8ffe05bf016f40b7c20b1459301659189e20b742c201758184e8c1e078b23d9d10ee09f70f1306e80372405fd4627218d42d1416910dca8699034c01ba434ca7d1208008615503b2315c0c3a8b3602bca10580aa88555154f0d0f4344a18f818fe0646064b87c6023b416954022a05a45a702df80b7a05be1048011d908ea9f1842b6819290c7c067d40cf101d0a6508ff432323239191e863e063f031fc0c94065103368337c0d0006910697033980cfc06780f8c0121540c820725039a0678493228fc0a440a3736bd07fe07ff03ffd03347fd830ac10010c2a8af75033a2c9c0c3a8a370493210900a848ab7362b045d0ae5056302a68550830aa1ff81ffc0fff059b816700ac6054d030ea2c9c2a8423fd0b4a861543ff03ff81ffe203742b602b780adc0475432323239191e863e063f031fc0c940cdf03400343c0d220ce6033c0121516bc85ca05cb02bdd166e059c02b1815340c3a86290aa105a55014811d9149e1f1843252325d0c7c0c7f068f01a2416bc85ca184f0bd618af08ff42d2a18550c8c8c8e431f031f80c940680068781a440cfc048545af21728172c0af742ce01875164e045d053b85728202040083068c2782d2a7fd10b9420074323218f81a1e0b5e45bf016f8f8bc16950c2a84764f8c21929192e864d431f031fc0c82067d03448349c16bc8b7e02df02b7d164e060d0c3b05a54ff1011d9149e1f18432523259192e863e063f031fc1a3c0681034482bd9172c0b5e42df0c27847fa16950c2a86464647218f818fc064a03400343c0d22067e0242a2bd90af48b9602ce02d790c3a8b7e02df02c9c56fc23fd0b4a861543ff03ff81ffe05ad05ff02ffc0c0006010301030d8186e0e37038e81d540f0007ca03ec83f9c1fee05a802d5018640ff88fef4399218f4093204dc02b487ca80fc29f2c427d07ba03ea6858403f527e243f181f5c4fc7011d90c8c8649431f019040c94065d033681a000d1c06900242a2bd93a908b370249029383e6c150a11fe84693eb508b702ca07dbc47741ff83efe88df0fb2216500ae0867e463f0345c085a176208009f720fb627d9c080088ff4325019b40d000485457b22cdc0846150a116e0594023a215c1191c8c7e0cfd04004fae27d900af48680431f01918104e11d211fe8469046f812150c94863e033e829dc2b8c23fd3eae04854325218f8e2f46a9d08d2064648fc057a830b2656c34ca1b340fa20168d0b48908f02ff217f50c5c06350d40a313921641b4a080285a64372a37391b9e9c23034c81a700d3c0d9e06d381bd030b4919e0bfb040043ff011a815ec85410212010940fcc85f202681c25876721620d1dc7c941d9c9f2605d78790821d17c2827d1f058d30234dd1a7c869c069f81bf4ded423fd3e3008ee423b222d808d01216383223fe08ba0571433f231f8191c1ac4047fa117411dc8571424a06b9833ec14043c4c1bce0e088698034ee245a08028baf03c827b940f5c84fe0f13078c10bfa8412021707bd034c004114acd0113821747b121a6e8d3e434e034fc0dfa0dd70b8687b3d0c2c9ada42f7018d8627423fd092804953da7042e3dc31e2602fea17d4b53c11703dae8c8e4324a31f80c8206660348027190a4a309e11fe88ee4d6201250149e04854ddb9d488b9305a283ff03ffc3d4c1ec443fca397d0f3284dc022287a6c175e1e3a0ffc0fff0f5d21ff10e648f36426e02ebc3d4e84453d210400447fa2ebc3d38942c0f53a343d0d129e9b431f031fc3d500646064b81110088a041607931c7382228f2f8a161cc58200223fd114e0454074f03a9c08ea8646431f0343c239016963d200f3603cc81e590ac4053a02d2a1754174c0b5e4ecc0d0f82d2a18553b7c8bc702f4017a83c9884a103ff03ff81ffe1e77438e81d540f0007d903fe23fbd0e64863d02b4817483c6084fe025207ae83ff03ff81ffe1e62438681d001dbc07ba07bf81f050f880f8e43e48393d0ad2063d025201e9109fc1e304de89b5d87ff812903c9e0ba60f2e01cb4e4041ff81ffc05d205d3072010e280e9703bc01f481fae87f04dde018f4f18413f80f540ba6390107fe07ff03ffc3bc41e2842b081588153e0e2607e3a1d201cae877403e701f950c7a1e3a02e91e3084fb813f81ecc87a84e4486ed908b80468020d27878821417f90de48de7434c81a700d300d6e0d3014c2829d07224f0ec1bc91bce8699034e01a600dd20d6e0d3015038b900642847fa16950c2a9e140ef7a1634163e05514ef6867282d2a18550ffc0ffe07ff82ff817fe0602038e81d540f0007d907fb81ff11fde8732431e815a40ba405fe43792379d0d32069c034c01ba41adc1a600a81a13f80f5c850c022e0138908348ccf4320064482d2a77b10c7c76c611fe85a5432302e9816bc9cc80d1307fe07ff81c050ad238da0b4a87fe07ff03ffc0e1a0740076f01ee80f8287c407c721f200f920e4f42b4818f40a7405d205d3017f916bc86f246f3a343d0d32069c031f01a600dd20d6e03210698008349503422e013f83d2423fd0b4a86154e9b876c10a0a0a0f03e181f20098c8659431f01754174c6f3e0b4a86154ea2076590bca05e6030e01f910ac41d9a432ca1969196e865c431f031f80c8006410325032381a1c067438af04c6429184c4831f019b8e90c23fd0b4a8615429d02e983b16858d058f81fc8154e85d539d706154eb5875b1185c07e642b1075e03ae686464647219250c7c0c7e0320819580cb406900d6421494ea441250149e05260ea424db0e38c23fd11dc845d0eb6a18f80c94706a1ffc6c22238e169611fe8ffe0687a1a250c7c0c7f0321019640ce40685064b832bc0ce0041a4242a6b2108ba1d58050f9b0687ff01588354e854d0647231f80cb40ce6034306b21154e8a1f0b2d06b04acd21a701a6e69820b4a861545ff81800613c16950c2a8a1e0e9d02639098c84d602f3025f93a40195a0cb48c7e06471ac4847fa16950c2a9d1e424081208174c1d2942f281f910ac4053a0d62273dc2a9472010fcc8562029d06b110c908640066f029fc547418f80c8c6b12174c0400447fa18553a2085050507820bc094c104a4687a18f80c8c0659398d05a5430aa3ff839ec85e5030e030bc0fc885620e80218f80ce4068502a922a990a70165a080088ff4325012150a74082f024a0154911dc9bdb19cd08ff42d2a185539d2858d058f81fc81f8c856202ea82a9916bc976c0ce50400447fa16950c2a8ffe0e4022ffc0c000601061701f990ac41cce431f01928090a853a04178125011dc8c8e463f033980cfc068602aa215c42cb410010c8c0d1e0613a293c105e23ba18fe0c9738351b8f098b07fe07ff01e351c1e0791039c03c781e3e8f0e03c606f000f148f1703c121e181cde078e03c8018f40ac40445029d02e980b4a8615430b2720039121c8a42f402f580bd40b5e42e90343d0d1285fe431f031fc0de48de64321034980d320d36020d218751abc0df706ff0117008ba0631062721e111e2c891642cc01454d7547194e43c116837626b120b4a91c747ff0343d359e863e050f9b088200223fd0b4a882f025302d791a1e8689431f031fc0c8c0c970d62023b90928121611fe8615464b0196819cc04c4429d0283c0aa8858d090b0926431f065182d2a175416bc8d0f4d67a18f80a480646022e88ee82d321734173e17f61a6c1b02166c1876080088ff47ff01215092808ee420c011740aa4855145eb05968200a16990c2c8fff054f01d301fbe090f061f81cb90fba9b264372a1b991b9c8dcf434c834d80d38069e034c036780dd206a306ef0369c0de81a65081e06ff10bfc844a45ef21024107e0b5f054b22af82a2c11a4242c22783d141a6081cc6c14372c1ff81ffe072c4d2907e983ff03ffc0fe29a520e5d1aa7090b0494024a8485854f01a880d5406e50ab0844a884385a486af21ac10d628699034e034fc0de40def06eb01bf8b0ec1ff81ffc0fff03cc21c910ad21e6a2ac011f60d321b0635d614ca11fe9aa73721109302d322a7885cc18590b3c8c4e4d7486e2830b21bc90de88699034f01b841b2c51b20b4c8616454f11c68df0840183ff03ffc2026863d037ea1cc50ecc869c069b90848433021bc208c13f00a0409fe0280193e863f0c8e86eb970d830b22a780d900dbe0379014c90b328c5e0bfd1a60480f92a486878b5e834c21a640de4109334bb09f7027f07a383ff03ffc3786073142b20e5783ff015a40aca1f960ffc0fff0391a15a478fc1ff81ffe07f042b4872d845b04748b55064a829d0111408b804a4023aa106930b2323a0dca8dcf434c81a780dd20df7037a17d9830b231392d4e984e0dfb04bd425e212a8095240961bee86fd434c81a700d6a0d3706eb14ea829921a64364417c0166c18ca0dd20d6f29d51ad00a6506e54a778dce8d620485829308ee863f019f82b941aa90d588699034f01a600dd20d6f2f9306aa435621a640d3c06e906b784a90097a84bc44a7812a0d7041aa91aae8699034e01ba41bce12a417ef06164258812f10d6a8d6e434c81a700d7c06c106fb81b2809e48c4e4299228984df416990c2c8c6602e70bef84b30b778d8286f2862b861d8da5210050c2c8ffe031301fd90ad2063d0849a1bc91bce8699034e01a601abc0d6e048b212e90852543a25489b4236470616454f031785ef46c6c200c2459111c6af6080286e946eb2375d0d32069c069f81b200d6006fd069f0404c089a19b1206f06e946eb21a640d3806e5037e8404c828c196520e2267a0b4c87fe05bba4a90176e1f820c2c859002c885a28200a1ba50dd48699069b01ad40d4a04ba4214845083ff015a4159e1f820802888e35cb06380c650ca7032f012c0268416950c2a85e402f301e650f4284d604cfa44fc262419c80d0a05960aa90699296907fe07ff01fd825483fba0b3c168a18fe349a080285a6430b21ff8179e0625031301fe90ad205fc46f3234d81acc083e085d04ac8200a2a78107c04c80895051d189d060a0c610d360df91ae40803046d11ef063e305904290208a11410d348d360d4b040142d321a600dd20411425a8b778288825380a6486c8436521a640d38069806b70698025ec41c83654343d0d12863e063f81964195e044504c72131909ac25fa0c7c191a092a5326354a8495045b08ee82b50af6847f2118c48b41134208c1a7035841a64374c233847f4147862741005091a088e0cfe08f7823c97998809a24590dfc8d3f0d630401434c150e8200a375d1a7e0d3e2a1d0a360c3b101808030494023484768687a1a250c7c0c7f03230325c202e8494022e08ee8286012884c741699350c17fa080285a64369236990daa8699069b034fc0d480df706b301ae03508170d02240223808a0842904bba17182564185930bc05f6189d110c0b4d04014374a375d0d320d3f0369034f8152e888e30fb040145df8140434ba05fd42ff2223808228429025e21ad51ade8699034f01ba41bee06fa25410836080304014219021b8208c323918fc199a08028431021b0411834c234dd1a7c8699034e034fc1bde06fd06eb961d82240bde863f8696830b217483476848a0284014240e8207c60487067dc3488843a043b06340787410052fd0896e0d1e814c90d9099ae0d9504fc0281192b830b268550b20059102c901d301fbe090f061f8169133ee06e54373237391b9e99e0434c834d80d38069e052b814000a040698035c81ba40d460d77036681b680dea0da7037a01e31175e108403eea669cc0fc1859341019fb484221a611a6e8699034e01b940de405a342d22424cca741005115c08af03a88675109c019934cfe811f110ec0baf1d1d19730c2d046c082317c20ca60675d0a04633e0c2c8a9e04ff067800b4685a442c886761121c06200cd8a1b210d9286ca434c834d80d38069806df8355c21080599423288fe8200a1b951b9c8699034e01a601aae10843355194c0c96042102c22245a080286164457022bc08b00488024481d440e7a89fe023ea1aa91aac8d57434c834d80d3806e106fb81b001bbc06ca06e70379c0b4685a44cda0313918dc059d029921444b934185918be062d09cd061642840142429941a640d38069806ab823f908fc841e332b04014cd0a40f0216c8a97441f987d8200a2a78332c841e0208a65ac0894844d02ba2130031b6305e31c465a20850104608745fa2080288ae0457812200ea20817024301ce10a00043a0a0d023f90d548d5646aba1ab10d320d36034e01a780d4806e906fb81b140d940d6f09520582c2e1a0532425e2134822841aa91aae8699034e037dc1b9c0de7083f05a382d322a78222e14fa0b4c8a9e02d221b991a6c06cd036d015d90aea8b8e0a7d04014433810e0208c18590d308d37469f21a640d380d3f037281bc81bae05a342d2240f0210286350bfb1947024805a4854ba15290b8429fa0dca8dce434c81a700d300d5708420557c091a11f2325699320200a109808a204014c9a21a640d300836082306a10209043d8200a3ffc10ec0867021c01ca08744617c69bc10050b4a861643ff03ff81ffe18cf43b703dd80f8487c507c7a1f280c440728478721e950f6098d102e902ebc174e05d603dea2d791a1e8688431f031f80cb2065e0c7f22258089a042a03cea2a5d135c04ae0517813411b4e8bdf034e0379c2fec1005088618f30208a1a610d3206d2037282a5d0b46855e31c70401441f8223c20be0f2742ff21430135e04a202f4098e836901b940de4054a42d222b9c89f441b834d410050b4c98d7441f82bb90b8805c10bfd05a642f6817f90b86265e08028a9e060b84a8457744260200c17d05bbc1620175e1ef60ffc18cc4afe07fa83ff03ff831740fee478fa63110b100baf0fc107fe02e902ebc0fc089164200a357930d286990369112882d3218591ffc0fff0c42a180c0c0805b102da030f80c4207f847332626d0b1018960200a245922008d5e46afa1ac10d320d36034e01aa80dc40d37023e21679083c5276122c8d5e434c81bb40bc460aa08028a9e023c024591abc86b0434c81a700db20dbe0372834dc0b48842802cca1045107e2bba1ffc0fff0c2c039790e46971a42c4041a0c3dc10a8208c435c54bc1b940de405a3430b224591abe86b04358a34d80d380d3f0371037580dfc103c02fea5c3481341084208c10051abc86b0434c81a700da40d3702a6220fc208c37590d3841aa0b4c85fd42ff217d093a440f054bc31f8321c3ff8305c078d45d783ff80fbc89164c24a1ac12078869c1bad05ee02f68313917cc2dde080285a6448b235791abe86b04358a1a641a6c069c069f81b300da40db603790367c1bac06fe02fea5c34227a973b089f05881152c840905cf054582e9182b863f066a832504858834018590de405fd42ff243550c6a0abf048b216791abe8d360dc5058802d1a1b991b9c8dcf469b01a700d3c06cd06d381bd0223815320a8a8b9e0bfb05942fd50baf0ed105a5430aa2ebc2fd005d202ea82e982fe084f5027e027f80a00078543c221e400f0c0f17078781e381e2c8c1e030482d791a1e8689431f031fc1a3c0d260613a18e0a94c3ffc2fd6072343c885f04be1c532048b41824117e15ca0c2c8508028483e581e1c8500029921b212b3c1b2a0d6086b1434e034fc1bac06fe0952170d84f705f44727435790d608699034e01ad4be5c419d0d3206b5048b21ac10d380d3706eb04a90a7541b201b7c06e50b038532883406a28bd00401828015fe8200a1859153c09fe048b2569829600d5e46afa1ac50d320d36069f81a880d5406c806df01b940dc406fe047ba107808948511029925e950c3c0c6e2bf706164627216780bdc11f70bfd091646af21a641a9c06aa047ba107846742438122e16f3427a813f013fc05000281029782df0171f422405c64112c04430447012401ffc17824bb583d590b100baf1e9f08ff42d2a3ff80f200e0e073781e181e2e0768078781e380f1a878a42c401e2514fe176d0242a325d18fe068923910b372797063e1a1f0401447fa1695175e05d605d385ce40822844d0b8385d510b10071103a303e5c0fb807bc03f081ec90f2a8fbe0ba3879e863f973c847fa16951ffc07f507f781c540e9a07c107d383f5c0f3087a043daa2d790a1809af0251028bc095c0c1e0344a4de518fe08d7064b848587ff01614b93c3ff80d30869a469f21a641a6c0d3f036601b481b6c06e5037701bc80dc40dd70b93016882c408b0e0fbd05a6430b22a780b3c861e031a90b9831f064a87ff03ffc1cbc872342c402ebc72b41005089c15090447010450d308d37434c81a700de406fd02e9016990c2c85fe42fea2f9c0bea49d6080085a5449b024dc09380768476ba1db10ed48ed644d781430145e04c2489f84cd87ff01fe10f22858805d787e2830b23ffc2c7e858902c4018f42dca86210733252c02a8e9641434c81b842cf410050b4c8fff054f05a5529600e564b56859150d320698035201af80d8206c606cf01b581b5c0dee06fb837fc0a9c16c742fa815810854089f42a2214780ba031be080286164627214540b3005a246e721ba10d380d3f06ab8365c11ee8532423081188082289be0b59810a82b04100517dc0be7051f218400852279a0b3a16a94b2006e9831f0d1e8b4c05a690b4c86164952017f90bfa8be705bba17b00b8c0c4e425ea37dd0d321ad61ffe59a626d8199a1bce869c06ab940c830b25a102cf086f246f3a1bd10d32069c034f01b841aae0d9606e7823dd123c11724a3585a2830b21ba50dd48699069b01aa80d9016454371023dd0b3c8c6e22e506164b342551d091a091f034c823dd0dc20d5742cf21a7018dc06ca0a650fff072b22ebc391c18591ffe1641072b22ebc0e4692a402fea59150d32069803630594c11ee8d57434e01b281b9c05a24840a124493941859123c05a246e721ba10d380d3f06b70365c097894ea08b9226980c6c28fa0d5406e5047ba24782d14478d0d32551e1ffc0fff03fc039792bfc15a60a580551d2a3c078d4447012340d3208f746fb835590d5886ad43572404c1a6c069e069f81a800d9a06d406fb01b782c3a162045871616888e016292078466a23f405fe495005fd87ff058542960113d05d787de8aafa12340d30949e11fd040146af21a640d54047e421415b082d3218590bfc96030bfb0616454f0168d2bfa168a18bc0c4e428b22f980bda2dde12dc57ea18be433620d2424e0b32168a080295a60ae8054782bb295eb434c835380d5415470a35023dd08fc841e02c288ce83ff035781bee10130a94215f00b1015db03be83eb80fe007fa03f0252c02b408a7f0fcb10930a58152583ff03ff80fec0fee4acd024592a8e86990a0e950382d321ff81ffc15b40809856e00fec0fee4acd024592abe8698469f21a641a7e06b506eb84a90097a84bc42ff217f50b8c0b9f16ef07fe0ad401fe80ba454360dfc955a069f81ac448b410051abc86b0434c81a700d540d370a5288fe831e8424ca8c41bc928348699034c035782abe245a2aaa95182b2d0699034e01ba41adc540e0d6094c8434e03758952410050b4c861643ff01fe42ace8d5e46afa1ac10d6294c8434c834d80d380d3f035501ad41afe06c4036401b940dda06a9069b81bf82abe101302140104508da883e020f0223c097488fe4278013c40b9a05890299217850b82150044e7016680a2c8c5f0b4509164aad0404c2abc8699034c155f847f224782d245558200c1b94092005a242cd15008200a1bf50d380d370214150e83ff050682960147d0a8f054940ff8071a03a903e380ff207ad43f2a1748aa341aa8a0641ff82990145a048b23db9122e04f60a9d011f92a5086aa48591013830aa1ff80b0a07e94a80230780c120b36059b8422d0c94864d431f019041a3c0d270613a18e430ec11f91aae869c258d063d09520516827e605fe486aa1a6492cc1ba51bac8699034e01aa80d605036080284280a86a4a911bac8dd7434e034fc0d600d3e206f088e082314c80a2d02459111c449e1bac8dd7434e034fc0d600d3e207312a4025e240b025ec1ff81ffc07fc03fe81c681c6c0752075301df81f1e0faf03f801fc40ff40fee478fa14e8a70c1a640d3806980374835b8080285a6425e212f50968096705bba2558208c2358a4e416950ffc14bb03b3213e80baa0ba605af2343d0d1086894345218f818fc0c7f0320019180d020c97067b8530021168495021701168477435790d608699034e01ad41a6e04bc481a84bd8234812500af28474422e856a8280149b8306818380c3a8b5e4693231fc344c1a601abc40e60978885608db0401422705290122c8d5e435821a640d3806aa069b823dd083c10460802888e02468104511ee8698434c86aa82270411860f143d82d2a1ff80ba405d505d30516816bc8f6e4687a1a250d148c1e031f031fc0c80142d057ba15e10cfa0c97067b8233c11ae056a4a3e8422d0f5a88be02ca018242b94185928d48699034c035780dc20df7048b2404c0a240462047ba355d0d3806ca081c8478d0a648c6e0b3d0401454f01a880d5406b5047ba1234083c0916422521ac1129c069c025d234dc0852104628aa142f4a1e21a640b0a43be0802846c0a27a1a640d300d5e206f0401454f01a880d6a06c8025ea12f1107c1025481aa13c409500d37422521a70123e06fd080985328a168af78200a50bd0d320d4e035501ad411ee84bd425e21234083c08ce4255102586af040d8a1244f102d2c1ff8285089b6026e0f1f83ff03ffc0e6289b70e470401434c035780822891644b3812f11ade869e0356140c8200a379d0d380d57047ba22b8088406f246f3a1a640d380d5e06ab82459091a23de0802861642ff217f50c6a059e483781b850dc48dc7462721a641a6c069e062f01aa80d900d5f0353014c9122c84d40246846e0228418590bfc85fd431a8167920de06e14372231390d320d3f062f01b201b1e0532426a0a3e827a813f013fc05000281014a82662136b42c404ee50ac40a7f09e982ebc0ed0078e2797040042d2a299c1e1e87b1460f0235c0a304f0a0b4a8baf03c801e15183c08d7057ba4728340c2c9c30ec2bdd0d008684431f019040cdc0cd70547212e027743e5c0ee40fbe077301f840f648f4f43c4a235c0a300c1e02d321859153c044309b7a1a640dda06ee044b04d4c15ee854009c8024591abe8d36035e81b880b3c861e031a817f10bfa85c002f122f790b9a04c104c78135499cc10050c2c8448044701e550a1804a204d784de5095a04ae03cf211340822869a469ba34d80d3806bd037101ae80b3c897f26af05a54277219a50cd4863e063f019640d10098e42de8b5e830b21b8499d4196918fc347e080285a6430b24c282680893e049f810300b6c0545094303b99259a9356434c81a900d7806e10228216790c6a13560dca113e498a104e82d2a1a010d0286824342218f818fc0c7f0320834780d100652066b8249909dc8a4f04af0309d0c102d7a0c2c92d4048b2357d1a6c06e20836059e83b903ef80f64878943cf2307811ae051825bd057c044b04c282652113d057f01dc81f7c4c12080285a64206016d80a8a0afe02be83b990eec92cd498a02459209c848d0372a37390d32069c03540355c08da11f21abc8d5f434c834d80d5406e503548169108da0ae708f90d9e46cfa1a641a6c06e506af904e82d321859153c113d096a01ec90f12891642be8307811ae051806af2357d0d608fb7434c834d80d3806e5037701af40dc40dd602d221679165c063502fe217f50b800b7745ef217340982098f026a81e79135c04ae0277219a919ac8c7e063f832b8197c04be099b048d0248022380b48912706e72475c23e416200a9486d246d3a1a640d380d5e06e7104e830b22a7825648d5e46afa1a641a6c06a2035501b200dc408fe42cf212340c6a0c6e0225217f1132c14ca122c92a8209d11b50952a29980ee007d603ec8473c3e64168d1b9c869c06ab90f0894f11d582d322ed80bbc2dde107e14fa0b4c91c40c2d040142d324a110934049e049f01dc40ef8078007732158814fe128608e6047e50d320d5e048b22ebc0ed284ba46b721a701b9c475a0a000baf0ed305d202ff217f50bd010d545ef81a641abc0daf0374837dc122c8ad6090484910938c31390bd82dde189c86360a65126542b102ebc24d892590f1d089608f1a15750a000768078781e408e6416991f2e077207df01f841f6e857d092c02ddd243c925905d38789828011e3830b217d017cc079e4627217b80f2a84d608f1a110c09f809fe028001ec91e9e8789446b830780a1804a222eb040042d2a16990c2c8534053f815000ee40fbe03f083edd243c0b7742fa02f980f3c8c4e428d017b80f2a84d608f1a110c09ea04fc04ff014000f648f4f43c4a235c183c050c0251012b8131c84ee484b865982d2a18550c2c85bc02f6017b416bc8c4e43caa343d0d128631031f031fc0d280d26030ea2c9c0c0c0639050f8c5782d32185921c8858505978118c0b8a05a345bba1b9917cc0d36062721b680c5815da236e169a21aa41d60c7c1a020b4c861648f1a1a640d9006e5086a816890bf8849008472317c0b980916430f014c91abe84d4069b01bc45f7c10050d300d5e048b21234111c04900208a168908500dce447ba1a706abc12402d143ff80fea0fef03bd03e9c0fbc8562053f841dd0b4a8676463f01a20174c05d516bd062c02e20bde88df02ddd0b9c0be6030a218b0627416990c2c85c402f60185118cc313a085023de0bb805d916ef040142d323ff822000ef603ea044f5161c117008c8a1a640da4119c048b2357d0d608d36034e0367c1bac103c02fea2a59173c042a0a8b088e02e9010050b4c85fd454b22e780854041142a2a432034d410051ffc069806af01ba4122c903c02ff217f50bd00bdf0221822380890048d0208a1e61112c0428021501134152c87a0436a2146809ac069e0356114b857ba263921ac1a0208f4048e0a6505a6430b23ff80a9005fe42fea17a00b8a0bdf089f21a640d300d5e0374837dc122c8b7745f3017d0189c87a042f70225c0a340798426b010051ffc0443041f84471091a04114366a34d81aac0428047ba13f013fc050003daa3d590f1a850c0251012b8131c84d0483886598366111c8200a44550d3206aa036601b482242883f088e243bd09f81127023e2118c122c86b0434e034dc1bac0411481e010a854bc10050850046d4208a1aa51a6c1a6a0802854c42a5240f10bb4432e080285a6454f020fc14fc85c502e105fe82d321a601abc06e9048b240f00bfc85fd488401531152e85c505cf0b778200a1b510d3c06ac0447012340822842808f9040142c40168d0dca8dce434c81a700d500d5e06ab82459091a08fe423e213f0085011b6091a23fa080286aa047f211f908c6041e021402459082286b0434e0d3782c28168d0dca86e6434c834d81abc0daf036d0245915ac046305978575834e0da7831f0659830b22a781b7c06e502d12168d0920062e02c2859982b505788375210a80a8a8d361b3f05a6454f017f10bfa903c42e001ba51bac8699034e01bb80d600bde4224091682fe217f50b802f7a20780b0e0a9906164826108e834c8df7863f86828218042110d30869a469ba1a641a6c069c0364036f80d4a05a242d1a161411ec1081430b22a780c3c05994248814c90a3c114209ac267e082410460c7c19a611fe87c403f7048582d321859179c0bcf0bf9049020d30a9e06df012402ccc23fd0ffc0f8e03f8048585978916837921a646af410050860043508230616435801bf4823c16910bfc85fd4317018d462741a2118fc19da20e841ae18dc14ca0bf88bdf044b055d834e0d6e831f065d830487a4837e234d80dc4167a0c6a05d20bfb06b0122d06f2434c8357848b423fd0e800e97090b08ff47ff8393c0e5a121608028fff03792379d0d32069c034c0369c0a9888760433810e01c7e070108230dd6434e01ac00b488490122d069906fb8c4e82d2a1f0c0f902d7a189c8598122d08ff43e483f98242c23fd0f7c0fc6090b08ff43dc81f40242c16990bba05da16ef0401422701045111c245a20541006080285a6435901bc80bfc883e02e3013284abc10050d301028041f041182148401855f818d42cf410050b4c8967025a0104516ee8d3e469f8dd78200a1b210d32069802268223c208c23fd1ffc07c107eb8485830b21ff81ffc100803fb03fb90ff007c203f6018e818ee313a0c2c87fe063b018f00c7a07fd07c781fc40ff4313a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 12659 16754 == neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 12659 16754 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 6] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [13, 8] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.upC 14 0 [12, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [24, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 46] (by decide)), ⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.upC 38 0 [36, 54, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.conC 1 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 1 0 3 (by decide)), (m.bitC 6 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 13 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 0 3 (by decide)), (m.bitC 14 0 0 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 14 0 3 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 3 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 1 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 2 (by decide)), (m.bitC 21 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 22 0 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 1 (by decide))⟩, ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 26 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 1 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 4 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 41 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 45 0 3 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩, ⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 11 (by decide)), (m.bitC 3 1 0 (by decide))⟩, ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩, ⟨(m.bitC 6 1 3 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩, ⟨(m.bitC 11 1 5 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 33 1 2 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 4 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 3 (by decide)), (m.bitC 35 1 4 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 2 (by decide)), (m.bitC 43 1 3 (by decide))⟩, ⟨(m.bitC 43 1 5 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 45 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 46 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩, ⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩, ⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩, ⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩, ⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩, ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩, ⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩, ⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩, ⟨(m.pairC 44 0 52 1 (by decide)), ⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩, ⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = true) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 105, 121, 141, 143, 155, 158, 193, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b52 : assign p 52 = true := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  exact C5Leaf.block (assign p) result b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b107
