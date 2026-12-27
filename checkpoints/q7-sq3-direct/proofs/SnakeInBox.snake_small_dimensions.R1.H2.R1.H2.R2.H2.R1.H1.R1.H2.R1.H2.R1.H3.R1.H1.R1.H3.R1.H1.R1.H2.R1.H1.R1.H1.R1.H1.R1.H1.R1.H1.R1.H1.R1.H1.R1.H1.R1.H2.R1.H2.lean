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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177397289094))) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 48930482233353)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 119309428007063)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 98531217785703672605851654)) (.fork (leaf 113812943986823) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 58829174317131) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928820162629) (.fork (leaf 51132727140365) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 61028197556295)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 131405532684431))))) (.fork (.fork (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704738771141) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 65426781003799))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470702081848601313436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))) (.fork (leaf 141302345441489) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 64328209031205))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))))) (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 115457138711701987074490430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 4235779) (leaf 4268551)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4358455) (.fork (leaf 4292929) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342099) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4325725)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4276583)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4424073) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4505999) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4473273) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4555199)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4538823) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522457) (leaf 4587993)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4522463) (.fork (leaf 4538847) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 116559775957036)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 11677818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7fe07ff97be909b00a67029a064416b3edda3425c12830be2407240394839580e5c07300399239981c8e89bb02c801c99bdf81cb20ffc5efa426c0299c0a6819105acfb768d09704a0c2cea026e81ff40ef703e301f580fe407fa076321e590b200fbf44ff8bd1ecf441ff8bd3a59ba42b516700b3925ebb44fb814c814cc5da3458397b74b1facee626ddab6615b180b1b02c802afc38a0abb86cea03fe81dee07c603eb01feaf4cc3ff8bd3604b8050717b400ff0071903a603bbc0f8407d207ed941443b041ff85b30ad8c2f622aee1b3a80ffa077b81f180fac07fa2ea38ec687ff97a6c0e4407240394839581ccc070628288e4783ff03ff81ffe5e9b2f4f822780e4407240394839580e5c0e5f4399239980e0c5dc62efd215b00adc0b072f5136901bd365e9f058dde8faf4e93b98b38336ee1ffc5ad61d350ffe2f49877887ff174ac3fcc1ff89b6c4dbb43c622c6cb6563f5e0ffc0fff03be3675072541ff81ffe04b80c88166e90ad459c016cc2b6300b4c5e8243be215c072543ffc0ab05dbf2f1333b640ae00724039481ca81cac0e5e03962396d14f45e54442b0b75910d40472069d234fd1a7606a006a581af81b0e06cc06bd01c08478889fa027f01ca11c9e888a43112145814d6cc964290028fc09480c6a4261013b10c74267a1ffe5dbf2f14b79111a748d46469d8351c0d7006ee0b8787c4513f404fe03942b4f8727c7c4508028fff2edf827e809fc07284727ab37811760516023a2233c082484a62f17825f90978970f44f50b4cc6ebc1ae50d748d3e035001b101b372ab21ffe5dbf10052cab83ff03ffc1ff40ef703e303e380fac0fe603fd01cc91f7e886e2f078a5390ffc5dbf04fd013f81edc87ac6f08175e969f576fd698c2d5d0ffc5dbf14a7227e809fc0f6e43d6378045a7cad0f45bf81704ab6e12f2bb7e06b846bb234ec0d440d3a06af28be83ff03ffcbb7e5da34533014d02026864a2cdd21c010e028702470323fe81c760750077b81df00f8c0f8e03eb01fc81fcc07fa07fb01cc91a760d3e03500351c57708ada06ad01ae01a9e0d3f06ed01ad0bb9891950587023b908ecdd1403c636c0c24241ff81d8ccee6428002c5c097141461ffe5dbf05350299c125659ba4398ddbd87ff175187d341ff81ffe5db26e95824ac12542d8c039101c900e520e56ba3f0ffe07ff81fe00ff2071903a603bbc0f8407d207ed8397db1facef9424a012e2ebc41ff81ffc0fff2eb781fd81fdc0fef43fc01fe40e32071a03a603a681dde077803e103e180fa40fa607ed81fb81cbeb59f2c7eb3be5b37484b802b502b6c0fc8dd752ebc221b8baf289fa027f03da90f54acde10040a7c82424427435c42c39655c3ff80ec08500b3a10ffe04fb828380a04076066ef8f6aace916b58ba565d462ea1227dc0a6259ba6ce00b6305b30dd5503ff03ffc0e480729072b01cc00e648e6602b701cb1baac0e47676e4ee68234dd0383ff1675057708ffa077b81df00f8c0f8e03eb01fe8ba8e0ec645071742c3c6537d66db41ff81ffe0fae6cea0e5783ff03ffcba6207220392039280e52072a072b01cb81cbc0730039881cc91ccc07062e74da4083ff167500ef80f8e07fb17472e93c1ff81ffe0ffb6cea0e6783ff03ffcba2a0722039201ca41cac072e0399239980e0d69020ffc04692e81b67501ff6077c07d7030badd2c10050ffc5d0b427e027ec1edc87ac4467822f8209430b8ba0c85342cdd2882d6cc56e950a625a72b37507fe07ff81c880e480e4a039481ca81cac0e570397039780e6007310399239981cce07060325173a513ee05310507166e95b20ad98513b4b1d87ff830b8b5a40e5b6e251662d322089be026e026ec13fe0e4e439337280b9665b6242c28100516ae862242ac172d51a74869e469fa35191a760d3e03500351c1ab40d9f06d50373c0dec487446f5835980e0406ee0475b06500c584207041b07141207805f645f3216c4173c0544154d0fff120e5c97adef88e541ffe59e9039621211080286b146b3234ec0d400d5a06d50376811dc903c10d5a2aad085488be1ffe5c756def96ce11a760d3a03690375cb92c59e90e590401481e1723811dc9a84445d01ba57a6a104a08028b574311215601ab686ae46af331f01a7c06a003510379c0dd20def06d7016a90b52a1ab48c922cf808540a974643016c40bd217dab8a68d3b069d0375c0b0a0b57431121560b8ae047646ada1ab91abccc7c069f01a800d440de70374837bc1b5c05aa42d4b673d38a08b3e0643040f01556b8bd0bed0fff042b09070b8a21cb21ab40dcf5d310fff177ab48a85d7a4c7c0727a22ec475c18891ffe056a16cc215b00adc072c42c4829e8b65619100725b6f85b8425c2e56eb234e90d3c8d3b069f035680d980dcf06e5023ad091404890ca80b4f823b235691ab68d5e5663834ec1a7c06a206eb81a981aec170f2d12897e8200b6f7cb8045c08469d835580dc80dd70b879704811dc8d5e566f01a881aec666209125ae2435d235d90d4006a206cd81ba41abc59c714d70fff06ad0a7c81c9e84fe25949b8585aba18891a74869e469fa35191a760d3e03500351c1ab406b803660373c0dec06ca038101bb811dc970f024501224097c8b4f4535a191013d4052246352259c13560b7745e58beeade9b6f7910ad6f46090886b146b3234ec0d400d5a035c034fc1bb408ee4b87dae2adb128e556eb410051ffe08de042596ea90ad4056c02b701cb10b120a7a2d95864401c96add6469d21a791a7e8d3b069f01a801b0e06cc06e7837281acc0702024223ffcb75689fa027f01ca11c9e85160535b29380a40aada96521542b31689bb1186a34e91a77678a0ffc59d407fd038ec0ea00ef703e301f580fe40fe603fd16b481faedadd6d99a14b8322089ba04db827fc0f2c87a16d9b16e2510de0fbf42c49183e50e56d84b6c4db7f469d234fd1a7606a006ad0373c1acd11c6080284844358a1ac91a760d3e06ad036a81b9e0d4f0477216a508ac25d54200a1ff8081408be041f81eb10c0a089b5fc622b380cdc8aa7064b83efd19d567a2b3ce11da0802862243ff16ce11a760d3a06a703628b67c047646ada1ab91abccc7c069f01a800d4406d00374836b80b5485a948c9219040b0a2c67044da10a009f4040a07b736d00a4543efe16ae855847f704016d9d331f0109c226e0802ca5611dd0d5a06e79a8482b50aee10b13670a0ffc59ba42b502b68577085892d9501e3113ff670a08028b57425c021b8b5e2db17469d234ec1ab406b80366023b908ec8489045d029ad109c297e44d55aa88200a2d5db5e88d5a46af234ec0d440d4e06eb835d8b6065b08025f225f920516bde16aead0f42e0812f12050662a08028b576d7e2b43d0b8204bc42149a448200a2d5d097c897e421481049129e2ca21137040144773295823b4100516aea395024221ac51a760d5a035c023b908ecdae25687a170409788429245d0401425f225f90852083e082507fe0763336d90a000b16025c0137a81ac1ff81ffe07516cea0e4683ff169adb3a80ffa071d81d401dee07c603eb01fc80ff45abe0763336d90a0004b8026f14145b3748b1757715a8a425c0137810dc3390456d0aee1b54a23950200a2d5db3ce28ed4477211d9161c06b1445f834ec082486b80214812f9097885c15a1f0b5743112167808bc08ee46ad2356d0d5c8d3b069f01a801b6e06e406dd81be81b3606e905a7a2d290c5806440535a15c80a2c4d36457b2171060bc1ff80f1889ff2d40235690d5c8d3b035001ba4b4e4e2c20802da7a08ca823b908ec88bf4bab0d3a469fa34ec0d400dcf06b301c08b4e0ad98513b2bb883ff1081c767007e6513b0fbf83ff03ffc0e4407240394839580e5c07300399239980e0c5a406d1bb69341c9689ff2cf31662d137659df439321678b3ce239507ff967a40e58a41c081e33c39476c26f82e1ed9ba46ed21bb90be80beb03500351c59640d6606a30b759476c3ffc1c8ecee84280012e0137c50516cdd22c5e801d67f9137c59ba42b6015b8b4468d5a46ada35791a760d3e0351034e80d4c0d7616eb025f9598e040142ac59c38200b68605bac08ee423b2a3b5117e06b14209234ec0852efca1a74869e469fa1a851a760d3e035001a881b3e0dba06e781bd81b940d66036e012110c44859e022f02d3d11dc8b4a4643015c817dcc45f9a6d0fff0725a27fcb3cc598b44dd9677d0e4c859e2cf388e541ffe59e903962907011dca8ed457781ac515568d3b1b55460f05874a1c884e8d5a87ff8b6610adc22760e590d4b06ad13258477416a91b9e86e84374a34ec1a7c06a0035881a980d5c4c9651db09bf02b859ba9ac90ca62cdd42c3e828c2d295c1486e4459f034ec1b9e16aa1ffc32980e350622447721228329e2d3e1076222e965286a2163671420ffc0ffe07ff83fd91fdc85700e630b57431121ff81ffc0fff2cc5a2db816de05b802ee0319818ce0e37071d01d381d3e077a03e201f501fbe0ff643fe03fb90e62864a04958489d0dec8d3b069d01ac4b31e0f17650601d89232a4b39481c82c1c0b2033f404ff9306c7df4ce409bae0762689f8fbe87ff03ffcb2ce8a6a24e3965e80ff20e9a03bc03e181f4c07ee072fb63f58268aa83449321e683ff03ffc12564b20439101c900e520e56072b81cb80e648e66073381c189dd0cdd7039622c5c0a013baea80658612c7eb61b8b1c0d8eb032516540b2b6876e07bb93768783c3ffcb2ac595347451653472bc3ffc1cde594d1c954dda26e0a1ce6ca6c3bb80fa24dda0f13040145abb6425b24e8411024d024d8126e0817040d94cc0b0f485900437963a914be0a062c9401211aea686b1435921ad11a760d3e06a381af81b9e06f606a781b001c0c099e6431b065190dc4c9a113717d247f9040145abb64390a6c053a053b03b780f7407d007d501f640f0acd5007cba1138b1f889f70503014140f608f4b6915137781e6e88971f35533026ed14c88a3288590b0f558ee26ddb28300f0a53302c3d308ad207886ee46a3835184f3163de9dbf629a1ffc58ea2c77163dc9dbe1d82b0dc58e06c75936ed0c944a0c03c294cc0b1d961ea1d96ca0c1d57499d911158e308030401423496299b0dc58e043251637d103c081f26ed0e1b83ff58a18200a2d5d0ffc58be429b014e814ec0e87076f01ee80fa00faa07d721f640818040e05b382dac0f0a978307cbb6321138f62921e9689fb2c4533505163607ce453d0633c40ee42cd4351040145abb394da660587a42c813504a2a88484424d024d8126e0817040d81ac5aea6d273469d931f0993406a9035f0361cb0d0a3421ffc0778a73707fe2c37162800ef94e3608028b576c41214d80a740a76071383a1c1dbc07ba03e803ea80fb2040c020702d9c16d607854bc183e5db1068887024221ac51a760dcf0378136d10b2289c698761e460802d3302c3c161e90b204d4128aa2205eba9c1dc49bb41e1ab0e08d3b0358812119a82859003b88d6de8afc1af81b0f61ae16ae85b902dd4ddba998161a09bb4d1a608028b57424d024dc0938077142c852588200a2d5d0ffc0ffe07ff812e0ab128536029d029d816ec0e27071503a1c1d140ede03dd03ddc0fa007d107d323ea81f5c87d903ed01030081c0b6705b58395d0c94558c2ac8a21b89aa00f976afea1764ad72d80803d8227e8319e58274252028ac110e04844358a1ac91a760d3e035c01b301adc04bc4535a26a84b7d5d4d0a2c4d41445d82c6c0f9c8a7a0dc283e69b01c58180535a225c0a448917b02506cc46cda34ec0d400d56035729468311218b00b482f0a0b5106c946cb234ec0d401a6043560468abb5a293c0a500529052382928aed2848526a0a145811760b1b03e7229e8110e0791443f0245c111c57df469d8361c0d980dcf037c8698114d685a84463028fc13cc05a1079ba13a99a728c16464b031ac0ce857a60dc28f9a8311235380d6206c1037201c00af808d9a4367236791a7c06a206a381b101bce0704037c037580b50c74f42d0816900ad00897063522fbd1e6e8c6b1fcd95e31127501e20c448a6b4290028fc18d48f37444da31acaf4c86e84374a1ba91a7c06a0035101b101bce06ae037c011d113cc4aad4275224e80c002ddaaeef4e7202d421684af2a8d3e06ad81ae41bdc047445f7a231813d405e2269ca12f1192c093a531506c406f381c10af18893a027632ab45bb418f717df0b564310b5df50bc404ca4663a3329192c064c0345034b8aedc868e062bac3a942342fbd18f698f7430002318aee934e617de85ea2bb723258198e0694026521861178eea360c428d2e19d6d5908c6795d44aea684a40515842740d7006be06c381b300df204bc4535a1211096404f206b3a13a109d286a20230030591af60bce6fdf05580fde04468477a1889090a4d41428b022ec163607ce453d07fcc370a08ff47cd221f8110e091704470225c0f228f37426c828ecae4086f646f721be131ee8d3b069f01a88118c0700036201b380dd40a6b42d4227980a4005a10274213a918d4893a0300031acad7ed6d91f5f2324ab8aa34ec1b0e06cc06e78698114d6ce7204f302fbd7f3613aa0c4486c1038015be51a7c0d5b035c836680dd004744535a16a19ce408c604f5014800b420bef425e231a90bc4093a063595b097d7c0c9602652149a69cc18850c4486c406f381c10a4be0c6a46358faf8ada20bef463db39c90c0006e946eb21a801a8e06ae06cf011d1118c4aad449d15b6409948bc71d4695afd186c8b47243206948310a1498149c061c434a232581a5c4e739a73062142f10fe6c80f0893a026522938ad848c960345034b856028c57460f82f5eac84346856ecb0ea751b0b565d4686481186c8a8f16d5869487a5a13f8ad6ad610ad2907b06b4fb3505163607ce453d01814965221bb430886e14186c8466028e03e69110e07914288821f8112e0f37426cba59824221ac50d648d3b069f01aa41ab40d5702340bc3136a811d2319e56724311359a1110e0d3b024221b300dc40dcf035921ad11a7c0d4706a783818ace80a6b4290028fc18d4889b45e702fbd0ad005a949e5816a11636059a03e7218151774188936e06dfe0ab007914288821f8acd08d3b06a581ae0088c8916accb06b1037201c02b2fd59090e008d3b06b501b30ac00698210fc5647424221ae50d7489160443834f80d40079146f38366c0dd205110535b1d3d9ce40a3f05f7ab8891e6e85e20635813668f0c633c0908888703c8a14440c44cd41448b01220122e0b1b03e7229e8370a0f9a444b83cdd09b256280535a36691a7c0de7037d01c10a4be060c0635231ed18d605e2a3c306224290031a918d63ebe2b0c012f113d4047446ada34f80df407040306031ed0bc54782127404aa4265235ad0bc40d3e05f7a1ba273941bd91bdc8def437c234ec1a7c06a0035101ac41ad606ba03670121131ee89160443829ad095409ea09795595458d816440f9c8a7a2aee03d2d09fc06052af3017e50bf0d5c702f1017a8097c897e44ab024e8abd0099b0f231d26279c2b01837b237b91bde8d3b069f01a800d620d6b035d0a8784bf55728abac86f6469d8355808d063de0bf285f86ae3812f9ab988d3b06e788235264ece7231df06b6026b096faad3017e5ab7886b8435ca1ae91a760d3e035001ac40dc806a606f381ba678ac12f912fc84a41fcd882410a2c08bb2ad5829ad1b348d9b469f01a800d8806ae0275213d023a427a809e4047442752c3606adc15601bdc8def437c234f80d4006a2035301ae80d9c04be44bf21290088c85160c7ba27a8535d35049ce2048448cb85f9aa02075c8310a19501a5c4e749ad309f70507141443ae4d34c0ffc0fff02ac15094a86cd4a20391039180e480e4a039481ca81cac072e072f01cc00e648e66073381c189bae072c6a53152a1a9902dd62a9ba17500bb2170f46eba1bb11bb4cdd6069d834f80d400d5a035c01b301bcc06f606ab836981b6c0dca06b301b6488e28484455782c6c3af28e5b453d155181cb4d1440dc2a16a1263ccb294246027e814d685200e5104016a9c2233c08248a962a9f217c00b4815a60802ad4c428c829ad13d4083b097913df0803040145abaeed4a9fa5523437b237bd1a7606a006ab0375c0d5c06ba05bba6874097c897e44b58a42d107ca51a0bf285f86a84234ec0d7006cc06e783798097cb9164376237691a7c06a00365035980e04486367332d284a4be05f2163a829ad0908852244f51d7983720375c0e0034a320558e4592dfa06b9469f137581bceef1616ae85b12a66a34ec1bae0dea0380153cc37a84dd6a9c5040146f7237bd1a7c06a0035501ab80d7404be44bf2253c129c04124214811d908e89f3136a9062242ac017e50bf0b4a32431ae459179627cc05f322c6c0d7286ba46430321c1a7c06a002d4237181b364e360b410b57435c01bd812fc8b870bf30b574311234e90d3c8d3f46a3234ec1a7c06a006a381b301b9e0de6037b037281bd60702037705c3c7118423002fca17e14f983bc542d882f99190c0c8702d4229ad09187f021ffe513f1c8f0fff04fb828389d12391e16ae862243ff151190b7405fa05fd817f817fe06310319038fc1d4c0754077d81f200fb007f407fb82d9818b40ffb6a26351e00fc2843802ed016400b18076447ed21400a8fa8504028103d6d77da1ee29cec32b76a27015601bcc4af2a27e07644507021b816360fda453d1516d1a760d4b06c38373c1bcc06f60903016a1a8c00f5b427f12ca4370a0fcf42b40d6dd7104653908e004ea44eb22459506434e81a9c06b106c51514513f407b84d1c840e47432226e96521b85081c8fcf869d938be713d4eec0ec8d13f03f0a10e00bb537ae9ca6cdd7299801f701c56077003de03a2c0fc00f9603a303ee81ef4077119c81501075d43ff81ffe07f803fc81c640e980e9a077781de00f840f8603e903f6c0fdc0e5f59c8150103b043ff81ffe0a660809b3a980e008702469d81a800d700d3f06ed150541d340778274c0e5f83ff03ffc0c940ffa071d81d400ea20ef703be01f181f1c07d603f903f980e64b39007632140281ac10050ffc0fff058394e7da770d3f6420881c300ef88efe07252192a9dcc1ff81ffe53ea07fd81c780ea20f8e07d703f980e64b39002c40ec68200a2d5d1ffe064a29e3a14e814ec0e2a074503ddc0fa207da02060395da7b44f0f1f2f53d80587875c8507021b89a8204844358a1ad11a760d4703660373c0dec2f114703016a5a4c60bef42b4177b9a6983ffca7840e6726ebc3e5831134ee50c62063203aa14eec0b101d92141c086e95c95330a66f07fe07ff03ffc1fde87f9038c81c680e980e9a077781de00f840f8603e903e981fb607ee072face400ec0d3a04809b25e0a0dc3eee161f3be61ffc536e29cd13b7c94f21e2a1ffe538d432514e451c540e8a07bb81f44a714395e1ffe4dda0725a386e9b841ff81ff60fae9b75040145abb4dc10a6c053a053b029dc1c4e0e87076f01ee80fa00faa03ec81f680818040e05b382dac0f0aca0c03ae3353c9aa00f9750a34db4a6ed03c6e99e4100516ae87fe07ff03ffc0822049a049b024dc0e180e6f03b703bb80ef0877c477f0205c10360e4a4765a1928a6604a0c03b8a3aad10de534826a0812110d628d3b06ad0373c5e2288ee42d4b49cd159c8d86140c058503ba34cf598f84c9a23d6212111a76045e06ab17cb8be017dfa991137680e72519402c40756a6eb93c009e06074603b88ce400b103aea11de862142a614c490a140a17028601d041db607c029912ce40a6428b170eb54dda1e0d04b819c80ce1c0eb48500272b03deda5b2850203d7317a919be8c960216019d230e4100116acd2be4537814e416be0e26074301d101dbe0f7607cf03e7c080c05ae295fa12e0672033871a35a1400162e4e5603e634b650a08050207a523d7da5c688c7028e012440c220b46277921a150d0c8d0e4326032681936065a065d019c88f6c095f09e308cb0308816051a0e8684464b0325c0ca20caa1e9b103f99570d3109ea431fa2968812119ef6859e0b510622696407b2116948de64643034ec0bf08dd72e1f06e446e5234ec1a7c069e035901bb04f26170f9c294dda0f0904004477a1889a50a8408044f81144114c08fa039b01d000e940e9b03a9011e0a50c84b819c80ce1c0e688b170280139581d1cb333456b02158a5141abd1a6213d480e74887e02422245c122c05a85023a16840c884f7845730b82915160aff4635864811a0eba8d464b02f1c14f6c9120a04073e454581845a8cd376839c4100516aed1de424b01268126c049c070b039bc0edc0776077703bd80efc081b02da016d8161d4972110e04844358a1ac90d688d3b069f0351c0d7c0dcf037b0353c0d800e062431b21b844dc1889179c04ce08a60c6a8311218b00be0b88aa41c0ecb650614950755c28ac133c84e842304870a92321bd90df08d3b035101ac40dd41076458d81dd113fe4b29250e04aec767430b813fe522905db817e50bf0ae974311217c00be40768426d148cd1b9e8d3b0380031a9179c2f9a1d9d06224c67928701d9c8bce063521c011a764e72411b085a5baf0558037821bc50de48d3b069f01a800d6206d2036c01b680e0006c4037482abc10fc1076458d81dd1152c0a7a259486e143f400ee643b5214168fac1560a3be8a0e0437012f10d7086b9435d234ec1a7c06a0035881b480db006da037201c000d880de70374837bc155e087e054b11d3d0c449052444b816900ad0048443b4231a917de891604438122018d605e20767213a009b2076a427f014447d7c04a20995513f1d5704004477b4685101c0877021e021ec08fc0e0f0388838bc1c6c51a2425c0ce1c68ca8b170280146d10a0805020388341f0815a40ae038b346f10df086a2037502a2c342a85a1090d05a882fca17e10bc405ea1ce5302310884044a7cf3356519570d3100e2c8ad628d186af4408c51a945d70aebd639417e50bf085e202f51399915173afe10ac8f129bb4386aa27c4dda078d03c581d94078803c483c1c0e725191458394650161f36ee4cca4ddc427f0781a8a0211a4a31489f716de3377111cea2cea2bec0ae65068113816ac8b574d64945515ea01a3f058d83c3d14f45162469d8352c1bcc0e070ccb2d6dc1dfed164673901108122e0916171122fbd282aad1202f112fc816ee878145c7013f89e7051630b610558593d094656030d3a0358929f82425454c35925154458d9455831de05f94993a34ecac6d30b5980930369a82990e232a8d3a434f234fd1a760d3e035001b301b9e0de6037b037281acc12714242218893d908b4a4517914ca6dda1402744c100116ac84b8284e224b8125e0498024c839b81db40eea077583be867200eaa458b814009cac0772688925c3d175c2dad06ed21bb90d400d4706b3035187432087e044703b3da2268504028101da51dac8a37288a84aec3b3413640a227856575eb10a16ae8622605681d99a1d832ae1a620cadd0bf0d0c242f1017a8a0d42793469d21a791a7e8d46469d834f80d400d470366037981bd6070203770ef154f9805b10767a2f9909b20c870535a1440111c2be6131d0504028101da51dac8511286d29e4d1a748d3f46a3234ec0d400d47037b01c080ddc05f9686505f8a861221f8111c0dcf4375234ec0d440d3a035881be0743205f942fc23b3d0bc405ea738105e202f509f301d9e84d9051b82639285a134610fc088e2856214100a040769476b21444151606110465813c119be8670433923258192e0c9b1a1d233f81a1c08b651dd32ae195bb39d8408c05f842f1017a864cc8cc7464b033389ccc8d3b069d0e86468763b3e161c50952846a1d080f8225cc28370eb682ca03a5c0fe02bc75a62227dc141c4e831d7f5080474b03f781fce346259c38ce400a004e562840902b40858cd9e9cd25c3ea0c6338719c8141e92e1eb4959cd3507444fb93b780ec24e55113a8ebb99570d3106a3032b7673b141b42fc4140276ad3ded9e1020469f3306e446e5234ec1a7c06cc273321a793c9c1005114e0454074f141481cd48a0e0437063f808e88d5a46af234ec0d440dd706bb05c3ddd64140275bc2d5d0ffc0ffe07ff9410d16de0e3a07fb23fb90e62864a02b81375c9dca3efa080287fe07ff03ffc69a65035420803a690ea28e464325015c09bae4eee0e8d0ffe2818b3bb80fed37621ffc0fff281081de01f4c0e5f677ca2998202687004381234ec0d4006b8069f8376a74c41ff81ffe500d45330404d0c940700438121df01f5c07fa039923efd1a7606a026fc81ae01a7e0dda26f01a0983ff03ffca0120fae9e1b0fff279893c009e06500255dc015b83964100116ac8b57431123ffc9bae077103ef01cb19df4092b272b03ed99ea234c4195713d480f24cf6f03d333ded15cc4fa1446581ec508804fb0442b0b6b44f26b586195ba17e19de00d3a434f235190bc405ea069d834f81a8e06b80366037981b940deb03770ef154f9805b102de02e1c0f388be642d8225e909b20c87060f8152012ac0a6b4288022389f708c9603288331c0994882f02372cf640a48269e0ca84f675d532ce205d0a88ae03292cf861a248118357a4fa4195ba17e15a7cce66435ca34ec1a7c06e406f3c74f8b87a2eb8575eb1da9f2a20460d5e93e6d175c2baf58d532b742fc339991a764e2f08ed05a885ab221585b5a27935ac30cf08656e8d3a434f215c41a760d3e06f303728778a85bc02d82307c0a9005814683a1a11192c0c970328832a9742d3de15b5a4f080bf11abd083b22c9d0dbc86e0469d81a881bae0d76346f4f541d7d0efb085f6397067b0aebac72f53d0e11de8654033f0341c11fe85719de518d727a121a51192c0654033f0ce200ae2046c42c0a1601115e0548675508cb0308cf4a996240ad8282014080f4c87b144658184473373d269e142d6727a121a51192c065419c401164236423bd5ef68c37434caf1e914ae0c9b05a3011b10caccda60d148d17464b019300d280698146215b88200a2d5d1ffe053a053b03ddc0fa2040c05b38395d1f2e85700495817680870055446d5236ad0dac8d3b069f01a800d6206e403530379c0dd20def02fca17e10ab012bb0223339c9de2c176a4714a3606ed41cc912562bb89ca708b60302bd9193c9a21780d3c8d3f5f3c0d4687ff839799df63eea0ffc0fff07c721ca91ef4abb89baf2bb8670f07fe07ff03ffc1fde8e5f47dda2b7e04742d1808c82bfe0e04b1f85a7507fe277581fea6ec43ffc9dbc07309bb10fff25060e4ba5062d9083ff03ff81ffe0ff647f733b78398c3ffa74cc24ac0ae13b561ffe050226ef872887ff03ffc0fec85700e6107fe07ff03ffc9d6e85dc038e03a781dec0f8a07d501fc00ff48ff703fb21cc1137e064a275c22c5c9cac0fca42164262869d82b1d9c5e0cf742d4232580b35097e94183c5a0ffc0ffe274a229980a681013438021c091a7606a0035c034fc1bb44ea6275123e990c943eba0ffc0ffe07fda19283fcc3ff81ffe4e96432501c681d340778072fb3a6094181e2a4f262a83341307fe07fd4ddd83ff03ff81ffe4e8907fd83eb81fec0fef4399336d909bd394e9d0c4a0c078d409084df02c5c9cee0fff273c1023d0bf40720075381df81fd407fc07333395998ac1f26047c1f66047c359963f0683e22408b4718af091770d90558024221ac51a760d4b035c025f91336111a1bae86ec63ab8dda85aba18890d700de604bf2e459170e06ec46ed234f80d400dca03810ef15179c099a2d7534951c460b22dc48c1ff81ffe0ffa071d81c780ea00751077b81df00f8c0f8e03eb01fc81fcc07fa0399336e9097033900763337e1160e4e3544fb9023c0ffc0fbf42c6137987ebc1230535c14009bf2408f03ff03efd0b1938b21a7406e4081cce1ca71522ebd687c683c9c124e202711234e91a760dcf26fd05a8a6f9041d42d4538511a760d3a0372018897432048445a52aec4122c0644168704be8200a1ae00d98097e425f2213c1076048454bf22458135429ae08028b5742ac0bd405ea28d3b035c0367c1b544dfa04bf216a110760ace1fd585548826920683ff4dbe83ff137bc9bba3efe0ffc050226ef8f6e8374a1a800d7468260a980438160893780458647ac469d834e89bc241da0ffc0504028101eb177da3dba8f661006175eaf32162eb5ca10b48f4a162f376208d29af61e36ca0c269acb378280408f82a63e2387ff8373d0dd286ea469d81a800d440d3a06eb81ae80df0170f02fcae45910ac2dd61c5e0391d0e588500058bb57187ff8392d941936de10ac04381a890fbfa59b875683ff01e319b6c4d02966f07fe2506078c82d5216a50b3405a126b3135bc1f348ad604ff812110d6286b2435a234ec1a7c0d4706ad01b300dc406f006f301bd81bf40d4f0360037281c0c486345dba188915160b4a4f6425ded0c7c28d706430190424a288560535a2fbd8fd40c3f4573026581e9685780475a2238113688c604cf826bd12ac4d79464b032ec127e12ea16ac87fe067b819f81a0e06920565215c417b68b8f160d04844358b32681a764194037b26928310a34b80d38bdf613ee0a060282814200f608f4b51ea842710c220b0e069d88a095baa085a037801bd8151628cf05db83e691e6e85f20bf1086f2f07044e0bc183e5d9a8289f711fe21ba11a7c0dbb09d20221c0f9c879142c4c1b98b97a4e590d5ccc7c03500366c0dd243fd0b5508ef432a0196558bc11782bd42d5d0c4487fe07ff934090bf40bfb05ff818c40c64072103aa03bec0f9007d803fa03fdc18b40ffb4733b2c750c94054c268b934659a34a3e3237f09ff9449240a084ec874858382c6c0b220fda453d027fc965220770dc2886a11f9ec2cd250e03d6d1e5e8505051587e19117604ea55550d879a6981ff81ffe4cef45330404d0c940700470321d441f1c0fe60399234ec1a8e2dca0d6d81ad034c012120ffc0fff2668932dd0a140742076d03e390902072a6670899944d7a89fb0f4904014583816401636059107bd227fc5b780826130f21b311a760d3a08ca81049109c814e08028fff02ca03a5c1dd607c007cf81fc01cbcabc746e7a34ec1a744cb945838164016360fba43f4a29e813fe18cf0dc2885307e3cbd3113ee993a0ffc0fff261c839180e480729072b01cb80e600732473301c18963ac57b42a61325116364c98664cb32680908845e02cf016a91b9e8d3b06db815c8088895068b66188a161d30f61ffe4a4f1cb5055813cc888b87ff8396d14f40584261eb312413fe4b2916f1931d499102fe31cb50fff103b8b55d10b421a8616682a3c1c9ecc7c21a9a115810fc7f561ab486ae469d81a800d6207000374c2078200a3ffc38a0a07716aba86a1104c42cd05450393d0a0a0a2b2626b318898be86ee46a3835184baa75aa0dec8d3b262b1f318200b31513a54cc56469d8381c9898884e141587028200a34e92eac56011b9e86e8469d834f87172870461c94bfa3fd9062242d202d2e507416440a1015de56810bb645b7eaeac06eba16a91a760d5a2209447187ff81c99136c09ff5f354b66258ea1530089c4b7025bbb15ed97ec4c10259ca2c1c163730a2983215a1424221ac598281aca983809ff16de0427109089ac9069d81ac91bcc0d3e06e507b20ad0ca2ce60cd2684847b075e35924a7e4ad0a34e90d3c8d3b069f037981b947b2298084c0d458dcb388443901c40802848446b321a801a7e283f44271f648200a9995163608870242235990d400d3f141fa2138fadc1005472a04124467a053855f8bd40591609ff97b14be8653f2145811760d3a4535a34ec08841a6044f330de8200a1560090886b1435a234ec1a8e0d4b06c381b881c0c199665e72111908e0083b955b0558146d22c1c16364bcb024221ac51a760d4b1adbac9e8311215600b412abe11de8621431121ff8090a35b7048b816a10b484b79253f234e91a7e8d3b035001bc01c0e1a6056f6a35980e040470051b0296818d4887e022102238112e141542b4031ac61c609e605f7a2edd61bc05e205c712e30971a4b9025c992e09142c0a1a062701e651e8e8f1f59e9213684fee8bda4663a32583494ad011e56893b1ead040045ab224b9593487f87ad4100116ac8a6f029c83cd91e94879057aca136828c29fde9342423d0c678768010b44a1c0793a1e3908b8a336140c05053cf707fe07fd03bdc0f8c07d603f901fea5b7416440a112b920ffc09ff05870633c431007e6650e0d6dc3cb410050ffc08a7022a022a81c1e0e6e03a081d101d2c0e9e03a8a3a9c85c6c2ca4583816401636074643a4a29e813fe4b29103b886a1859a4a1c073da39d90a0a0a2b022702d5d08e898fe06ad2356d1a760d3e06eb81b1009d484e845bf8266d2514999413fe99da1ffe0eaa075f83ad80eb80eb7076381d680ec20ebe0384839a81c8ecb27963b0b56650d862184ff82c38319e2188250e03aed6b6e3aba1ffe092a04958e4783ff03ffc96280ec643b203ae91c8e864a02b7475c83ff03ffc95e40722039481cb80e600732473381c180e58864a02b7016408744471d46eba37691a7606a004ff835681b9e0d6602d5216a50b4244714503014145b7887284727a1215222c1ff857704adc03fd03efd10de05902572a29982026a862438026b6ce0952b884c9c1b8c20ed07fe04fb828180a0a2dbc520487ac832511ef4959e4ad644fb890296de499380b54cad20dc61075843781ef00fc30ae2160e05900f7d01f701c5607bc03ef01f801f2c07e104ff90965089c04016555012115b7806b143592359935920d3b069f01a801bcc0dca069f8e2482b429ec8541fa2139028431a90b4816a2145c0a6b44f304e88200a1889090a41d6254106b2494fc8d3a434f234fd1a760d3e035001b301bcc1a6046ab837281acc070202380213810fc474f444381108122c04685a30216900f248a6b44f3015a018d489b6186f02fbd18d63f200f4d0a06028281ec548ea1e9a94ae8d3b03588bd44350471ea0ffc0ffe07ff81fd81fde87f803fc81c640e34074c074d03bbc0f840f8603e903e981fb607ee072fa1d8109284a5545330404d0e0087024703234ec0d400d47069f81ad0232a04844d411a60845d25d587ff1292915be0adb07dda1f9113fe89da0c44852004f309888635504d113fe4a36442b128f5090a4a402507a141435926f461ffc0b07145cca3887ff012111acc86a006ed040f010b43eee1ffc4a2307dda21bc20788dd746ed21bb91a7606a006a3835681acc0d46024221220350440cb11d52dbc4c8b0ffe05870633c8c3807e4650e0d6dc795426d9796419d10cec8c96064d01a281a5c0d2b1a318bded0c389fbb0603acb387ff40c891e58c6a955506cc83ff03ff81ffe046904ff1270d14d40a6724e39279c0fec0fee07f7a1fe00ff2071903a603a681dde077803e103e180fa40fa607ed81fb81cbe89260242235990d400dda24f4104d1207849c81f770ffe92ff07fe07ff824ac124e0722072301c901c9407290395039581cae072e072f01cc00e62073247330399c0e0c048446b321a801bb449cb42b701cb110b71fea1ffe471d03962216e05643ff81ffe0e0e4495871a9a698100111de87fe07ff03ffc9328880e0407823ec08fc07064707838580e220e27071781c651c6c0e37071da38f81c7e09bf0325015c08a20c9a5442d91d70715d2671160e49a024ce913f0715c633c933a49961c57475b207949990715ab04481e42c5c89f898cf230e0d6dc38b41ff81ffc0fff24ad01fd81fdc0fef43fc01fe40e980e9a077781de00f840f8603e903e981fb607ee072fad67e4bcc15a815be0adb07dda1f9110b71f9e10af25b2080287004381234ec0d400daa069f837684f30103c10d5a979c555c16201ffc3586217603da951eec17c4280826d809b40f2a479f228ac6786901347032351c0d684aee080287fe07ff924890b28074a074b83bac1ddc07c007cf81f440fe007f107f323fa81fd60e5e4325015c0137e2bc746e7a1ba10dd286ea469d834f80d4006a2069d0375c0da006d6037c124b110ac085b07dd2c2d1110c103c2494a10490b18089667d749272494902b07dd49e6020790d96160e351207dd21630715c1fa60ffc0fff2469a14d81d0e0e8a076f01ee81eee07d007d503eac1f5c87d903ed0395d0c94057004df8215c92108b07205603e5d0b1838ae0f9d48f007cbb23f40f9c858a243a90cf81f348897079bad61967b423bd161e425e230e03e6990c28d3b03588225c1e6e848456fa8b7eda3e51f040f9c8588217610c146b0c07b047a5b05f10a0209b6026d01e4590943cde0c448aa646d521b591a7606a0035881c000dd20def02d5216a5840e05f860cd85f983ff03ffc910c850a03a001d081db4076e07bb01f041f140f8b07c721f240f94072a5acd019280ae0489d442b922b1860a07a46458122441ef48b1723f30d6390f7c850102f903d795bae1e6a2bbc850606ebab4c930f5229d0a98488853cc3223c69d43de9185c0b1723f311fd46b1c87be43d2217c80a03224e10ae489502fc21bd91a760d3a06eb9222e44a5224481583dea1ebcad460f35103c46eba34ec85d8430503662f4f82a609e6020780401609ac00f83ff03ffc90848496039b039bc1db60edf03bb03bd80ef8877e07252d6580c940570042bc85a856b47e882ac01b881b9e05a00b550dcf0443c1948311321a117ce05f104cf214606354188917de89af45e728ca864b34a482fcb0b142fc418891b9e05aa42d4b1eb1167605a45d5f42ec02c4110f41daeb5861a8901dd10ee2c30520be21da9136c04da028083b390ed08a2b051f829ad0d988d9e469d8351c1bace2c60ffc0fff24102227c1cdc074103a203a581d3c0e9f03a8a3a9c0ea80e464325015c0137e0588042b8d44885d843051ac301d191cfc8e7b60be31c750a0209b6026d0375d1cecc7fe0e7907fe07ff91fd00e4407240394839580e5c0730039881cc91ccc0e6703250215c1ffe43050727b1fe88ff88fff2176016200e50b5860280905f109b009b6026d11c750e4c8e4e46eba28ac147eb4ce1ffe40ac0e590fff02b5015b85b30c7e70e59444b8dc507fe23f2a15a85770ad8c16cc215c010b6075003e347e782830182061fc162a173c2c3e130c2c5da60c1ff88f80901343250323c0e008702470323fe80ea00ef703e301f580fe407fa069d81a801a8e0dcf069f81ad08f8e8b0723e5a1630887a3f5e0ffc0fbf442d8d30551dc40e48f86910508ed0b4e83ff03f5d162d10f68cf847bd02c447b883ff01de81dee8efb23db8770842bc7a784dfc75c851d81190111e247e8f5604124200a1ba50d4006d6020f0aab86e790768200a1ba50d4006d6282d04004477b1b39137e479542280114408f808fa0745a3a6c0e9c0ea6046d31c755822858c1c5607488477b1e1d0f720f9e07d381f500fb00f96638eab0450b180f9b5c5607fce2b2c18858ef685fa0627818a00c5207fc03f031c755822858c1c5707eca3b101ef00fb807de23ba2baf808941e72080288260209234e91a7606cc218a91b888e3007a643d8a14048ec8079c4f99a28fd3bdc13686b0d05f28e12473423ae91d311fbf1d720f88471d46eba1bb11bb49a3f069d834f80d400dcf06f301bd81b940d6602422221c122ecda20802c73942ee11c751bb4ac114350016301acc0fd64413029fc0824844a079fa121109b4088716ad0f2b8200b0c548e30082623968412869d235191a760d47037b01bb8244f1c760800c6fd05aba18898e38471d42f001784244e87b643d021bd9147e04b6069d835fc4d7c40f22bdcb0450b18044a221e8f3b8200223bd5baa46ba56b78236d08dca8ef04638276c105e08ff44bba195114acb5a216ae862242ff02ffc0f9007f407fb82da88de8c315020031bd509b42df50237220bc12ee8cbb464b01951742c11283d141005862a0826020921a791a7c0d6e06c591b800f44c6e207adb0bb00f70c6d7451f81404118c13e208b242fb08dd099f16fa8b75c12dc08db43dc2231809f28a5b13ed4315046db0bec8da489b6616f07a24797a1ee18d4a3d6e0ffc0ffa03a801f180fac07f203fd10c548d6c07fe235d03db9866807fe2340825d9097489b6026d024fe354410015baa2d6f18b684baa34b91a8c11b6846e446581ff81edc87fe1ac3105f109b009b6026d011640f2c87a143d6228ac0a02cf0e16ac86514653ab5bc5bea0c96064d832dc1a5c06960258a17257bdc100116ac87fe0256012b80848358a03d0acedc11b68f6e44db816c1194cc2fb064d01eb1197e0501147c81e591456cf0e0ffc04d804dd025dd093c1e5a0ffc054c042d919b5136e09bf07fd01d401dee07c603eb01fc80ff407a14587aebe820022d598c74892e0497812601cd6076c077501de4080a0b5e025d232ed197e8660464b0326819360c9f032a033380d240ca60695833b867100b0f0477a1ff81ffe046e446db1870503808cb047fa11241dac8485045781da5712095b205158140417b433ed451b028fc09a83b3e0800c5ba420202d590c42c62842fd02fd817ee0bfa0627818a00c52075203fe02c3c6c14b78e89c70621630f218a818ac0e9b0587909788c380fca5adbb61182002201e30dc2b597d0c23bd0c42c5cb447f0285c0a180479047b0312c161e3449029f460e84db2f47820031775192c0654065b8337c19de068a22f5117c05aae867646772326819360ca606958198059ec45f50237220bc12eeb51f452b2be4852b814a8186e8976460f84b1854582a3c155c106542508d39e2f44232c0c22277e1ffc351f5a9da1979197e8c97064d01a201a560b3a4603c5ce82002194419760674034a02a798ba4097744178c5550afc236a0a540a56046da15f861bc30d90c38857e698508ef4310b02b116540b2b02cb02cb811ee0c4a031302c3c692e89860200210088462355f1f8d07fe07fd01d400f8c07d603f901fea2d5c1ac50d688d3b06a38373c1c0c05aa5b7c85a9a2c722c3c8b36c585464b019440ce8040045ab214f8105e04a1054f211b90b943a0c6711040045ab21ff80804053e212f06e14153c87e642e50d3cd0ffc09578afd457d458791615192c0651065d8100112ec852a62db065403ff109785d0aa18816fa81f99112e1e86161e43340975040045ab23ffc8a9645104497024bc0e140e170735839b80e48892b211581dc113fe4568458382c3e2ab5155d8ac645541d553388140e418da056902b81636076643b923b9d136c0ad60545829e809729ec015374555215a8eaa82348216c832c0772456b012e90cc08c9b0545833b854fc100116ac8fff0537029bc0a700e26038a03a180e8807b907cf03e9c1cac892b211583e5913fe45362288a2c5e29442c1c8a500eb7605702c6c0f988f9b4dc2a19d10cec8c96064d034b81a567fb611de8469042d90658153c87cc433a233a90cec8ad6064b0325c19340654067b819e4194c338817e1011b911fe84860487055c935e8eb78477a3ffc89f68876047d81c191c1e0e36071f024ac84560e2b627f827fc8a008b0f89fb26bd0e110b0704ff902b46b401c3a0c428fff2270a313c0c500629039001d481d4e0e664495908ac0fc0c4e94583827fc815c22751f9d44e24234827f810b60b0f20cb109887e750ad4763c3ffc86a40722072301ca40e5c07300707027fc1ffe446b0393302248460423722682249c24243ffc89188b072264a16300b20443e1cb7040147ff81cb1893a0e5b453d07141319e20771a50a209810b421a8437b237b95aae84126166834ec1a7c0a8f0727a1c000e080a2b225722d2e24d410010c448fff02d42169018d48c6b05e7021f818f69fd54300020bc4a1c0977426d0113072743ffc1636448d1c8f0fff072da29e838a098cf1a50a2168153c86f64545034ec71728b3e2139085b6a250fff135c016a90b34447e0723a16201ffe4481621e8ece072dc3ffc0e58885b714d046908ed03ffc1cb6c46d03962100588e0447142422122811d6884b245d1a8409090fff028288f54727c153087450fe61ffe098604db11119092044534583911641c8ec45447ff9116a1f2c100516ae855805c301070543d0e8a1b34ce2111ae0654464b032ed4704161472dd11281ffe437742a61112c1c8ec3a221b2c3f9842bc31587ff90ddd8882058c1cb70fff21f68396d88788b0707ff90ddd0b200e47442bb8ae87ff910811254092721f10391d090886b146b321ad11a7606a006a3836a80dec0dda0703017e50bf09e5013e6103a81c9c872c53e4a2158867c34cb59ed440202c283ffc715c0e4762099105c8828c36586ef0fff05030b8743944e3f21bbd0e8a1bbc10050908848a024610ff511d68a6b6103a212c0e028702469f01a801aae28d4427b0468842b10fbd0a984365042bc3f9831122cf80918114c5c150fff0723a3ffc71f8adbc450301414090a0728523c8e4f87ff8216839650e85160e43e207ff90f9c86cd0f961ffe43e40587072c87ff816221d1c10051ffe0a5e0298014c8125409270723a12110d6286b246b321ad11a760d3e03500351c1ad40d8706d5037980dec0d8b06f5834fc1b0c0dda070302c5c0bf285f84f2809f300e5885e216ed09f251c9caca7042b10e9087600e4f603c213a5106c09c642092212c084d019a1276051104bbb053d19768cbe451d832580c980d2e06730d18c29650de0200c391d483290721ffe4371185b8b8740e50aebd0727a140486ec437761c80906486cca41c0723a236d08c904f208028fff0298024a8124e0e474242211b90d628d66422b034ec0d400d6a06c3836a81bcc06f606ed017e50bf0adda13e4a13b1106ed8761fff0d9e1ffe058c058d81cb16a24391e1ffe085621b5216301636072c442d8e4787ff90d7086cc2fa30e5938d946e7a1ba50dd48d3b035001a881bae06d6037c3a7c87ff824a8124e0e4742422216c0d628d665d40872c828288ee8200a24ac69a642c2444f8229c08a808aa03a083a581d3c42e344ff0215e1a1411040b38243e860a0e7b42c410c5619c432ed197e8c96064d01950194cd31608008402219190cc91976b517197f0977425d22958865208db44658ba1569e68c1f5ad30b564653ab5bc193634e7434b281a8200224e8093c082f073b211b914562d6f16fa839f90e788501051f8b39c27442d5914ae052a19c42e5e90ca88cab464b0193019760694068b825dd12ec8c3745bdaebca176011640b1037a019f00138485f6046e4293024fc27242d590c4286514653a32581936068a069701a5868c628c417bda187118ae8c1b303f058804658d61882f8ad6f59d10a7a1686a15415235062e1cd4c2ca458382c6c0b2042c903a4a1d191d1e89ff053d0633c40ee085a02a830b341cf685052167906e473b4d285089c63fa0c0a1fa0422e1e7ca15026428583816400e8c89ff44eb062242d5246302d4d08ac853e8b07215e227f8161f096611dec2b7423e01cd113fe9af6856a09ff850b08ef6056902b84cca09ff135ea99d908f208f607bda3c7d1e8e885608caaa0bd1a748cbb469d832581b9e065424cd09fb4d7b0b564310b09cc850409ff212cb0a15815a40ae214322ee80bbc0c5607e523cad4d7a8ad6058d83f5914f41b8546752325c0cf2044015754255848b075a03b083afa114c23bd08f808fa0745a3a6c0e68c0ae074722b5813fe26bd458d81d2114f40a8b34c304004477a2d5908d209fe212ca216c832c42674228011441d36ccb20c42c25c4315031581f948ad605459097854fc19e055dc19d16a2e19da848ac0ad19a78f1f83de03a2c0fb807de8453075a605683c7d136c40ae07bdb09300f78886f826f424813328ba4510ac99da16360f7e57a39b86a114b08f01d7ca6bd42c802c1c0fb8c0ad20dc8794a11922c3c0fb8b3c902c307e886e7a1ba91a7606a2037c40aba056c22e856b2d88869d2d6960e941e51136c422a6052c13797fb87dca0fc21bd90df08d3b0351034e80d6206ea210a2b22c843a121a0b550b070227102b4826e421503c9226d810af04fa10b6bbd6841840ad209b841d9160e41bb4d64aa2cc24242158232a2798075d240e6101c18890b5485a942d2104e875da2b5883f205aa4242216780ebc8a8b02c2029e8b7142c1d6df417e50bf0c1d3423489af5160e0590058d90791232a8d3a434f2e23083a40d3b069f0373c1bcc0dca0f6412718477b02b480ea408c42429075c1f6c8fb760ed07fcc47fc2d182ecc98b431df41b95d4f0dcf469d834e945a506b60e6434fd1a8c86a006a381c080ddd020280ea41c020d3102b4826e408c475723ae982ae09b603af216257cd42c1c837088562056904dc1d5c8eba44db2f9aa0da102b4826e2ef51d7541b220ca8eba93cc210d010be0d3f5eb50d46a0ae22158834ea798421a0217deb6c16220cc41005833c8dcf469d835381bae070013e641998311216a90b528c7706432e0a8425089ba0c4306556f1d062a8318bbd60c44855802d5231dc0b40909c469d86e2968188ffa04492bb8248b0e69c3c0e231c52c2d5d0c44c13f03c922f380bcc358620be213680f3885f105efb49985ab305a85d0a865146532329d192c0c9a064d834b8197e06961a31825d95ef695b2030e21725d9bc2d590ca88656464b0326c19760694034c825d95ef695b85a31817242da61872815a4075209b8215c0b1105060b3c05aa4221012201b9ea541469d836dc2b9423bd127605111417a8f0d1976865e56fd83258192e08ff4330819900882a3f25dea079244db0c2dc503808ef585b8127851de21e412ef04015f38a102a032c1ff81ffc0fff03fb03fb81fde87f8038c81c680e980e9a077781f080fa40fdb072fb03a109200a5e0298014c80928092603b0212110d6286b246b321ad181120d3b069f01a801a8e0f2a435c0361c1b540de6037b0362c1bd60d3f06ed038180a0005f942fc279404f982dda079f2b29c09b240e903c5303a81f76a79813e4a2c1c10ae0b5747ff0a3dd5c3a30b7046da11b91ed488c6022b013e9722613b2162f01da4f26e45a1ffc408c42429037d81c405000ec10ffe19c8027fc3c543ff88160076059c801e29817c40ad206b102447ddc3ff8819486f64d64a48681a760505069d01ea9350427864583bf39a03a8216a063c9e1c3d5503090a2c05050de8a2c1d75743ff80f54a8eb4583a78782170465550860d3a434f234fd71180d3b069f01a800dec0d4f03810f9c82fc50258815902a6591701d6110cfe36161ed44a1bae070081010ffe07ddb023881228434042f89e611a748d3f46a32e2301a7606a006a381bd80e0406ee02fc29f314bf43ff810ac042c07ddb02380884feaa162e042c6a250ffe1f118fbb8200b01f90814f5220d628d66435a234ec0d400d47037b037681c0c05f95c9605f89ed1212110d628d3b037b101d60384275d806a13b210b6bfaa71181a3f081caa180f28427dd6de412110d648d66435a234f80d400d4706a7837681c0cf9ca0a0213ea16aec0366027817e1173c3d9d4240901610b1805420555a36a9159ef66e159e0a9743692369d1a7606a003710373c1b9700f6080286f646f7237bd0df08d3b069f01a800d4406e406e301b580dd40442020f02aad0b18109e4311215600c5c063002d0016a1159c2d2a803700d20a02271a08028442020f022180aa88daa46d5a1b591a760d3e035001ac40dc80dc606f381ba41bde05f84242218890ab0062e02d0016a10ad07b220c44858c0555236a90dac8d3b035001b900dd20def02d4a409c2fc410050c448ffe1fd52286c0a1c0a1e050f83b681eec0f8647c501f24090206300783aff057fe2858c1e96010497fe40aaa436b21a801bde05f84447017a9ff2410a0200cff180bf085ea0200a22387fc80412469d234ec1b54142c1c6922b3ca444100516ac8428044b01128109c084f1c6921e691a7604da06c5037a817ccaca705c7027d81ebc84fc04ab828dc134e8cce4667a3258192e0cbb068b016c1094212e6080286f65fcfa34ec1a74894a08028b5742ac017e50dec8dee46f7a34ec1a7c06a0069d01a981afc06d0036b0104908500446455521551133c858c05c5854487ff0f9c40fec07f8038c81d301dde07c203e903f6c7f141e2a16ae855806f72fe4c6f7c2d5d0c44adda431d017080de88c1643500df6869f01a800da006d602aa22e182a24221dea4424ec0a22273a08028b57431123ff80ab03f18437b237b91bde86f85645834ec1a7c06a0035101f911a7406b10360836281bae0ddf038001a981ad606c4036801c101b1c06d606df81bf80d9c0412443f04aec0850044a04270213c1e5484464555215511e7c921a04db0245809100b071f9ca11a413fc3f3e0535afd2115dc054105bba12a009d807aa5f91a1889190e06420ba50b57431121560164c854445c30171018f60c3e43210c6a87ff0296c7e3c07aa4288bf3787ff07cc43b043ff808d23f2c03f522c99116c0a0707b5228dc1196085773d30b57431122bb80b1c05411f40a142516ee86140635231ac18f6bebe02f127f7828301414164c8aee02a0812a1f3fc17e50bf085e202f50f9e508403d4842428225808028b5747ff015600fc8beeb469d8361c1b540de6081a0522110fc091602440221c111c0428022502e1828588f2a56ed02aa91e7c85e944db02c1c163c0c6b03b0214007d7c27f703d52fad427643ff81a7406b10360836281bae0dea03800e4b04f980f2a565383cf9136c1a8215d8821f8122c048804470faf07d16beaf44e38fb400ec09efa379d062247ff027f87d2c0f6a427d2321c17cc8c6a45c7018e87d328d3e06d589f25160e049e042bb4f38663a767833243ff813ee0a5b1f5a813880f5489f67d0f0ffe04e3814040a0a0f6a5f4b07609f45a271c7d549bce45839f31831123ff80ec089fe1f4b03da909f48c870635218e87d328d3e06d5836f81bf627c94b7e8b2686b581b106c3a13b212ae0a3704658269d68f60669480bace2019340b46065b091f87ff013880f5484f9049d814441ed484ca44ab828dca1742c780b1cf8960a020506028282718164c846113af3d6e08030d3e03500351c1a9e0702037709f3044dc100516aeb3c91f32010491a74869e5c46034ec1a7c06f61c692369904141005112c042804270213c7a90b8d2448b0221c09100917069d8cef50d820d8a03720375c0b200b1f1f24015511b5686d6469f01a801bce06e906f7b36885abaf8f40bf285f84a0522e180da08b77469f017b80dd0a96216ae862242ac037b91bde86f8469f01a800d4406c40368036380dd4054442d42171017160b4a5703219040c883e254280827184ebc142509c427da08028b57431123ff81ffe04b802ed0f8150b700bbf02f00319818ce0e9f02d903fb90e629227421c01bd91bdeb472469d81a80138e06b1035d0a8b012f6884f7b45062247ff03ffc7ba83dc443a101db81f0c84810317018c00e54892b021c020980802bdea469d836a80dec38d242fc22b3c08501488420921545e96410051a7406e40209210050ab0089602140e4a8169405a942d4216300b408dc646e3a34f80d400dab06f701b442814155208028ffe07ff83a5c1ddc07ee472f224ac08702bc7585a2373d1a760d3a1c952225880c43ff81ffe3cd103fb01fe00e32074c074d03bbc0ef007c203e903f6c1cbe84381ed7a14c8124c04844358af1cc6b343ff86720338703b0214007a4a8502028203da90f5485881e9ca2099eca417e10dec8d3b03588a11424242d5d173cf6661a7606d2152f0442056781211152e92ce0d653d4842428f5d5ec841445cc043ff8119606111ec40221c1e548511043f3d738200a1bd91bdc8def469d834f80d400d3a06b581ae81b7e04124593210a0109e088702aa225ed0a8212aa1b54a8d57a63040142fca17e10bc43d650209234fd1a8cb88c03500351c52fc8702037727cc8200a2d5d1ffc04280427822580894055443f223cf974360b86051b8136474b23d4a469d8375c16ee8b8e1ea722d1878f4bdee202e8459032a23259d09c35a80d709f8a0ab004844358a35990d688d3b03500351c1a9606f606ed038180bf285f85c96044691618f4b07a6812126710b5c60854891e0802a7c813e0a1b590d400def02fca9f802fc434e91a8c8d3b06a3836a80dec06ee74f90ffe195bacf6868d832ae102306af40bc40f2a43f2217e110fc088e02f50f43d160e3d1353e404849c8b29f251aee8d471b5f040145aba18850c448ffe024221214122c04420535a28d8190e09ae079f2aec452fc84d9025f21080085006b8435ca35dd71908d3b069f0351c18d60bcb03648375c0da00daf05bba14890aa88b8e04ed014f02814ab6b45730325c19540679067f01a201a5e101759c4015c416740c57423202d1c0abc8abe43070247d0ac00afe4939065a8200a2d5d1ffe3cb3424d024d81cde081b02db039291256043804bda1ae10d7286ba46bba34ec1a7c06a006a381ac40da406d00374837bc1b5e3b3802fc25029848410051ffe3bea444f8229c08a808aa0707839b80e820744074b03a781d4e04800723224ac08703c9c4280013f81cd485904c853c551e4c21620792cf1ba1cd485904d7b06214507014080a080e6a473f239ed77e208cb030881d250b1805aa42d4a2cec0b423c7a1e40218f818ae8c06022cbb8283112b82918d4b87343802d695a50c34bd0d308c97032601a1019fe05710b010d3b035001ae00dec0dda775906225e2b01d250b1805aa42d4a2cec78b685a40643017e11bdc8def5703234f80d4006a6035d0a8304bf418895c14ad4c463524a0437b42b99e2a4b571c954f03d0c000c07030101814751a0e7b5e19a32580ca20cae034a0f114402e045a08d904641d9d8f1043fe6426608008492059b811b9104e090f42880289c09d48e764362212901a7c06b912fd0b564310a341c0d140d2e034e016c168c60c575e0d03a3d0b44054805eb0160918fe88cb051b014781cfc873c4259012f913dcae960d710897039e2147817ae0c7f42d0816a16d28b65a06f72c360275423bd0c42bbf342320ecec77f608ff459b8eff1192c0d2e1da92d18c0d04bb4c464b828a81a5433ae18af0681675f0654432b2325819360681034a01a64769aedde08b4ee560d7012fa0a040504073f239ed11960605045b3b959dee2249c0a6404844358a35991a7606a0035c01bd81a7e0dda02fcae2f1c8b43ffc71f43bc1442b010e471788438069d234fd0e440729039701cc00e0c0e47469d81a801b9e0d661d9c0396d0a000b16715d062242ac017a518eecda21ffe39111c950e3d871b23b9d039481cb81ccc0e47472da1619dd5c37e90dfc8dfe469d81a800d440dd706f7835d8722c17e61ffe3b9b5dce81c880e480e56039801c181cb6bb76022d0e2b008d89ff36711390742813b9687ff8391d7552b90744ed01411d3d42d590c42bb82460f8183877088c96032a01a281a5c338802d82315d08d88a7e059b0b3883294194472f411b276fa046c452b8ce215ae0186a0ca28ca7464b0326c1a5c06961a31861a87ff8ebf876e0ba8742820e41dd424100111de8fff1ac58eaa5720e072850040119076700e5b5d9d8ec74767c3b4c1da68ed49192c0651065701a500c348a571a31a11b90d328827064d8d0300cac23fe11de8654047fa29fc166e15da15f6ed0a11de86814683232580c980654032c023fd6710087f68190aeb4575229f8166cea36180e06021d46bb3182350235808b0ceb20b18bbda16ac86214345034b80b60860118af08ef5d860100111de8fff0328832b80d283b1f047face2008dc88271a060243d1cb6859a02c605aa832b2326dd5ec23bd0c428a4e1d88218e0761208ff432a21959192c0c9b034a01a64adc423bd7610061a434a232580ca808ff424284848477a18850c1c3aff464b019501a5c08ff45150c57834a061c84e38ea1c7516baa94477a188508c804591d682307c0c1c3aeb1d74a1448144c08ff462ba195919361a660c080c06751b08ef45ab2188575ac8c96032a019a80d140d2e047fa13840b60b463062ba272d178c059c066f29af831cc100119b609cb44e7213851054cf82758a3abc43028eae819b6069404e5a186909c2b46355168cd78477a144811fe8654432b2325819360694034caf7b9d598e985192c066a06970138468c609cb4e51061a820021810180c3aa01d5321384192c0cdb0272220a98aac3ffc1c8eba880eb30b564310a19f81a0e068a06973a9285ab2188519ac8cd7433623369192e064c064d0326c0d080698034601a0018ae85b042b8816880a902bfa16ac99d40c430fff072d21ec90a04e41e1ffe09da1d418232c723cce4074f4e41e1a7606a006d501bd81bb405f953e485f899e48e9480ec20ebe076381d680eb0875e43aca18140b0a06111d3003ab90a22045c1d30a32581a5c3463030d234a9192e066e025109ce834a0c3699fa017e50bf0b9fe469d8375c0e00e4b20d288d2a464b0325c7430866405e39dfe9d0521bd91a760d3a0358841d967e80b071d0c8e90c732c343c1ced8e7707442e8e211de8621450b0285c0a180f7e47a3a1eb9679408b60465b3cf9cc38100174560f4647b32e5bd116c06051c560e5e808d884640415a08084658e8781f360f4f4308811645ace046c452b8b5a59c442d590c428bba73bf04005cb7a1051c9cc22d87272e5be5842100616ac8cdf0345016c1184ce78216ac86510663811b10994b38844a3032ad339e16c20c4485f942fc217880bd439fe469d8e7b9160e05aa42d4a31dd9e5c100516ae86b806d5050b00aa89488441d810a0173c097b454ba135812de86d446a38d6f86eb81c004f98392c1ce539df8477acfc011b4b65b047fa194567100b460447b0ec84af04f19ccb0e76c73b4b9bf0e9139b20fd139d75cd22e7503d743df80fd80fd672ef08ef4310ae691142e050c19e50232c0c220c36491689df8200223bd10ee043c043d01c391c3e8710470f21444146ecf4a080088ef42280114408a4073a473ba39e90e7c8a370308814440c0acf3a11de8621459502cac0b2c345b59f9222d80c0a08cb030882ba90b0095a50d0339a107b583dbdcbbc232c0c22399b07ab03d6872aae2ba116c06051cbd030d9694c11b208008b564497812641dce8ecf43b321da51dac88cb045b01444146e04ee59e6342383f62ce041eb48f6f5c56022d8119611b20800ad6f1cbd011b908d8882a688f0a5719c42b5c030e4e55472de0f9b07a7a3d9911962d6f022c88da9cb303d191e3c88b603028144467c037a0027089cb846581844681608db4328a329d192c0c9b03350337c1a5c06961a318186967fe8605051b87989a240100111de84140413820a8105639444ff9881dc71583388023621190119608ff503c0f468793a3d3d1ecc8f3b426c81444099488cb16b38331d671211b21196340b1a11211b1149c0a460328a329d192c0c9b03350337c0d2ccffe16aea17c0c45040145aba373d0dd086e94375234ec1a7c06a0035101b481bae06d0036b01be00bf285f853e4a16302814529e16ae84be44bf2c384170e2dde1ffe09f71c85ab3e0698809fa0e510fff1c7e0e41c0a00391e0c44b2ae0d5e817e10908b3ea4643826b8122e2bb119fb85a882c809ae1c754b570711838bc1c6cb8f482c809ae1c764e37d1bdc8def469f01a800da006ba036b38e98507016403508894e08028b5742ac020980824854a02aa215111716084f12f734a3469d820980802841242a538d282c60e2c50b5485a9469d816780dec88f616ae855806cf836a80dec05544555217e5170c058c0a890b5743112156018d48700469d836a81bcc06f602aa217e5170c17a608028436021904128311215600db006da038002abc18d485f00ad3058c02d52167884e47fcc5d0a86514653a325819360d2e034b1fed87ffb6398200ae24d694286f6469d81ac42072889f073701d040e880e96074f03a9c102c04801c288e1ac39cce214104ce236402440e60ee08eca587b87668cc18401869d234fd1a8c8d3b03500351c0decce2a08028558044f839b80e820744074b03a781d4e081602400e1c57056e09e1b9e86ea469d81a880df0d28e0c4485a46d3536b91a51a17e11a760dcf02b405a883112d285704c06f646f721be11a760d3e035101c000e0806ea02d5216a16f9205a403a4a31a969960c6b05e70146018f6860012870b3d9b8ecb5707062b4a1437b237b91bde8d3b069f01a800e0006d0038201b581b7e382602d52df2416ae862242ac016a90b5085a40593a31a908700bce028c031ed159c055442e2054482ac0e0b51a7636b86947055806a58446859d8df240b52b6996fd936b86d2905581a50a1bd91bdc86f8469d834f80d440d3a035881af00d9206d8036d037dc0e00070506bf01b101b8c06ce03750d34c155e37d9481ca39b80e82040145aba1889113e08a7045501d101d2c0e9e0753812006fdc8a5b0281014101cfc8e7b5bf8a2cec18d485f002d2032290ad285d018570749445b37a88261099e9bf60225dbf3c1889167637c90635216902d4c18890ab005a043a4ad9680c580bce1311029ad1cf688b603028cf806f40de9a0c44b7c70635216900b529039444f839b80e820744074b03a9c0ab00e9e0240016810b1835120e8d04014311218b018d60518059f02f3816760484444f8229c11540e6e03a081d101d2c0e9e075381ce50e92b79a0535a98881cf688b603028cf806f4037a6451f839f911962d6711b504c202912267913b4093a027084e6866da19b9192c0c97032a019499e9c225c0984073c44cf2136812742dd704bba39f94a1c850103028e7b8200abdb46c34043e0200a3ffc6d12889f04538115011540e6e03a081d101d2c0e9e0753820581034048007232dbe16eba85d802ec85779174c0746439ca375d0dd88dda469d834f80d4006f606a7835b81b160702044b81cf112dc2d46073f2281c09f289ee461db47483112d2850dec8dee46f7a1be11a760d3e035001a880d780d8a03648375c0e000d6b06bf01b101b8c0704035d01bf80d9c3711039cadce40b5085a4063521460179c0897063da1308181e0c0e51a3062242ac0dc710a0c0a07073da39f91196371e1b95831a90b4085a4058d05a98310a31ac16760749445b023690ca28c96066f834b818ae8612051d04f184ab8225c39e415606df6074942d0298881cf688b6044b81cf15bea2db75bff0a0f1b84018890b5485a842d2031a90a3008976d63062242ac0dbec6cb405a04535a18b018ec0c3e444b8148913d6044e097d062256a422cedadc418891cecb68d1b4f2283c5d5836a503a32d6186dd48b1a16a4216a90b48da6e16ac862242ac01d2514f436bb5b4a2d9680dec8dee46f7a29ad1a760d3e035001b241bae0d6b036201b401b8c0dde035d01bf8150c05a04316031dc18ec2622044b830f91cf685225b5aa22d80a2209da02de0171967c004e102d8224e8151e04e456540a9e82d427dc50ab00dee469f01a9822342d5d09540b7742e8897a85aba29ad0a44b6aa461d03038326613e616ae8c7b461f22f2c184e2dde0ab00b1f02d4a15a0088c85f85b2886a6839ca26d861eed86e16760c6a4380234ec1bcc06f602b42e22831121560694685f9469d831dc0dc416820bb005d903a32c3dc39cc3ffc6c5a0722039201ca41cac072e0398039986c7607265b3d0392d136c30026c370fff0507817645b522eac17d00396d6cd68fff0242212300b548b1f0396229e9b2843ffc14d6b5fc429e029e80e588b1f02d4a16a90b4811925ae481a800bf086d602b30aa699e3065483112156014b40c7a16daa16811a760dc65a51a34f86f74100516ae862242422d7f10918051902d42169018d48700469d81ae01bcc06f602fcab53158ea8b8704bd2109891743ffc6c7035120e590622458f817600b5285aa5a50a16900dec8484469d82cf88344d834080284845ad8816a1167c36230aef0d6cc429c464a1bae931e469d817c01bcc06f65c450b5745c384a8985bb0d78358a35990d688d3b03500351c0dec0dda07032f489a8923cad1e2c89b660e3360b4d1f95de9645b4a19ac0230d90d288696464b0326c0ca80ca719bf03d690a080501078d2a3d07b7c10050ab00a6b5af6217c00b48052102fc21bd91a760d4e036c01b68155e05694214089a8200a2d5d6b9234a342fc217e51a7605f205ef035a80d700d8706f3037e85bb40c3e5ad4a279c13d604be44bd220dc12740b870255213a908ac0440020ca1939193c8c96064b819500ca4ba1608028b57437b237bd1a7606a003648375c0d7435b90e3e812f912fc9a1d02092b28c29149ea8200c169063541005112c08860443938e82f80b22c2fc416906b56b5a40ccd234ec0dec7dc65b522ed920730522430b236590d401bf21a761bda2bbc861e06ed293fc2d5426d97d1c1ff81ffc0fff07f7a26fc72fc1ff81ffe0f8e44df872a83ff03ffc0ef889bf1c9507fe07ff83839137e1c7a0ffc07421ac00f8e96d2b58884650b5bc46dc1e090a021e060d148d17464b019300ca20cab5d0b0b564310ad5cd17ec0bf70314030d90d288696464b0326c0ca80ca75d0b357143e0b5128477a18851ffe34d31a8922ca8165605960597031280e5cb564692932ae6a3134491a6f81e21692e89861aaeab7d5a8d410010ffc354a43452a61d192c0cbb033a019e00d20069416aba2a686a9a0bca1679055e82508d49d0a5425de16acb51b464b032dc1a0e053e1a9d8b55d15fc8cee460f8326c0b6086600250b51f820022d59151e05b042508d47d0cbc8cbf464b832680cf20d2b1a93a295c186e861c42bf02de811b484160abd040045ab211b911b6841602bf0157916f430da59ec04ba44bbad44c258cd258112e1e7a31ae1606692ad352192c0c9a032a03299742c232d67442d590a7c1a0745478d40d192c06540345034b80b60b4631742a329d1936069669e908ef45ab219440d2828ef140e023fd1956865643260326c1a2e069902d82d18c579a56e211deb4e714778a07011fe865446552b7ec192c0c97065d81971a7041945194cadf5064b03268196e0cbf025884ba9a4a82d5d0c44b2ae195ba17e169a8336742f302f3869a4cf6a671ed1b2087c10064f268d3f46a321a801a8e07020377217a83452345d192c064c0328832ac6710c39a1b9eb2ac0dd30a5711b704004310a3ff815ac298216d18a4790ce88cea433b214f8192c0c97064d019501a5c06790344032986710346302372a3bc0c38845a020b0bdb855f4329d19361a5a1a5c315e1bae07003ca10b574311217e50bf08bce02f3017c017bc0c6a56a48b77987b8794865dacf68d1f970f87e322b5866ce8986029f0100116ac87fe14c10a47919d48676464b832680cf20691065301571156e841605e5211b916f40a570c3904855e890caa4655a325c0c980670066b81380277416a94d3016a616ae862245df83c5d1eae8504656f1a3f66fb078459c80eb783ab21e190f0285904ccb0e1a59c807089028862183c42ce4075f4100508840917020928c382d4418890f1087dc43d421410686c9abd195bacab867d4ad3a167c017e10a40048446352245c0884cfee0804100208081002139c8cdb466f232580c980654032c0119011de88ff4220340c84030400826c84d283288331c08d8852a098d050403112cfa9357a32ae02fc21211135c0c870221014890d9286ca469d834f81b54142c034f040e4a44418144e5c100111de86215a05811b10ca286524653a3258192e0c9b032a019a819be0d2e065781a58104e340c047fa147040a2cffe166e243e14ae052419c42195119548cab464b0325c0c98069403380335c0c22061a44efa181427042f2c0b50902502b402d29097c9cf70dc906f648cb12bb83c4214087b3c11040924045867cb0a6b484e86cc8a051488821c06af4408c0a6b448b0484859b811b9121e8652464b8caf83352335d192c064c0328832ad9e9c6af495dc3339199e8c96064b819441954338808dd04d9091da50b426441844139689df49160cdb864312838282110682c60cef50b3ccf02192c0651022d08da851fb3b0833f2ced467fc90640908a798458705aa46e7a34ec1a740dd713cc339e83452345d192c064c0328832ac6710236e203a29ae14fe15da0c1c186a0c1c315e11de8464674304004477a195019ce0d07047fa1605168c04220a9308ff432a23259873c100516ae8dcf4374a1ba95ea00d3b035001a880da406d6037c086ad294c17e210dc7d764f268d3f46a321a801a8e07025b6d1ec217a188ef85078cab85b522ed913c989efc242423bd0922049266d9042c66f532ae02fc217c0e81c116466e086524653a325c1936066e034b0272d149c186a11de846e54778124414ae08ff56b831ef845788ff8f6405a883ff03ffc66b6856a056b03c991cb487e644df81100669c30f7626b07fe07ff03ffc669a87c243e321ca51e3e857004df81100669c30f71e0d04b8664704004477accf1097019101991accf4523c8674433b232581934065406530a3bc082cc3e608801e5211de8621589aabbd516560b2e047b818985b103f1a080088ef45ab2114008a20e9b03a903a3911b48ad60328a3299192c0c9a0345019d94614cc781e3e0f2b03ca0a47079342d590c42b28045dd017880bc80bc7196ca24e9989c3f3915acca7a0ffc0ffe07ff8cbbc65fa871203a083b6c0f7407c003e121f100f8c87c80394a15c00c9404a207a3a1410656eadad5915053e148f223bd0c428cea433b2325c1934067906530a3bc62848b2a0597055c83ff03ff81ffe056a056b038b81f9e07e447e383a3c1f960e5a477303e680fcc864a196e2141009443d3a656e8bae16d6ac6d83ff03ff81ffe32941957a15a815ac055a071703f3c0fc88fc7074783f2c1cb48ee607cd01f990c9432c1195ba2eb85b5a2baf58db0502028201ec91e9cb11916b1a1164118e04195953104282fca1bd91bde8d3b0350034e80d7427933413053e654b06f646f7a34ec0d400d3a06eb81ae84f2668de3d84193a11de8621594f0ca6916540b2e15aa855c85ab2188517ec0bf762d90b5656cd062183ff03ffc1c1c85700e3d08ef4310a285814340f8f07bda2b580a7c055054c1033a9192e0c9e03320349c083284c6422d0116414acb27663bc327c47bda2b595aa42d590c42b1eb193221778177c062a07e522b5864cc8cc743322332d0ccc8c96064b8326819360654032901a2419ecc30a09928a4b131f053e190f8c3a40c42b243462383f3915ac324f1925219450ca48ca7464b0325c19360661033201a5851f88a4e63df0491052b814a863de983a61ed08ef42372116864888c96032a2f4487ff2b169918a32580ca20cc7033a01a50153c8550456b0c8e10a4ca41211b6a81c0821219591936069902bf2f7b8477a19500cc20cef15b9023fd62348ffe056b0a071155c0652464b819900cf20688147e2c8142af423bd16ac8ffe05ad8c3a463ec8c96032a0198419de0d2e047fac81115ac0aae140e21949192e0c9e0332019e40d100419547e2157908b4051416750621548f2a60819d4af7b464b8306c0cc80c57428a28fc86b326af50d400d3f4f270b56433a01a50153c85c815bb2295861bc2d590c428bf605fb861a85ab21885144e31e102652132509b20bbe02602c71c330c1991192e065251df08ef45ab21885636c8479023d0c71863a085de07e522b580a7c28ef58c78aba988323f3915ac053e1477a3299193406760545854e864b31b785ab22d6816b631b7464b034b80a7c28ef46532329d19340c9b033b01a585f0e2a7a0ca2a3be62d604004477a188563508a16050d020bc128e105f4345232580ca20cc762870b564310a3ff8631c85de0315018901f948ad618cc232580cf00d0f055d22aed14f42cea080088ef432a023fd0a7c082f024882ae908dcadb80cf330e90200223bd16ac862147ff0c41917ec0bf702fe0311c1f9c8ad618b9232580ca808ff429f020bc0922046e43292325c0cf20682034402af915d62cea08008651034a0186914ae082f08dd2982186d040045ab22d6816b6315207bd83f186284053e041782a790b903155464b019501a5c104257bda12440d2c846e464d8ca7832881a50402e11ba080088ef4310a2b5862808a16050d0a47919d4867644178325c1934066406530b3bc26441001627823be080088ef58748a4790ce8867644178325819340654065330f98310a3c390f100eff478301ce01e2c0f1a056b011000a7c311d42a30a608523cad9e0bf9a19d1192c0d2e17bda306c18ae86365d4d3106188c8b67861cac45e115c2d5e51df0b5647ff0c42c0b60a982148f2a63119d48601064b819e40d10ac521ffc068a5481a32580a28ac5a080088ef45ab220bc128e05b043452345d192c064c0328832ac51de046e424888ff84db308e8477a188519540664033c8263d0a7c0a1a055f22ca847fc247d192c1966180e16fa1f8c8ad656b70651022d046e94c3ab01859f23cb859f014656f7c2d5d17360b9f0bf10b5746b50361c09d084ea45c504a8869f06c4855f81ff81ffc0fff02200127812ee8cbb432f232f9192c0c9703260195019de06790344033ec155c0ad714778100111de8ffe047fa124408dc8418022d02ae90ab885e416750ca6464d032fd4704100516ae862247ff815601d2e07f102410316c1cbc8fba55e3a373d0dd086e94375234ec1a7c06a00351034e80da40dd703530379c0dac06f813cc040f05c4485f94223217a50814041e02d881551159e2a5e080088ef45ab2bfb1157e307142040102408a00451023e023e81d360752046d21945194c8ca7464b032681936068a065f819d80d2c0976547c816c10b92be7e080088ef45ab2c06114dc0a6f029c02d7c0f720f9e07d383ebc080c05ac02d702a790ce88cea4675a19d919dc8c96064b8193019340c9b032a032dc199c06920697019900cf20d270673032981a56066004bb225dd505e304144c3813100abca81c047fa12497e1c23bd0ffc3033180f21104131408ff42488c0a011b68bda048d8231c091cc07e11de862142f20262c18aeb028047fa124808dc84580303248c8477a188509220a3e046da14b1118e091b063f02698258c23bd0990852605138236d08c823fe080088ef45ab2bfcc6004892e024c01db01dd40977465da1979197e8c96064b832680ca8066406530bd1108820a27098d0b564310abfd80880049e04bba1979192e066404c7a2ee97cd43f797cd42d590c428bbe5f350b564310a2fd817ee049e04bba622865fcbfa95c383f3a5f722fdd17f0a198119360cee17f122b590d441dc97de4100116ac89764497afbd8200223bd16ac8a6e0537814e00f720f9e03e622a7915ac06744675219d9192c0c97064d0195019ee067906530bf0811fe8441024901571121c11ba11de8491046da246c123c2b1a5d220f7b07e503f197794100111de8b5642040102408a00451074d83a3911b48ad60328a3299192c0c9a0345032fc0cec0976547c82a7d0b9416c2080088065f350a8b153f0b1a5df12f7b461ba34b90c8c0c965ecd2f1217a38bcac0a7c085a022001278153c8977465da1979192c0c970677832780cf20688068d8be1820cc17217bdc23bd16ac862157be22ca8165c055e45e382a3c2d8431fc62bc2ab97bcc188540a230de11de8b564310a3ff8151e2f4102d822f1c0b7c855e4487031bc59d4373d0dd48d3b03510375c0e0006f85e910b56465d834980d28282f147c825d90b6085ca02e482a79186c8a7a0c0d2f51469d8373c34c088c6048b82bfd0b4216a21a7440e65554373e0f48a61e42808f5e83ff03ffc1fcca6bd1cbd15de3ca10cee464d819817944a07047fc1244092423fe16ac885a022001278153c89774547832ed0cbc85b0464b0325c178e0cef064f019e41a3605be45570106515ce157a5e4e868a464b032ec10b4a38216ac853e042d01100093c0a9e44bba2a3c1976865e465fa16c1192c0c97064d02f1c1a5c06640695813290a2856e210b4ba460ab00d4b06ad0373c3508111a34bc9f5c08ed062246e7a1ba10dd48dd6469d834f80d440d47035881c001bce06f806cf0121118d4ae22428b16b996810bb6423b416aa5d762ef216de8f2683ff03ff81ffe09b61748838b81d1e0ee607cd03f3c1f8e07be03f223f2c1cb487e64495826fc0c942eae576d03aed5c3c89da5d072ea95d9f06b146b321ad11a7606a006a381bd81bf40dda07031bd483112baf41e9c851605170b8910d6286b4469d8351c1bcc06f607030b88918d485f1079d2b7d57584ba74310c17242d843ff85d6c89b617488b6603f241ff81ffc0fff079521c990ae01e5a5bf6ba1650c031aa0802843e5d5106cc46cdab3fc3674b511470cba9444ea3c9a18de1872136c2e9b513a818855c3cae1d028083d394f528c465c372e97174aa89d47cd46a0c475c89d4773434ec6c543ffc5ce42e90072d22b59739c3ff85cde227507e781f911e74ae1d16fa8b7ec5d060ebb4477aa071679c11a44d228b1b03f12633c14f40a9e45478127812ee8cbb465fa32581934068a0695aa5796f3a3b184cf8b9b95cd8a2751d1f0fff113a8e5a83ff01128089c2e26130f029ad135c0a3f170f22b585c382e2157180b8e45cb82e1d1edd062247ff0489c17de85f857112b7680bc40c5a062d831ac47862e0d572688ec07b549add163615a14f6421b911b948dcb4373234ec1a7c06a00351035681b0e069e036101ab00d50294b04e304e9831123ff80df09ac9435102cbc0b3007ee437505a88200a37991bce8d3b069f034e81aac0d5b0209220e94a34100559c01b321f8e07be090912275c412e1d0eb30b5742ac129d83d92b755470c2b59650c2d59505ea7a9465da32fd4a1c8c8b064b032680c08068a0695816c1183630de1e9c8f46456b23b0831122d2918d4a97f1b950622437b21be11a7606a2037201b38ca8423bd5bea281c047fa195119568c960326032ec1a2eb3da0ca28ca6464b032680d140cbf59ed0bcb168905f98366037980dec0a6b4517815a16aac33b9093c0c9b033009778200a20985bba8d3b06a50212821d410051a74084a08250b57431121560a9acb755467cb704200c188519768cbf464b032680d140d2e06958a37c18ae8c1e433d07fe07ff8404d0c940702439923b190d400d3f232b04300435041282c8ad47875da2b591e2428180a100505050723d4864b86528249046e83771e508311215600d9806e2037b029ad0b40863c0bf32793480f970f864b01a282d8434e91a7606f60913a7908281014107a3418855b3c2cd74323031b830e42d590c428bc702f20a479596e869a0ffc0fff16c981cc90ad8396a0ffc0570056d07e683ff03ffc1c9685700f1907fe07ff81fc90ae01cba0ffc0fff042d8a4790ce8867646772325819340c9b064f833dc0d14069206530198059ec2cee022402b190ac8854617b70ad6597908af08d91d210ca90ca7548c2326c19160c1e034b0c37832a2748461bc329d52308c9b034b15b2829f0110008b204a2046d210654354194a1b9ead510dd5045a02200127905ec21680a7c2a7a16ae85f845f7a2df963ac34ec0d440dd7038001be10064188918d49d0350be8702858d0b4082d4c216c519e8cbb465fa325819340654065328f484bf212f9129c04a6204b07004381234ec0d4006b8069f83768d0ec29ad1a761b3216ac862143ff014a4148e09ff0c8801e315a1e85bc028003b1916360fd7453d06e150ce88676464b032680d140d2e034e034ac0b608c1f030c2180818ae8bd602d10c7f85aba2dfc16fc31ee575eb272520a29ae11de885b04ff0a4790ce88676464b032680ca80ca659e7045808dd0dcf4374a1ba91a7606a003510375c0e0006fe037c1bd486e7a6888374c2d594ff804da59c928ef11ff082e020b025dd0a5411ba08008a8e05632211c108c0976429508db8535a1b111a7c366a12ee84a10b610c9703410576869d834e8917435691abc8d3b0351034e81bae0d763ff70b564310a1ff8523c86744675219d9192c0c97064d034b80d220d2b062ba2f2916f492321ab48d5e469d81a881bae0d760b87825f9097c894a04a5a90b965c8a4a90a7caa1a0c428c4652c90674464b01a281a5c283e0b610d5a4357234ec0d400dd706f785c3c5f742a2c319e053e1537279419d50b574311219000b9c2f9a129e096716ef049e148f27b004bbc20982234181830e41ff81ffc0f8e03f903f981fec0fef56480b24858ecaf32113c2c2e57e50ada0d1f8af310a980c2e58152aaa0ded2c774200a18891ffc0c6707f7215c00c941227437b237bd1a7606a0069d01ac40d740484425e2213cd2245c3d583eaf060c448558031e05e987ff038bc0e328e3702b805c3d585c2c0a57832be342a6022796334aee4200cb191185cb17a1ffc0f8603f70aa0d583e1a3f5783062243ff0b0d058842c4742ee0319c0ef407c403ea03f7c1fec9f5d03250489d0ec486f64280034ec1a7406b1081c8a4707e5c1ff858142c2e0b8781fc95f94375d1bb486ee560f834ec0d400d470366035980e040d460809898782072af060ffc0fe6552aa19281baea10b578f040145aba1ff8583e0b774b8782e6c1f1c04bc435c234ec1a7406b102422110946cc10051bae8dda4377234ec0d400d470366035980e040d460809811284c3c40de1bae8dda469d81a801b9e07020809907983ff0b0051a760d3a03588375c54aa170f07c7103985aba1ae00d980dcf0378012f117360b7745db21bb90c941abd06a389878578e68ea0ffc2bc1152a85c3c1dee07c607c701f580ff407e64fae82b595334331d2252134a183e30de0802abb555dc0af1057988dd746ed21bb91a7606a006a381ae00d980dcf06b301c081a8c04bc48098213c4c3c2bc7206f06010c390b5743ff02ddd2e1e0baa1f7f06224597816602d441ff81fec85da1f7d040146eba1bb11a760d3e035c0353c0978884f113707fe02b802b787dfc1ff81ffc0fef42ed0fbb8200a11094884100516ae862247ff0156012742a9045df8178855fa8beb02ed05c3d17d40dd7437621bb91a760d3e06a3821f81076099b04470352c1ab40d6a03660367c1b9e0de6037b01b281b940d4602092951809548446530f017a508400896022501458525a0482048b818b014d68522451b02768564c2b4015b80aca47ddc331c0d2804ca45270c378345029fd580c3ff856d88b0702d528cb959bab68832e0333c0960269e1ffc2b2f45ab2188515ac2b5415ad8ad2917ec0bf70763aa6080a0030da11de8621459502cb81d7c8abb55a606798477a1885142c0a1a078fa1d6909928664464b833a948f4acc50a8c154807ff02d280b50076043f52140014f4681e16ac862145dd82ef81e568f3f426c82699285a263e1ffc07d243e624c7915ac05a1563d0ffe15970aca43f242b581ffc2b28428001d8116944c7a2a90297d5627040045ab224bc09300ecf43b3213643b48263e08008b564537029bc0a700a9b487f8ac6848f88ff833c0343c16742afa0ebc8eaf4757229e809b22b01434523459192c0c97033a019e00cb80ccf054da2ae909600561134f0b5642d82a95d180e9fea0ffc0ffe07fd03bdc0f8c0f8e03eb01fc81fcc07fa07f7aaa5c55500fbf43ff0aa84555607e6456b018890ffc055806170ab451a760d5a06e781bc01bcc0bb645e7a17a1171c062c063b812900f5884fe03ff0a8e81d8ca94e14a928cfc5a7c2d5d0c4487fe02ac034e81b1406e406eb82ddd171c05cc155a81eb109fc2aad07632a57d529c0d5b4357234f80d400de7037482f3d0c580c7705a50b4f83ff01560094805e846f3a34f81ab6295f54cd07fe151d07ac9554a34ecccd4156155142d5d0ab00baa05bba375d1a760de655230b5743ff02c1c161c0fbf456f02ea816ee8dd75085907982ac0404d0c92070045e7a34ec6f34266c2f44a8751a760d3a035881b901bae070008098a95454feaa0e183c042c148e855083ff03ff81fdc170f1fdf040145aba1ff854a484a602092225854c80ef703e303e380fac07f203fd03fd80fcc8b7745d503efd15ac2a68458b8a8b876341ff8545c0ec64280297d85aba18892e1e857002f00319c18be0bef437c248680d4406ea05a505a885ab2a6242d841ff80fe2170f1fcd0b5743ff0a8b02e1e0b7747fd03bdc0f8c0f8e03eb01fc81fcc07fa03d622e3817540fbf427f02c380ffc2a2e07632a8e820721f9a16ac8621456b0a608530e05b043020187119160646062baa61869742278db4c193034c4100516ae862243ff0178018cc0c6707fb215c017de8dee469f035ac107612bb095507fe07ff035681ad40d87036601b781b9e06f0037b01be41c0e2a0847fb23fb90c940570244f040142ac020ec0998111a0ffc0ffe14a283fe81dee07c607c701f580fe40fe603fd03fbd52f6a9f107dfaa785160e07fe058b816241d8ca92e1faf08bb11dd0b57431122b7817540b77448b0245c0dd88dda4d1f834f80d400dca03810404c32a016a20a980b574310a1ff8185c0bb645c702e5c173429b44294813f813f4050003d623db91d8c84a4045d8145836c48796423a223b90ad40ada02d302c6c0fcc8a6b47eba2a2c13cc0a7a054da13a90cec8600060b2326833460c6b06958315d0c1c18620ffc29ad076326d8915b407e654a713968200a18890ffc055802348a5f052fa856a056b01f99122c0887048b8225809548412434f234fd1a7c06a006db035980db2070205578404c0ad28a6b483b2191018d48b2743050c7b830e219194c24331c26547eec180ea6120d148c96033a291e8310a668d246c34ad19340676523d0d3e0e03290f080318cf523d083b0803040145aba1ff8090886b246b3234f80d400d8b069f8376816ee8baa02e603efd161c2963076321400205287fe044b0a4703f34a47548f41ff836c48ada03f3210050ffc295254a7213f813f407ac47b7212980824884e0d1ca273c23a4100511dc8476441f25d583ff02c6c3d623f5e08028412444da20f8147e046808e9062247ff017502e1e86ec46ed21bb91a7c06a006a3837ac1acc070206a30404c4c3c292f024222cbc0b3007ee42b805a882412929822f08ee8200a1298117654b2434ca47a0802883b048b0104914d6a91f43112321c2072044a17cd089e17df042c476328e90c430a8b029f1a0786532326833b418850ca28ca7464b0326c0d140d2e034b28e28427810491136869e469f0d4f8200a2d5d1a740dd70209225ac5bbc44ac6cdc14a826541a291a2e8c9603260331c198c044002652132509b21302136c093e12ef0ffe03d5227ed475c23bd10b628ef047fa231d3cac1248d08415c42c0c23b908bc12121ffc28c90f550674433b232581934068a0697034ac51be315e136c049e12ef0b564323030dd0c3886102da726654ced044a082506a01acd062243222147869d8dd786ed01bf82bbc18820952267a08c423ba09b4095712ed093f029f0419858b876082908c6a87ff0a0f40ec0a8ba4c67a83383230301830e41541153e8a7b02a305b08200a12200884267d08e928b2514d06ee5421a351c085c0d460d411f3182389f3187ff09fd9110e0f2a5417a179019768cbf464b032681a5c0d2b2b71286d4200a3ff80ab0109c469d8352c0d7c0d8f037b042c50d400d3f06c301b181bb404e21431012110d648d67435a234f80d440d4706f5835ec1c0c230d420501128109e08960223213080fc8a87f481e0a1e47ddc2d5d0c449b8302fca8c68179c85ea16ae862247ff02e5c16ee8be651e908c690c800c8707b52297c4f7c42711a7606f60858a1a801a7e0d8603630376809c4285e4809a12111c0c8d470d69040145aba3ff80bf08bef481e0178816fc0fbb45bba2e38173605cc142403ca9507e8896042701f9147a40f6a450304f984db024ed3f6c2f5c2d8410051a746912080286ee46a383518d2244060200c306c62bca0b5115e0492023721945194c8c96064d01a28197ea0a61ffc056a056f88ec47ddc26d8127625de50142805505306a0069f841285ab2a098503216c209400977452b0292c0c08061c46952325c0cdc0459139d0491023208db82e48c37849f8116412ee84ba42950292c12b6046e4328a1949192c0c970335019b809c2139219768cbf464b0326808b29eba0d148d17464b019300ca20cab080ba124408b211ba09b4095a12ed05be46952325c68dc14453f743ff810fc0887079521444136c093b0edc0977849d84ca84bba2d591976865e464b0325c0d140d1b02d82181014f616fa16aea7ce0bf3040145aba36a91b568daf469d834f81a8e0d4e0380035ac1aee27cc0f280221c0884089b4427825ed170e12aa0c44a1e202f88c6a89fd0b578200a375d0ddc8d3b06a3836a81a8c0aaa422122528200a1764141e279002fc217e5088404124427812f90d708d76469d81a881bae070006ff16fd832a03298202e849108dd279a473d06214288826d812760977465da1979192c0c970335034b80cdc04e1062ba30184e542128200c1068200c100510be04340825049111b70c970cdd0401442f0219c209434e91a7e8d46469d81a801a8e0dfa038101bb8dea4245c1ffc2772469d834e8232a1f5d03c529df11bde86a047e7277a37a3091614d70a060200a21f8110e04420209222380894799e16ae862247ff035680d980d9f06dd037980dec0e07139f87d7410fc0887024402458111c078a4795223b911d4851104db024ec14b60a060d4126b6c3cce869e469fa3519133e0d3e03500351c43e406c006bd01bb8097284c104ab026bd0be20bdf063522ddd43c48b7f05e58c7b8477a18850c448ffe042b021b810de086608caa1e294a8c0d3f46a321a801a8e0702037709bd84dba0a6b537f828d818d48c6b11e583ca90a2209b6049d825dd1976865e465f232fd192c0c970326032680ca8066a066f81a281a5c066e0673034ac202e8c574645814b1123427040270813911394845603000181415f41faa16ac8c1e0278a186512b6607e16ae862242ac018b0190e05f845f7a2df8110e17a608008621431123ff80a2005190517831a91e54863e04db024ec12ee8cbb432f23258192e0d2e0332019b818ae8c0602f202739082c132a11de862147ff028181ed4887e044383ca90a2209b6049d825dd1976865e50f923258192e099f051b8255c0ca80cdf0697019903cce901742652246c0bc804f1460f0c5783260d37935ba3a781f1407f01332a67c92cc06228200a99c44d2288a7022a022a8120c0907074f820681cfc8a060475a35690d5c8d3b0350035381b14070006cd81ba41bde05a942d529a600c4484f84535a190418f431aa0c448644051f831a911368c7702b40bef8200a18894cca267b133e2286c0a1c0f5e4503029ad0d988d9b469d81a801a7406ae08ca823b908ec883a0467841282272676831122cbc0f6885aa4503264e8fae890284c8a8a06028422e784ed099ad0e880f7607cf899953334987c4c84266503d481e90185c972e0c4485580282899380b5285aa42cc099190902062e130f21b311b348d9b469d834f80d400d3a06e301ab8232a05a0423008ee8200a373d0dd28d3b0350034e80d5c11954c37240a11ca84654371812120802862244538115011540906048383a7c1cf685050475a35691ab686ae469d834f80d4006e4038001b101bce0d9b0374837bc0b5285aa5311031a90c8805a40535a28acf644188918f40c7609d509c74c310622450d81438535c23b908ec883a4bab04014311230b84ba88b2f02cc016640c680e9703f88120818b605aa46e7a1ba10dd286ea469d834f80d4006a2069d035580d780dd7035301aa81afc06c80368036ec0df406ae036b01be0232a25da12f6097bd08140468416d04014209211889f7c10054bcc903c0947a2aa9083c894a0802855812eda20e80824a5460223211280af284c2118d0c179190a5418200a297c0a348476444302138209497451cdc0eda4b9725a612e30972d1f160f074437204d92050971d10dc086f4a151f5d4a190401445381150120c0e9f040d012000e728a0e0437063f811dc8d5a46ada1ab91abc8d3b069f01a800d440d4e06eb81c000d900d9b06bb05c3c37061e500535a12f91354226e08028622425c094244af62590445381150120c0746474f821bc421e08ea46ad21ab91a7606a0038001ba41bde118f0b53258c1286a4278244e895208028622450d814380e2207c907bd28f504736233e0535a1b311b368d3b0350034e80d5c6b320802862242a6095a91436050e03a108f5014d686cc46cda34ec0d400d3a03570465435b811da4a6ea56711e9a50c8200a2d5d0c4488a7045583a581d3e0ea7040b095051676254d469d81c0018d4a54e02d4a1ba10dd48d3e035101b401b7606fa037c2548842d254385aba367c1b7406f6037c8951849642bde16ae85580a028a8782d208f34747c2d5d0ab005aa4374234f80da00dbb057b215e90b882a1e080286225286a229c08a80e96074f83a9c0e92860502c4829e845e0859a059b016a91b9e86e84374a1ba91a760d3e035001a881bae0700038281c100d5c06f80475a296c14be250e1103039d947960c6a5245a16903e223a3e492618864a14048451ea1b8c821723ce824001204090a23e302d4a16a909180b3e02cf093f9237c1a808c9415300c44a4f8490d01910244e4a0e1ffe240a0391039580e5c0731073301c18499285a11268093a50b34059e11ea8e5b8310a18891ffe05aa46e7a1ba10dd48d3b069f01a881bae07000353036ec0e0806f80635231ac4796072652688396d0c0a05894929045e49590fff02d203969161c06110c6b82a2d18443ffc0b528dcf437421ba91a760d3e0351036dc1bae0700038281a980da00dbb037d01c100df024a0072da167808bc24ac4963231c182f0b5742b904e09462c85c415ed040145aba18890ab023cb0445a107815f4863a030482fbd478a17e60c42862247ff818140b1222f042cd02cd849160c6a51e581c99440c8cbb465fa325819340d2e06958315d1916187216ac8b574310a18f818ae8d2e434c232580c980694068b830d9183406100645216c10bdc05bc16ef247547ff81ca547fe1ef248de8b070473811c40b200fbe3e630b5747ff890280e44072e03988399c0e0c072c520c8907048ac05a946e7a1ba50dd48d3b035001a881bae06d6037c040f00bf093fa0bf3062242d0891140b548dcf4375234ec0d440dd706f501c000df0103c02fc27940190c225118d50fff02cd012280b3c0e5b4302818440b0a1ff30c6b890bd4854908b4374a34ec08cc06a006eb816090dac103c05450aaa9215234ec1bae109b429e22ee82ac035681b3e0daa0475223180c2218d702c122a2815548aa742eb020982a2410050862086b08250622469d234fd1a8c8d3b03500351c1b9e06f60377016a50b54903c08c9232182fc48f8d1fe41ff81ffe0ef703e301f580fe4073247b728fc81f7e886f02c808fe0122e16aa15548aa742e0054486e7a1ba51a7606a0069d01ab91ee421680ffc23e4458382c6c1fae86110c6788bc10c0a0a7a061b21541156c7a6e47b48dcf4374a34ec0d400d3a0357046543504048811d507fe02d5216680b3c0fd742c4a2f091e8a39491ca9195856b23b891cd810051094044e47450ad6058723b885aba2f3818f68bef42fca2dfc172e2dde1516688e0a2209b6049d825dd1976865e464b0325c0cc206640260098e91d821918180c061c4695a32680cec053e0aa10b564310a86a5183c0610062ba34b90d308c960326019d01a2e0550453d85b08200a8e751a760d3a020d041286a50209821d410051ffe086f0218821ac0e544e3a43ca34fe0c4487fe07ff03ffc45ce850a038883b681eec07c107c323e281f160f8e43e481f280c5c0630039523c1d0f488f5e517608c8d467c040151ada237c416ca36b1189016a93ad68d3b06d501b880dec12065121a22fc36d040f208028ace02b408d851a760d3a06eb810492078083f43cf0daa06e781bd8154e85aa4577942c82ac08d0d469aa340469d836a80dc40dcf02d4a16a9159c05a04a0aa1508553c82d911d4856806ad21ab91a7606a006eb837bc207817e2462405a9519fa30d86ab04688882069e85ab22238112c044a043f01ef90f3484da04ab828dc127e04b9465da1979192c0c970330833380d14066404d3a13410bd8097f42d821444178e132a1ef4a30f4619040145aba8c59083c0af742e102dfc2fcc2d5d0bcc05f942e0899e8200a1560182e16fe15ef0dcf469d834e9186c2098a0ac842c69d448b8200c2c38319e2188118287be82c128a0908cc86ee08028826049f814f810b40897044b01e69082484da04ab834e909728d3b032f23568192e08ea464f021f808ac10660c0a0a7a103b811702bb42c1c0b200b1b07bd27a247bfc1ff845c89b641fed07fe07ff03ffc45420ffa03a801f180fac07f203fd03fbd0e64878c47b721eb145948b0702c802c6c1f7e8fd7453d018440c0a0c36443f1e9b8200a88080c22214602d4a16a90b428afa080286b1510a234ec1b54505a080287fe02ac012110d628d66469d81a801a9606a906ad034fc11d4888e041d0111908c484124f998261815cc0aef044b010a00fcc978310e62873415168a0a16ae862247ff03ffc44be8bfb05ff02d9816d40c5a062f01fe51ccea27742c8089c00802848449f721ac50d648d66469d834f80d400d5a06e5034fc11d48b4a441d19838c6b82bf90ae2867e467fa32580c980694034c030d9180c56e244e81212161c18cf431106b1469d81bc0176e823608028558046f812110d628d66469d81a801b7406e206e7834fc0b54884e02d021049083c2bde1ffc0fff110b01c900e520e5603970397d0e6022541117072c82c804275123410a020942d5d0c4485f842fca878818ee0be642d522e780dd2936915550dcf037b088f42d4c18890ab005f94555a31dc15de16820c4484844359235990d688d3e03500351c1b940dda0703040f00bf09e50204d083f08252203031123ffc161c18cf0f4c086201cb484844358a1ad11a760d470354835681b9e0e060475216a50b5485a4063522cec104c118a0802a20243d904014358a35991a7606a006d5034fc1556841e08250ad60587014f810b418cf0aa109b6049d821684bbc1005090886b2469f0355c9efc2d590c428bf605fb82fe81e5c87ec4288824ec0b1209ca4e510c36865da1979192c0c9703308199094248719160e21de07ff02c390c14421c2fc437690d4042c611fe9ec219770b5742fc217e517be5aee0802855810482843c090886b1469d8352c1ab408ea4447020e8088c9f3304c308734161c1e1a161c077003d8a38ac0f7807de108c87a6820022d591ffc219d4497024bc09300eef476523b59213a86e60c0a0a7a4101040146ad08235421e088e03b8281c5163608ea441d07ccc1d9e84da051b97f7881e0aaa864b8c9e90d3014f810b415420c428674433b2325819340d2e06958315d191630de1ffc215d03fb01f080fa40fdb03c521ea9430698cf10c401f91090886b146b3234ec0d4006f6069f8223810fc861e0a7c6e1608028897044b04060f33c3ff81f76848450bc23599207886a01bb50bce02f3031a90bdc2dde08028b57424221ac50d648d66435a234ec1a7c06a006a38367c1b5406de037b036981bb40e0602fc2794028569efa0a1606f5d0aa8840a05cf0a978200a82414214210f03d8a1e991c560e8b03ee01ef00fc007de03c3218443ec4852e0d400d3f044b122e87db284c0428a8b1b02d4a42746e7c3edd0c0a0c36434a232581a5c069c084e818851b9e06f60993816a117de920642f5031ac18ae8c8b02d1028e863fc1684213c2128458d83edd0c0a18b4053fa0808200a2238090886b14359234ec1a7c0d5a06f30372811d49ec8441d026183e66079c426d0255c146e093f025ca32ed192c06610667178b82c8040f11bae9096469d8dcf8200a23bd0c42862242a608244415804844358a35990d688d3b03500351c1ab40dcf037b081c51a7e0e06058d821f80b5288ea42d52168408ac08bf02cd02cec08249f33063522258190c0bef42f1082e8419820d210642285c0a180e7f023c823d81e0c87ae47bda1e6524cc861104ab832a913bc8c970ce1040045ab229b814de07cc456b17f38477a1885165c20931f8d18cf029f08310370a3c3a0a7c085a0dc28823d1e74893f026d0106512ee9c7e193d04004477a21ec41261c5a080285a946e7a1ba51a7606a0069d01ab80824883a11d50b564310a17781fac8b1b0242210050d628d66469d81a801ab40dcf037b034fc11d485a942d5220e80b42059a059d81049112c0fca456b02a2c856c2b99038c4275046c3d283e223d3a0c4486f602fc217e5264e8c8602b401211169486b2469f0dca854ba2e782fc4100111de9ff3103b881e011fe845004530aeb859ba04f8340a1a09192c0c970697034a8ff6c100116ac8fff1029a24b8125e0499076d03b9d1df607244fae83b293eb609ff03b4a7d910c0a0a06076b21844186c8694469523258192e0cdf033702779148c272a3ff4204d40890c8b34bf1f5b3ec90605045b857683112286c0a1c07ca0783a283814d686cc4d608d9b8200a3ffc40660f0603c401e101e2c0e4b478d83c3d14f41f5b0fb2227dc319e1b850fb10f0e87ff82838404687c803ec01fd01fee0e6747ed229e8332c0fcf4dc2a633d09fc19611eb70fff0fae81ca41cac072e03980396d14f4200b0c6786e14402c396a14ae30de21388d3b037b012111acc86b443500351c1bb40e060b879e5087ff827e840061ca20d628d66469d81a800d707ff621388d3b035c012111acc86a0069f837682e1e6876097009ff029f03ffc3f72072a04131fd7832a21959192c0c9b034a01a643f7656e20802862242ac042711a7606cc03710373c14d684844359235991a7c06a00365034fc0824844c0291218b00b486d8e0ab01fbc11150b564fe5a1a511a548c96064b81a28193c05b04250841985ab218852b641fbb062ba76800d3084194326012841a2e16c20d9806e206e786dfc535c42746a5c19180c04187208028622443f07e6d0a140a1b028703dd80f820f8a07bfa633c370a07be444b07e800f4885050535a1b311b368d3b0350034e80d5c66320c0a1e9b030e219183b40768e3f0c1f5b0fcb23e6d3ee03d2a08029f8d4fb803df80fd00fd60c6786e143ec41f8a08028f4703d403d58319e1b850fb10f4e85aba18890f9007d803fa03fdc16cc0b6a062d0633c370a0fcf424221ac51a760dcf037801bd8240c0bb702d4215a02fc47d8c3ec88a060fb523d7d0c227a7a3d3c861103d703d9c1ed61f110f651f3a08030401444b012111acc86a0069f922e85071b6988cb0d5a8200a18890ab00505024226b24332c06b1435921ad11a760d3e06a38352c1ab406cc03710373c1b940e06023a220e8088c8a2b0535a7cfd0c58064436c70622463522d28179c15a10bf304844358a34ec0d520d5a023a220e82314100508944e3a090204850ebca27dc140c050505070142014cc08e60ecd07a61110e1e7b0447021f80884091707ff07c413dee076907a503d1c0f500f5603d523d391636059007a7a7ac43d34633cdc2c23bd1ffc0e1a039c03c180f100eca03c203c580f148f0e458d816401e1e8786456b02a2c14f41efb047fa45b032a42d18c4c43ff816360b1e1f77040145aba18891ffc1ec14225010491a74869e4350a35191a760d3e03510351c1b3e0daa06dd01b781b9e0de6037b01be41b9406dc0377015c83d9005a803fb01fe01dde07c203e903f6c0fc89bd74c6782c781f769b854db6014f00bf2857c42e1018e860bc2d5d0c44855805a5218b0190c4a76192c19523c447afa0cc08c9b19dd08ef47ff07919163605900ef907ac00f5c0f5f07b381ec50f648f664c679b86830887a910c0a0c364695a3268197e1e9e03c921e71136c093b3af507e247dba3df80fd00f9b03f61b78853d01814186c8d2a464b83278ed1c3ff81ffe07240394839580e5c0e5f439801ca11c9e8e4b458d816401cb6872c453d018140c2218cf061b234a9192e0c9e0341021683b46845c02a822ad82bb41005110e0896044b868fc111c087e02210245c08248d3a469fa34ec0d400daa036f0373c0dec07020f111e5587ff03ca91e7c8f6a4288826d812760a3704ab812e51976865e464b0325c199c066404d3a462826543ff83c668b1b03c5279283d542d5d0c4485f942fc22f780be05af211de8ffe0f19a2c6c0e32074c03e103f6c1e548f3e47b5226d812760a3703088255c09728cbb464b0195019be08ff423304f18a16078b920780554456785f885aba18890b2485a842d2015a018d48bef46358178817961d093c29040045ab224b8125e0498076521da51dac87664767a26d80a220a370ed204c685ab277f41e340f0f43c203c581dfe878143c121e010c0a0511030881364186c8694469523258192e068a0332016c1128c132a3b949df607a381ea01eac0f4f453d1dcb8ef2077c826541dd63b970b564310a2ef81fac8f6b4795a3cfd0c0a061104ab826d8146e0c36489504d08477a1885142c0a17028601e650f5c8f1f426d0184412ae093b0265258f84ef41fa10c0a08ef4310a2ca80b2c0b2e02ba215791a0c864c0cf51da03b8507b143c921e710f4c895704db01444127676e63b6c0f27479da3d991e9e89b6024f0255c0a2204b94265272f432f476d13b463d6a3b460e7a03c723d190f3089b6024f0184412ae0a37025ca32ed192c066a066f813804ef450b426842168127e045c0833064e464f23258192e0d2e069515b887ff03ffc1df607c803ec01fd01fee07f94733a1ee11eb68f1b458d81640110e0fda43f0a3cbd14f406050308826d8127618cf061b26e141a568fcf464d0225c197e07a244ab84b9831123ffc38228b1b02c8816400c941d6a462f0399d332c1a604e09a34ec0dc82d2a08028b5747ff8156038f49996039201ca41cac072c439701cc01ccc0e5b453d074a8382e8d3b069d035380d820d8a036481b480db006da06fb81c000e0a0aaf0ea2217c00ad28428044d22a590a4205d0191504014311231a90a320b3e02d421ba51bac86a006a381ab81b3c04744535a22e8117604124271074c0085015a6080285f205ef014891854084f09f30b4b02d2074813824375e151e0c1f05cb230d91a3c8c960d290b57431123ffc39021d030725a27fc3a108d3b0380031a90a321cf60535a366d0d4006ae023a215a00bf08bef45bf072f1171c2dde1ab406cc023a2122439ec518216ae86224b87817e50bf08bde05bba2f2c170e0c6a44bf21c011a761ae208028b57431123ffc1c9689ff0e57072dc18d49ce045ef02ddd179605f945bf831ed1c0e8704469d834f81a740d5b3961040145aba18891ffe05f845f7a178816fc0bce031d02ddd0e4c8b8e04db072f008e88d5a46ada34ec1a7c0d3a06a701b100824889a443f020ec147e04ec03942393d0c2206050288824ecc1ec325c33243ffc08ac08bb0727a1814e55c10050e008702469d81a801ab40d3f023a222e82094100508141c1239430fff063582f380e4c8511049d8668c139c95b84c1d066e85aba18890ab006c106c501b240e000c6a4e46811d11ab68d3e035301c1011168bce02fca2fbd18f68bde20990b57445d813880ad005f845f7a2df816ee8b9b02e6013e40898148a1bde86a0035718f0864b865e8b87812f9343a660a0c449c690e2ea1bd91bde86f8469d81a800d4406e4035701b380dd40474424505181329e16a20c448dd74376234ec1a7c0d5a03660705d1b94047445a521910a3041889388a9a604244024581a760474437201ab9169486a003220366c535c3ffc0e480729072b01cb10e5c073007330396d1cb49b7b1c97062247ff8704c0e480729072b01cb10e5c073007330396d1cb48ad60545829e82dc40e4b4b87817e1382e8d3b069d01b24384a0474435721a801b3606e902d42464909185ae60c44848a02d421ba51bac86a006a381ae81b3c04be4d0e8518113560c870a450d5a06e7811d1091416a22b1a8d3b34c1062247ff03ffc0fec07f803fc83bbc0f8407d207ed8397d36d21ac90ccb0698134a8078a422101220122c091703f2234ec08e88db703800356d0d5c8d5e46afa1ac120260d3e035001a881a8e06a40368036ec1b360dae06ff81b8414d685720dea06f5d163c0fbb456b02a2c36d816e242fca17e10a780c870a92057c8a0501649207852222bbc05f94b7e85f889c506e3009089ba802fca17e10c448ffe02ac06e40332c044202440245808ec9a6043f2250ac1ab686ae469d83eed1a7c06a006db81c0015ac0a8b0368036ec1b3605720535a321c18d48b0e05e5818e82dc48a87057b932a87ff040f01f7689ff05870633c372004764d302356d1a760d3e069d036dc1b760572081c81220122e07e44dc2a14f014f4057a0fd51a824244034e9330823ba080286b1469d8356808ec884e35a70a7a056b02a2c54dc2d5d0c4485f94dba85f88311215600b529b650b510a8b053d02b58b7142b581516053e2dc5063c0635214690bdc05e616ef05180267031a9190c2fbe15ac0a8b098196e2825c1b628377210491a8e351a18f44c7e213c489e0b4016a208029ac90d9c0695036829b53469d81aa41ab41a600ca7011d108ec883a058d846283ff01ac40e0010130d2f22c1c0b201b43077b81f580fe40ff607dfa665835868a8b0fcd12270ccb1a5b83ff03ff81fdc0fef4d5e8121134c08d3b0c809a3785aba1ff81ffc1adb080986c801fdc0fef4d5e8121135048d3a46a3234ec1a8e06b8037705c3c12fc84be42fca17e1170e0b9f16ef07fe0d6583fe81dee07c603eb01fc80ff40ff60d700121108028b5645aba18850c4487fe02ac06a09109c1ad742210221c122c0917069d22c1c163605900a0aa1e591a761a4347eba3efd0d7006cc06f30381c35728a7a0535a2a3c0a4009ea0635212f118d6093a02e0817a018f686000cd18315d1916060e030c21a511a548c96064b81a281a36667208028d664350034fc109c48ba1c0c9a7d06a381ad024246b4c090897684d3e90138200a1ac51acc8d3b0350035681a7e198b11dd064a09139a4e837b263f91a760d3a035886a08242469e1349c6ae61a7606a006eb81ae8d1bc3599341e86a006ed170f8200a2d5d0c4487fe03fd06a290d6286b246b321ad1341e8d3b069f01a801a8e0d5a035c0361c1b1e06cc06e781bc01aae0d3f070306a082026084e0209211a11076083a0443012f111dc84f404f502e6c0b220a6b45db22dfc346889d602d08146918f416a209089a7d080986a051a760d3a350508ee424505aa8d3c840186e78245c0b5085a134690401438121a801a7e084e348907fe0c7f0665832c21a540d2d81f180ff407ac43f322b5834cc047646ad234ec0d62070008099a5e83ff02c6c1fae84fe053d0633c54dc3568c784191862bc11d90d5c86a02ef9064a0b87864f8318805f94993a34ecb3c4375d1bb48d3b0350035681acc63c60802884e0d21a5c3d1bb486ee43500351c1acc0d46206f044208251a0f0c9f01211088450561bb486ee43500351c1acc0d46207308cf025a04f98b87812f9205825fa0ffc0ffe07fd03fec0e3c075003a881df00f8c0f8e07d701fc81fcc0ff607f7a1e310a7c6852319e2a7e1a7606a0069d0375c0d74040145aba12f912fc896a025a02ddd129e104a119666060ffc1a05076321400d03c22b823741ac51acc8d3b035001ae01a7e04be481a897e8c67810b054f4100516ac8b574310a1ff8141c197f456b01f99332c88c60cc083db9327c88cf0ce7012110d628d66435a234ec0d400d47035c0361c1b1e06cc069f837681c0c04124809820e8110c083b025e213d013d40b9b0535a2ddd0b780b7f04eb01eb10a3484fe0635864810c1c0c1f062ba16c10d30864c1a2f040145aba18850c4487fe02ac066691a7606b80366037981c0e091602210221c122e041243cb234fd1a8c86a006a381c080ddc10130535a27a80a4004bc4635224e80b820c6b05bba17a0171c0c7b43000668c18ae8c8b03070569c30c42d591a5c8698464b019301a340d1702d822f1c2df434e80d6240e6097c842908d10401444b06628090886b146b3234ec0d400d5a069f811d11074104a0802844202440104908e88d3a469d8d5a844b041284b3052284fd01844c9042d590c4287fe054da19d119d498cf464b0325c0a520a4a027f019f81a0e068a0697034d80f58996144630160915fe860e060f830bc0ae28c5742d822cd8178c18e60c44994e469d834e80d6206e403800121120260516045d811d10d5c86a006cd840e42b1a8a6b43220b4a8200a15601a960d5a035c011d10910083a0242211191acc84a40350012f11a7e084f082519390c892647d1a760b1b272b04014467864c91a760d3a0358903784b50b778200a15601a9606b80366025f9097c883b0812a40d513d4094b069fa11190d40091603810404c535c635c2c14100532248d3b0354835680d70047444bf212f90910083a023122538812c1ac4206c64220ffc190c426f026fc3c641ff81ffe073244df0e4b8200a34e80d6204124242212d0097c8d76435103578c78410051bde86a00357011d1114e043e037b237bd1a7606a0035881ab80908848808e904014311217e50bf08c8605a5244140dc88dca4373231a91a760d3e0351018f01ab406cc035901aa014d6848444d70122029fc226e1a0e8684464b0325c0d280d2f0adc2191861bc2d590c428674433b232581934068a0697034ac2b708c472daf062242fca17e1190c0b4a488281b911b9c8c6a469d8351c0c7806cc06cb829ad135c148a13ee0a060282828380a100a5b0bf3860e5163605900c4422b581516189c0c51062611dac98951dcf0b564310a2ee817760fd6453d16b5820022d5914dc154d1ebf189203c123c3d0c220466053d154b829f02d590c4296e2454da2fd817ee0676461b23268695c1dc40f6287a643c323edd08cc051c03088181416ae862242ac021f830948d3b037803798111c1864024221ac91a7c06c006e502d290c580c8605f7a17e116fc0bb742f4a2e6c130c099704d797ef8200a1889110e044203c9224ec136c184e44ab0255c0f38844a020921a791a7e8d3e035001b001b940d7a05a521304c11c13c519be8c96065d84b9831121ac40dc8048445a52221c190c079245f7a1444127609b602f101329186c8664464b8d2a8200a2d5d0c44888e043f05f0030368936049b8206c0b6c0a970c0f01dc52f069822469d835381afe06e4044da2d29190c26be1b9e142c4be51076830205b0856b02a2c0a7c5b4a16ae862242ac050ac2f1404844358a1ac91acc8d3b069f01a801b9e0de60360037281bb405aa45a5216680c580c8605f7a17e10bc40b7e02f4a2ddd130c099705cd826bc2fde8ad60545814f8bf9c134109728cce464b0cbb855f22a6d0cf28c9719d5077003ef01ec50f0c879c4308811980a385e52160e088e0be005f7c28560b0e03b801f78bdd4100516ae881b02db02a5c161c058503b8a1dd12f0697ca0242241d909100dcf4374a34ec0d400d560357011a047541ac50d648d3b069f035681b9e0d5702d5211a015de23aa0da48da6469d834f81b9e06b220ed0b574311215602856178a03d8a1e19090885850308811980a3806b14359235991f6e8d3b069f01a801b9e0de60360037281bb405aa45a522cec190c0bef42fc22df816ee85e945cd82618132e09af03ce2136812ae04f14338219c5192e064c0331019a012fe1342091009170221016a9282a06e94ac088ea82c802a9d1b5486d6469d81a800d6206e920ed062242ac05da10d6286b2469d834f81a960d5a03660372811dc8b4a4244032180c88044645f7a1338535c12112e5c41da08028ffe0a60056902e568536076f03e991f5407d9020703e5d15ac0a8b0baa228380f0a8b0e2dc517524583939d854da19d119d48676464b0325c19340661067b834b80cc806790695856c11a760d4e03588121122880bef42f105cbd163607ce444da21f8110e099f055f21e4509800b360adc2293c149413220b5286e9435001ab89cb42d5d0c448ffe0b7d81fd80ff00eef03bc01f481f768ad6054582c382dc411000aa801e292e188d3b06eb81c002e1e05f942fc217a81594888f0b5f0f3e85aba1750175c2dde08028b5742ac0367c111c0aca42f502fbd0bf08b7e02ea02ddd2714957f420f0a8785aba54a43114100516ae96cd424b01268126c0edf077b01df80ee28ad6054585b48161c11000ad8234ec0d6204844b7103b2d097886ba435001ba4ac042d5913fe0a9b433a219d9192c0c9a0345034b81a5615b84323030dd0c388c1f030085b0850303b5d08cc0b0e0308954b8b0c817e50bf085e20993a17a81a7606b106db8375c0e00048442b9058a02cc65ae20be20bdf063522f2c5bbc31a9190e29ae2d288ad60587152b8200223bd16ac8621454da19d119d48676464b0325c19340cf7033f0341c1a5c0d36069582b290ac4891b029c015580b048aff45fb818380ae28c57459b018080c8c061c4525063985aba18891f2c077003ef01f801f6e85850b3b82ddd179605e60b1ea31a90f248c1f02f881e71111e0a3b026c859e00f0c895a05cb2269d1a3e864c0cd10a0e2b1b062245ef817b80f388c6a45e701e4909b2158d443f028180a0a0a0e03d8a1e990f0c84660308814441276518e08008b5645aba188914de0a8b02a401dc00fbc07e007dba58f416ee8bdf02f701e7118d48a3b05e701e4909b2158d443f027dc140c0505050701ec50f4c87864233018440a22093b04ab8132909e2922c198f0b564310a18890b780bcb02f3016c118d4879243452345d0c7c0c96032601a680d300c57459b018080c8c05140c730b57431124e091636059e022f02e180b528b774374217b81a7c0c6a46dd818e857b42d5d0ab0160a49c122c6c0b8005a946e7a1ba11a760d3e035881b4009088442150f06224b012375d263c8d3b03160373c240c16a208008b5645aba56852bba89f7050301414141c0a6f0545815200ee007de03f003edd0f62878643d3216140c220605061b21a511a548c96064b81a281a3605b04250816f00b7c8b7742f102e5c5f7c53645abc568513ee0a060282856bd15ac0b0e054da19d10cec8c96064d033dc1a5c0d2b0ad8234ec0d62048445ab22d5d0c42855804470221c122e0aca42d422eec0bd406e845f7a34f816fc0de702f4a31ac16ac86214ad90315d17ec0bf7186d0c8b03070c378993914587dba1ec50f4c858503028184408cc0c3642c121a51192c341e08008b56453713de85aba18892b1a8d3b03660373c264e05a845f7a245c240c8c7a05cb812110c580a6b4359226b81a7c0deb17cd0401469d01ac40908848802210245c082485a8442701ba508e886a00d5d09170b5108ef45ab22d5d0c428ffe03fb01fe01dde07d207dda4f7815ac0a8b0a99a2b9822001551454da19d119d48c96064b819f81a0e068a06970346c0ae20afe457fa307c0c1c091b02d82315d159485bc05e3018040bd405be45f7a12842a90078a42ea0b7788a205f887ff028181ed48611023301609153690fe1a0f0b574311215601bae8dda46eda34ec0d4006a206dd037981acc06dc0242215c8110e09170244015f10c7405c20bd30ffe03f5253a40908951d02fc217a8a95c53f82094223822002b2a2a460b7742e7017b8187c863a18d50b5743112170817960c3e43200c6a854da19d119d48676464b0325c19340cf7068381a281a5c06790695810051ffc087e02210221c09100f2a4a7ea375d0ddc8d3b06a3835680dbc0d4602c9210490a10084e08e908ef45ab253dc0b60905c448d92c985aba18851ffc05bc05e382ddd157c85d4059b01e2918ae8c8b0307027fc61bc2d5d0d628d66435a234ec0d400d47036f037e81bb40e0602c92223810fc05080a6ba2eac174c2dde16ae86214311217e50bf085e202f502b2919ee867c464b0325c0cf00d2f055f22cd818ae863e0635218e817960c3e42e70b778200a2d5d1ffc13ee03bc03e9828568b07058f01fa928bc147f469d835681b5414a4024221ac91acc8d3e0350036981bb4103c02fc21551173c0428152f040147ff0110809101488481e217680ddc878a46a3827fc1a8c041244270112808e88f3e45030141414760f6a43d52184408cc09570302830d9245a13c608028b5742fc21551173c0428020922a5d259c1a7a08028ffe069d01ac41bae0484481e017e50bf085e202f5021f8088408870244010491e54888e0427010a008940554479f236b9147604d9035103578a1cc1609099493281a0f08e602448a6b85aba18891ffc055202fca17e10bc40b8602f5050b11a760d3a03588375c0e00048445bba17b817be0c6a479f22f38111e0a3b07952136408028ffe043f0107828148488020921b411a7c0d5b0427011d1140c0505050703da90f54878a4288824ec12ae04ca44d3a44a4663c367ca054100528068d3b06ad0367c1b54140f420f05029272a8a060a0a823a908bc048446b321a801a7e0dda0209240f008502aaa0802884e0234210491aae8d3e0d3d04014555a2a9d20788ba725a3040145aba1560083c054445c3017002fcc2d5d1a7406b106eb81211207805f942fc24fd815568aaa45c302e785bbc10051b5c86a206af0110809100412442708ea8200a16400b528dcf4374a34ec0d400d56035881ab8090884880477223a9140c084e08d1040145aba3ff80a7813cb09dba1de1103605b609c101dd114f4077142c804e850b528a9746e7a34ec3694100516ae8ffe053b029dc1f4c93a107cba29e80f9c8b1b02d4a373d0dd08d3b069f01ac41b7604844244137687ff04dd115140a8b09d183eed14fe07ea458f02a9d1b548dab469d834f80d620db706dd812110ae4048826b313820994a1640154e85a949ba86d682d4a373d0dd28d3b035001ac40d5c4e12091023ba08028d5a0477211d908bc083a04270121108248d6643500d3f86eba37691a7606a006ad0359811dc848809090b1b02d4a373d0dd08d3b069f01ac41b6e0dbb0242215c808bc059e0af506a00dd3130109a024d9c26549368498f041d10b20103c0374a2aad0d401b5a1ffc4c1226ae1358458d816a51b9e86e8469d834f80d620db706dd812110ae4045e048b857a87ff12f585aba2c7826a08d3b06d504b55172e2aae0c4486b106db8375c0e00048442b9040f0251e8c6a422f017e51b568c77031d04b582be42fbd0bf09318431124c7820781327469d81ac41b6e07000242215c818d48b3e031d016a10dd08d3e06dd812200af8053e053f8fb7864b0cc78311215600dc40dcf02d4216a5122e0c77058d85a086eba37691a7606a006e7846482d4418891ffc130346eba37691bb68d3b035001a881b740d66038101b7009088c6a42b901220122e063a02be029fc3f543ff820784bd60c448ffe031604a60257407f603fc03bbc14fe07ea497a04b200a7c3eee1ffc05ea02f7017c41e7c888f0833a19f119f48c970326033f81a2c068502b884b35160e0b0e07dda4b551a7606b106db8375c090885720947a11781b56857a469f0dbb8200a36a8251e8aa74376210a0152e8d3e1b4d0b56457f2307c0a8016c2183e160a16ae855805f7a17e120788b7e06eba37691a7606a006f3035980bd288870909040145aba15600b508dcf437421ba51bac8d3b069f01a801a8e0d3a03588379c0d5c0d9e02422245809100442044381049109c08ea458382c6c0b20129a05f7a17e116fc17a625008a7a251b05580903a34ec0dc40dcf09032245c167e8b1b0b53103c058f0aab8311217a8190e05f10535a1e71140c088f093b87b1826004c68311241a4903434ec380418890bd40c8702f8829ad1e768a06044783d9920ce86110233033e90b04864c0d0b042e08caa34e90d3c8d3f469d834f80d4006cc03710353c92b440fc2090104b082a8422d213211200891847f5137e121909158460c244a1045456b124a82d4216a5163608e708c9218890ab0062c02d02123014d685211137122842d0816a10b528b1b090d01889122e120a05aba17e517de8b97091d04274903413644d3410050c44862c0242246490d6486a0069f034fc1bd60be642250209820941a51192c337e11de87c407ef88ff8545921685aba487031142d5d0c4485900437816a50b5485a1090d045e9177e05e017df0917213d08ef438901c6047fc23bd0c4491f902d4216a5160e0b1b09010450811fe87120901a31dc240c8d3b0358907582ac01b88122e168222004516080286f6469d81ac4087c41d611de87fe03e301fc847fc23bd0c42919c047fa285c1434071203b602a2c237c885608caa34e90d3c8d3f46a3234ec1a7c06a006a381b301bcc06f606e5035980ddc11d94583816100b548f7e42cf048482a7219d119d48c96064b81a281a360b4a45aba18890ab00c860322018b00bf08bef424222df80bc40b7742f4a28bc14d6914b047383df90b3c16aa0802862248bd21bd90df0909e469d81a881a7406b1037201b38169486440447041d9122c04420443829ad160e0412478fa2818141c044a03d723c190f3289b6054da255c09a091290ce908ef4310a2ca8165c0a8b231306f6469d86b18200a10b810cc104a0c448d660381104e82d5217e50bf08c7706430c6a82f5109f8447021f8158c855c467ba325833c423bd22f68b1b02c80411514f40f7e03f408ff886b85aa8477a4499160e0b1b02c801644208a8ad605458450811fe876c07bf245a9192c067415370b574311233dc0d14114542f1045100bf08b7e054da33a9192e0d1b08a582ddd1bae86ec46ed234ec1a7c06a0036601bc01b940d6605dba283809088b4a448b01910535c2e380ba8106547832301c094216fa17de85ea04470aca8477a1885165405960597044e8156e85e222510400433c219e5192c0c970328033dc1a0e0cea056322bfd15fc854e42108184446741a8035d41a51192c333a17de85ea220305aa484b0166888ec23bd1db6077611ff08ef43dd01f4047fc2d5d0c44910c0822a41d1207805f942fc231dc170c0c86063522ddd0e008b9e069d836a85554188915ac10fd054584408220a413a0c0a3d1e0e028d3e06e50b4a843f10e082b122a6d19ee8c960ce908ef4310a1ad11a8e0e060447021f821dc08ff4597015710cf08c96067b82a2c56342a2c0c4490e00635231dc16760bef47bf217a815948cf7464b019d00b122a6e0c448c8605f7a1788157c8679464b833a8161c2a6e11de87fe029e0430c11fe8712076d81ee80f8807c648582100510de042e04330411508248a7a069fa42cc7bf410050ffc071803bb01f401fbe07f24858221bc085c08660822a104914f40d3f43f421a800b3c0d6609091096084d814f8822c1889111c087e083b22b190d688cf746a3832581c0c0678063522aed190c05e217df06f6469d81ac4242441d12078421e11de8741074b08ff8200a375d1bb48d3b0350035681acc043e083b2229c08a823aa11de8fff039481cb847fc10051ffe06f646f7a34ec0d400d3a036b02aad10de04310435839181c1c104a1bb486a006b3016a9122e12120c448590081e02aad0b5285aa42fca17e11b548c86063b834ec0e0031aa15948559159708ef45ab2417c11fe8fde07f385b085ab23e1c1f1e16c216ae8b8e02a302ddd15948b7e02f50bef8477a16500f8023fe0c4485a842b4a17c018d48b3e09090b7f16ef08ef43e401fd047fc23bd0a1407c111ff08ef43ee01ef047fc23bd1ef60fc611ff08ef43dc83e7847fc2d5d0bac0ba716ef0401444b01049088412122054100608028b5746b501bd80bf2883b05c38266c254410051a741028041d84128427840182b4032185a54100516ae84b404b50104916ee8d4646a386ee8200a1b311a760d3a022502218209423bd1ffc07c207ed88ff831121ff81ffc100807f703fbd0ff20f8603f7032380c9031aa0c4487fe0647819240c940ffb07c703f981fec31aa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20267 24362 == neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20267 24362 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 8] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.upC 36 0 [37, 38, 52] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩⟩, ⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 57, 43] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [44, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 14 0 3 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 18 0 3 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 1 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 2 (by decide)), (m.bitC 21 0 3 (by decide))⟩⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 2 (by decide)), (m.bitC 22 0 3 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 2 (by decide))⟩, ⟨(m.bitC 26 0 4 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩, ⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 2 (by decide)), ⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 38 0 2 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 40 0 4 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩, ⟨(m.bitC 42 0 3 (by decide)), ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩, ⟨(m.bitC 49 0 2 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩, ⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨(m.conC 11 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 1 3 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 1 2 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩, ⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 1 5 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 2 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 33 1 2 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 4 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 35 1 3 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 43 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 43 1 3 (by decide)), (m.bitC 43 1 5 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩, ⟨(m.bitC 46 1 3 (by decide)), ⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 1 (by decide))⟩, ⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 57 1 0 (by decide))⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 2 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩, ⟨(m.pairC 8 1 28 1 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩, ⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 25 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 0 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 104, 121, 141, 143, 155, 158, 193, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107).testBit k = false := by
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
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b52 : assign p 52 = false := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
