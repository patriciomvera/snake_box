import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91819355463811))) (.fork (leaf 109412615250051) (.fork (leaf 22541666164743) (leaf 40133852209159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 40134926082057)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 95118293049477)))) (.fork (.fork (leaf 119691183188135269272494218) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233367) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119309428007063))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125905424130181))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 26940786647049)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739125901)) (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 64324987412517) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 97926681115941660810297348)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (leaf 127008023060679)) (.fork (leaf 127008023109831) (.fork (leaf 137221566956385805480247430) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 121510599237829) (leaf 121510599237781)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 122610110882003) (leaf 122610110881991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804116164807)))) (.fork (.fork (leaf 135804116164759) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426865737) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 132506789224625))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607261)))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4424077)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4473273)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4522461)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1532067)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 12550783022) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcaa0e852e052f044b9710ed42e4257117a07a168ffe2a83a14b814bc112e5c43b50b9095c45e828c5244baa5b943a5a1dc51852a6c213d40a58052d2a1721628a9f654c7a13354b6025701400a9de07f9073383b1c0f1407ca03ec83f6c9d663bba1ffc26e3536b9538538f2d18a07fd81ce00ed00f1e07cf03ee81fec53b80ef30fff2a5b039e81cfc074403a301d381c6c4eb30e7d0ffe07ff952d8a97054c6073d039f80e88074603a483a590e9a874e071b1513ca9048b26a3e94ca8a90f54b62a5b952e0a97c50996a2794628a911520aa89054b62a5c012b8a96a8a5fa88f523b0ec954861e2d53a70ff5549468c502b780ff20e67076381e280f940f9603ec83f6c0fdc0fc669f8b5295181d5266a9329012471321c590d740d7a036281b580d9804b86a4c216408f9c1642a17411d50802889f020a045e87ff03fec0e700768078f03e781f7407f203fc271e5a9048b26a8ab49cf02cac9d687ff03ffc1e3ed18a1cff0ffe07ff95120a85c852d052f040490ccc50e9471321c510e2c8ffb039c01da01e3c0f1f07cf03e7c1f7407f207f303fd81fee074d435d035dc1af41c7942b7035ec0d8a06d6038081b30a8aa84540dd301185a722079e691f217704f3a524708eb0ffe03bcb32a113ec058d02574eb387ff9512014be052e048f143a50e99511ea76e1f6a1ffc0fff2a1e34e9c123c048e136b839e81cfc074403a3539b87ff81fe40ff40e67076381e280f9407d907ed83a59a132cd904246812ba9f8c3ff81ffe53e707f703fbc0ff087f903fd0399c0e680ec703b201e281e2c07ca07cb01f640fb40fdb03f703a59710e509966c8343a5095c0ada03f4b4fb8a7e2d3f90200b500d0d8a8d8e46c7a1ae81aee06bc06ff836180db010fc48af04014230a1181a7f6523e46d7a35dc1b0d461a3876997f0e0353f54303018143f8647ce23e68d8f435e01b6291fc3bb913ec058d9d6704f50280013f009fc0eee47bf329547b743ff8a310523b29d394edca76684f5052b943a5a1dc26d71371b4f61a3140fe6a7910ffe07ff839e81cfc074403a303a5c0e9a874e071b02b6c1d1ed3c9039f330c66544115297dc3ff8a3141c7947fd81ce00ed00f1e078f83e781f3e0fba07fb14ee00ef2850029c6879ea53bc9cf87ff03ffc1f76d18a1d1d0fff29d6839fc0e8a074a03a6523c87ff146281e3e0f9f07fb94e629d1c3ff81ffe07fe68c50e9e87ff03ffca4940e7a073f01d100e8c074903a6a1d381c6d47d21ffc0454297db46280ffc0f1f07ddd24a87ff14e3513de04420f7305e107ff14e1c0f7289fe29c0d24a87ff015c8a6fe07c044fd148f12024a32c1c4d53764296829782024d0e9471329b8d0d741c4c9491524a452b814940a5050e942b489b8da4184a48698b94cad111c08ba044f94cc4a680047569ae149b84fc89aba53cfa1a09a4c8885e066799c78200231bd16ac0b0629a0a1ae81c4c064a42148325811f6c8bb2406036791b3e980b0204235dc0d7827e444a3037b81b7604b242bc21250193e59a20d9b484218de86c9436621ae81af406fc038b016c916ac0b06032534a44192c27e4645d9aba859d81688a49c047553f226700364d4948a63c08862992a1ae80d8a22fa0da008be46c7235dc1bf605b242d114a782d802d5c08ea8441045f210a485de1b1a08c49aea4210033390cd0866a466d2333c0cd20cd6066d833980d1a06b106b7819d40d6c06a8195214bfc9018844d446311b5639d416d50c280a162960c72082daa31b91ffc0fff073d039f81cfe074403a281d181d1c074903a503a5c0e98074d43a703a781c6c0666291e213d414ae052502940140013f409fe2874a9b6d1d0e8e8642b489b8d925085e12365949a5111c08ba044f81140a57a9aea46672336990188ccf066d818e00cc00614050b033980d620d6f035411f8d18be843e462382cfca62c16d5a55a8682434234991199e066c053f025181a3c06a606ab01ad01acc488509ae0b7f8200a31bd1ffe194c0c0581d094fc8d28242d802d58160c5291023ab0cb10d740e2603252d10910ae0bee06cf2367d1aee06bc06f7036eca2768416099504014637a1b250d9886ba06bd036dc0dea0716289da15e1a296064a420b0327c265416d918dec3002937011d50d9286ca435d035d80df806d406df01c680b6485a103252180009a8865e45db04ac82d1016c91bf48d7603673442a92a211d80b440441293188be8b2a84008637a1b150d8c8d8e435d035d81aee0dff071301b380dec0dfb047da16c916ad4582a4a20475642506c985ab8221847a222fa35748509245da198289ec3ff8a3140fe6a47905b6691fa1770485a85cc025aa21fc08524522381612e20802841409710572a46f0ffe07ff81da5a31439ee1ffc520968c503fec0e700768078f03e781f7407f2291201de5939e89f60257026dc9d66d0e942c69c798637a64f10d8a86c646c721ae81aec0d77036481b401c4c06ce06fd9483d0b44044102d922d580c948511021488fba8a3811d516ae8dda0ad226e364ea9c798637a3ff81ffe0e7a073f01d100e8c0749074b81d350e9c0e3628fa21150a3d6d1c2426e143a50c0a06060fe1993c87ff81cf999a889f60257013709d66d0e942c6ce7b8637a1150a38884dc0c9e21b150d8c8d8e46c7a1ae81aec0d77035e01b241bfe0e26036701c140dd20dfb038481b6012de84b84ffc147310b44044102d926f4c993e23ee0b6c84755154024ec0b648b87678c81768304431bd1ffe0740427d146c4a3228c8728c721688a36c3b96437e21ae80d9264d60d8a8d8e435d035dc20b688ee1ffe05691371a2b6c1d1eb3ca28c9214980a52513c423b016880882193c46c7235dc1bf605b245ab031bd330086ba06ff838980c94993c4363235d80d9c06f628af88fba8c251398637b46390b4329920b688dfb46bb83638c9e426e815bf43a670702f4aa1d3041210cd2f4a0e690c6f59e5013e80b185149423b01688088251710230a1b151b1c86ba06bb838980dd20dfb02983327c2d94149018de84614362a1b191b1c86ba06bb035dc1bfe0e26036701bd81bf608fb42d9232ec0c94840142daa16d91ffe3442041389f9115ec8c3b030e03a19170ec6d50c05a12540ba006824b39a333c17cc9cf208028827a277513c4c9e231bd0d8a8d8e435d035dc0d920e2606fd811d516af35da0c285236477f1efa0b600b0615df0b2619e5013e84dee279d19e50100518de8fff287c011d508ec05a20220943f90d8a86c646c721ae81aec0d7706df837181c4c06ce037101ba41bf605b245ab01929192c0511094ba14c111f68c3f1022828981d0e8451028c01d09135c510a461d82099d0d43ffc1d0c89be04f3a24fc23c427b2433524ad919ac085f067b905287ff8118137a80451074332920743c3ffc0d9286ba03628118508c084510743b292008843a1a1ffc0fff07fba3fbd15be1d320b6c8c6f47ff03ffca18085c102e102e180bd80648032481cd81cde0766076781e300f980fb707ef83fdd1ff40fef43a621998123c108f686203ced8bd007785dd321628165c1ed7027d01f910bc325f2244639c103bc340603f243ffca1368a5f22a8142bc0ff40764078b03e580fb407ee074b34265769a9c3b42450245e72543ff81ffe091e0247124ad1cf40e7e03a201d181d1c074903a6a1d381d3c0e36266a2e7041d1e858d04fb4ce3a7e99425e7aa52ff01e2d3d46080284ae0206010051ffc0fff283522078084408e7023a038dd1c740720072b01cb81ccc0734473701ce50e783907433301b051b0c8d87436221ae81aee06bc06bd037fc1c4c0daf037f0385821f80c1661d1216440e60b93c427a8140097da1c7a1ffc0fff27f99400da05e0e7a073d839f81cfe074403a281d180e92074a074b81d350e9c0e9e071b0e7041d1ed033281ab41210bb810fc46ffa1c05946206ba06bb81b141b2c0b267a1504016820a1c251aee0d8e06d786ea025c43059a07086ba036b01bf07278870146bb81c5281b4389894620b2687450fff280c073e87ff813d40a004bed0e7d05b64637a3ff8a0268c1f030803238191e0e76076b01db00f2207d107df01fd00ff807fe680bb406c0b223f3a151e501805930ef6822a4ef5a7b703bd99ee08a8f9deb4a9c5ce093cd40fc20e5f03c201f140ebc07e607d383af80fc407c603c28488c9fa83b9e1ffe07f903fd0399c1d8e076403c503c580f940f9603ec83f6c0fdc0e96491193f5077743ffc0a5a10126602838990e2886ba06bb81b040dac070127f283c5897f63a5a1ffc0fff033303fec0e70076803b483c781e3e0f9e07cf83ee80fe40fe603a6a488c0ef289f69cf9040147ff03ffc0b144f5467b633f1908220721078fa3c981cfe86669edb0ffe07ff93ec40ffc073903b483e7c1f760fe603a6b2a712446101243bca38990e28858d035d035dc1bb607019b61040142db23ffc0ccc4f994533814d01cbc0ebb03e201f600fc00e8e67d1139a03ea53e800b1a3b9a0a0049cc278b011d50d9286ba037e3b7687ff93e1d11ce0474071ba1cf0720e86c146c3a1b110d7406bc06bd037fc1c4c06fe070b043f21d143ffc9ef60e7b03a281d281d3c39c10747a16340e7c85002518bb9682db231bd9eda8c1f030803238191e076c27b703bd90b1a0fce42f542dd828048f5a79acf3987ff03ffc0ff087fa073381cd01d8e076403c503c580f940f9603ec81f681fb607ee074b2488c1ddccf554809313f49d683f1a0b1b364252364f5025fe123bc3ce43ffc9e8c866627a5239789e863a3a1ffe4a3f03a02391a7a0c3ff80ffc0fbb93a704014206128fc1e7e4f35251f83cdc1e5c079943aaca479ce0936589b320ebe95550a8f27982281c1d6c07c8632f4f2d47c383ebe552d3c6910dc075203ad01d889e36858e0825843f09e3885251da784d11509486fc435d049a134d4c5cd425528fc3aa4a46e78a431bd0aac06520bf1047e046d4a46a781a1c700e54073227822d2a109fc04fc25520e25c20aa0c164305217c40bf2269872af4a3f0e454ef4251f83ce81dee0f36079b83cb80eaa4ef6677c213d53cdc2c989398546a93ac89f697db040042daa12b89da0891f0248012441e0c07880eb18e25c1df484354360a1b11239486ba06bd013f809f80dff0713038581dfc8780460b218290a1205f102fc8598c0efc84d60513813052186133a9d86858a2765a55000b1a1d420b1a4ec542800495c62e61c7f23ab077103bb4aaaa75f12a950f921257275a0771859781fc038feb1734317013d40a0004fe027e12e683bb427da616416d91ffc0fff2753217081cde0ff747f7a1d310ccc0adf1ce09329c3f2410051ffc0fff274c939f10820076443b4a39ed0ccc0adf1ce09362875f410051ffc0fff040f0207c084a08e7023a038dd0e68873962a80bd280ccc04344360a361d0d8886ba035e035e81bfe0e26037f0385821f843a242c89328839842bde73d42b6c747c10050b6c8ffe07ff9399d14ce053403e201f600fb48fbb474722b7c123c066627349338c3ea416440bd511fe1ffc0fff272e23c591e3e8e7f456f824780ccc39c12616078587ff03ffc9b848a8f26c503fb80ff08f9603f703a5995724dd5272412fdd769a848a048b843f108ea9a4e0e030569056d01fa59bc20f7e427e138d49c7c848a048bcc6fa71b21770179c1c73262e279b1107e1bc94e7312499c4f4e33199a4c5c8b32a20fc199c866a466d2333c19ac0cdb035881ad80d504ca062f5046247b726c559bee9665441f833390cd0866a466d2333c0cd20cd6066d8337c19cc0676033f01a200d28069a06a301ac40cea069c0358033dc1a1c06b603540c8b865484ca0031929ce49bf6045a443f211d811dc047558db0146436129f9208c48fff02272231a63ad31715fc88bbe0353235391a9eb2874667819a419ac0ce6033b019f80d100694034e033dc1a1c06b619170117198dd30e64d60cb3217f2259940d4c8d4f5943a333c19ac0448033b033dcd98c14b414be101266162389915b40c0e035d01fa548a806d607bf329544d60cb32025c23db95fc896659ac30fff26d4214b414be1012471321c510d740d77036081b581bb6070126d8219981d2c8fc6456f4bfb87ff03ffc0ff0874d43f2a71e40b224a5678810ffe07ff936419b2c4da003a6a247838f32a721ffe4d9926cd83a3d15b6e706123c1c79954b0fff03a5336443f143ff81ffe0f9f43a2a1f1938f2e7061ffc0fff03fc23a591f8c8ade748b0ffe07ff9338c0ffc0769078f83e7c1f760fe607fb01d35939e891e04db812b8985885691371a15b094ef35d20b64851c20bf0ffe255c928f40b1c4d5e2693240491c4c86ba036b012e148a807c0538a32cc894aa2fe44b3281ee5650e8936022530a48231216d50b6c8ffe02ee131714d601665441f890b54f3a0cce4334219a9258c97280de4817100b980b960667819a419ac273905bfa7f3519cc0676034a019d40d3806b0067b818803182322e03dcb34b1118c0476107b0113808eaa7e4422d21b250a1a043c035d01b844eb4118908d8887e1859011690900c62e08028ffe2682a5995107e0cce433523369199e0cd6066d81ac40d6c06a819520bf9018ccb17a13ce818480f729b15436b236b90d740d76036481b380dec04754223016880a1cf31a1ffc4c5c57120bf91177c06a646a72353d650e8ccf03348335819cc0676033f01a200d28069c067b834380d6c4c32191701f0108b8bb5103dcb31b8362a86d646d7a1ae81aee06c9986f0fff0333132881cf60e7f03a283a380e940e97074f1335199a4852c261889b8e61643ffc8bd01d021ffe04ae026e132b17a1c86c946cb21b310d740d7706bd01b581c1e0701038b043f099604cbe1371848683a443ffc0ad44c5c57120bf910d4c8d4f5943a333c19ac0676067b930c824863a1e1ffe1665492492cc8743d30b10ad226e3456bcc9ea2f426db87ff03ffc1fee8fef43a62247815bf30b21fdcbf920a22543a08c48fff255c928f498e29665441f833390cd0866a466d32cc8199e0669066b0336c1d0e8cdf0673019d80d28069a06a301ac40d3806b0067b81ad80d50124919170bf904f3a273918bd0a76d08ea8476043f011b108b4848018c5a213862c810a25c484c5b98b9124908eb04004637214200a1a30a453f2229f808300499043f21531109e1aff45f382ab8190c8ac7432d0ac69be6b46c87ff817705fc886a646a7aca1d199e0cd60447033980cec0cf719170117177940e86661903a1d48a812490d8aa1b59987286ba0292014340a1c0a1e06eb837bc0e3230a4482d820bd06cc36bd1aee06e902982146408ea847610fd32ef08c50fff027f013f01d0cca551d0f05b547ff03ffc982a8b7a02f6039b81d9c078d03e681f700fe00ff643fe03fb91d2e89ba033313059695084fe027e4aa7a2f40f3a87ff12fdd0a5a0a5e0809238990e2886ba06bb81b040dac07012602930090fb486661f770ffe03ff219983fd43ffc97f48666078b03a5997f645e80f391c3b22c30ffe07ff810d43a6c3ff81ffe4bed03ff03eec1fee07f843a6b273d136f2a721ffe4ba622f403cdc1e5c0755072301d011e760798089701e711e7e077c079f016340c5c4bd01a7fa599519b4cb32066d81e550d502fe413ce816388320a12a977e96654667219a919b4cb3206678335819b63786435881ad80d5032a417f2018c984a8319a7218058e1dcb32aa40df88dfb435d035dc0dca4bab44eb8de19975a85dc17f22e45875b4333b605944c31a3638dd850321e5509c03324135838dd826e018b80b1a4b2b427f013f0973487da47df81ef11eccca55701705b5463732ce8970c8c170306018340c1c0ed703c901fd41ff407f943e0ac744970e883f17ab217719514c919c76c10051ffe4b6c440f011d01c6e8734473781cf0081a39074394a1b050d88cb32035d035e82cca0dd706f7837fc0e0c0e26070b0e43069e12d6a1ffe4b6543c481fb90fe207f62553874a820032d610f1c0f2603c0a3bfd966416651c8612d6976a0bf920800c4c308110fff25a8a1fe91d3c87c247bb32955be743ffc968e0e7b074b21d301d0c8e87652a92cc82ccae4de96860fef03b20758dd8e52cf11d9e07584757a163894aa357f0ec14aa742c73e7787ff83e590fa4074543d923ddd94aa29bb1f1f0cce466d2333c19b606b103540bf9107bc31bd1ffe4b214283028381e0e07c403e703e98249e1d161ffe4b16073d839fc1d1c074a074b21d301d3c0e372518bd0c8200a1030080285b66575a177095e24b024249024981d4e0789078b21e381e4c058e1dcb237ed1aee0daf096b4b0043fb1dc1a57e21d911d9e076c954905b64637b2bd1183c0c1f030801fe923672af23ac68ffa18d00fef8200a207808e80734473781cf25524100595b8881e073781cf0720e86c146c321b110d740d7706bd037fc1b5e0e1672f54ad643c481fb90fe207f618b99c7f8200b2b10102c4ac9478b21e385e6c86d646d7a1ae81aee0e2606fdb4f282db231bd769aaf5245efb4a882db231bd183c0c1f030801db00ff4916502c70fa507d3ea05e0800ca8817f212ab0956416651c0004088667219a9199e0cd6035881ad94cace4316a0c599692be10d61c1ec95d0e154a9f25518d3e021ad0dd487e41fc00fd087b6652a87bea54ea4e80e3fc758dc79c3ff81ffe0ffb039c01ce40ed00769078f03c7c1f3c0f9f07dd01fc81fcc0ff603a6b274d2446077942c74a7d83532353d0d508ccf066b0336c0cec0cf7066d0c8b82ccaf0a61ffc4a5903f2a27d80b1a4a7622010ffe94e50ffe14dd03f5d94dc84fe027e01ee594aa1f0216ac4a6142ee090b50b884a67441fb7cd8637a7f35192c064a4713249c5dcb4459464aa8dfb437f235dc0d780daf06c3916185478412c64ae85e83909058d13582bf910d4c8d4f43542333c19ac0cdb033b033dc19b41665646b4717295b127264b105b64637a3ffc94768c1f03080fa5074f517a0938325de13ec4a3272190ffe07ff818b894480e7f074701d35944eca3137d532a04d1d06fc46fda1bf90d740d77035e037fc1b5e070a087e397a87ff81d018bd1274216ae0b67437e237ed0dfc86ba06bb81af01bde0dff06d78361c93ec49fe2500a1150939ec5e804fb01df00e440f3e079d01d500f2c0ef707978fa888904079a43cca16346af89665596b249a8200a205c2b01275a080285b6429a014d80f30c5e807732227c587410050b6cc9cd24f7a14d00a6c1313161d0401440b816d91ffc3ea218b9810d91ff6073803b403c781f3c0fba07fb03f5d0ef29bd3025aa12e1175e05dc05c3a17a00fca858d493549771db70b1602f0a37587ff01e79939e49ae92ef0ffe22f4079e89899193a4e2a1b151b1c86ba06bb838981bf6b68a23348461437f211e4d54c31bd1ffc0fff24d723238191e073c03b601ff91d3c86660593052c827400b67427d0e84023e4138923270401420503ff81ffe49a24296840490ccc076907cf83f9891fc1d361ffc0fff24cb926451d6e0f9f43a2a2c982b1615ac44f787b287ff81d2938fe8b261484a13d4ac043ff81ffe497b073d81d357b4085951dcb21bf11bf686ba06bb81b241bfe0d8e0871813e87988852804ff05435d085147ddc343ff8164c3ba65de0876987ff03ffc1db4077943bb01dc41dcc0ef603b901de80ee00e9f077781c780ea0073e471d8199892508adf05478f6810bb8495a52df06c146c3a1ae80d7806fe7715058a13ce924f909f4494e442b010d90d8286ba06ff838989299253677081dba10ac93ee16be05b64637a2d580c94bb8842880215817dc430a021b22e1d0d8893255c230c6f423aa1b251b2c86cc435d035dc1af40e0f071701c040e2c04fa126222d7c16ac064a5dc421440a52c3ffc091c091e0e7d0ffe07ff9247c0ef28ef60773a1cf90ccc0adb820f0ffe07ff924180e9a8e9e0747a199815b60b2e20c7237fd0e0286ba06bb813e80d8a06fc06cb016d116cec9085d0822368a6644668271211821ffc1c79247d01f95165c48fd42968404923dc46ca50f684f50a5b3a1083330488491ea84f50a593a108ac0016d1232691f20989855e823ac3ff81ffe0fee03fc21fe40ff40e67039a03b1c0ec8078a03e503e580fb207da07ed81fb81d2c8eee4246923390a5a1012471321c590d740d7a036281b300b2004614230221fc993d17bd0ad20ade056d03f190fd2c77302f0816408f8084f50292814a013f409fe07bf23db98e308b16916d0682466783338911285388ec5046242dab20e808ea847e044f9225d35d484200667219a10cd48cda4667819a419ac0cdb0358835bc0cea0cf7035b01aa0089a046c5952120310a140b3f030a11bd464f431bd91008c872446a6ae976c08be6034122f9c199f22260f4a9a3742fb010a8d3e431b90d4c06b424408c8682daa2db80a7015be0a9b483b0b6b0400463723ffc90a48ccf034101a500d5206b10ca60602c1eb487a54cbe92168081086684335233698ffa8669066b0336c0c700660030a019c80cea0d1f035281ad80d5005a8062fa10c0089a135446239485853f025180a9a84b24443010a814dc04948ebb0c6f466701a980d684848464b019291c4c86ba0362930c82daa31b9190c8886045f21b191aec06dc23ffa25189026c762429c049cca4f4100118dc8c6f4364a1b291b2c86cc435d035d81aee0d7a06bd81b141b6e06f5037d0385c0e340701038b11fa00c948c960443022f9111c480c0d7501021128c4813434121a11199e066c068f01a980d680d668fd7184d02592602c1eb4849403d2a65f4bdcc31b9199c8668433523369199e0669066b0336c0d620d1f035b01aa23f5c1001081084624637233390cd0866a466d31d65199e0669066b0336c118c06b1033a8347c0d6c06a8022683219654805152bc30c6f42ab0321c0b4847d826190c6e4d75233390cd48ccf066b01a340d6206b606432ca92390416d9117447c342e2014f0263a0aef457b21610160c0b9f032f220b90bf206000215052791eb487a54667826b89bc416d9170e8bfb321947a763de011d546581b26330e089f0637a11810d8a86c646c721ae81aec0d77071301bd81bec0d860325247600ca20401444302bd9104e219a09f44779029828cb008028c6e4637a1b241b7e0e26023aa147009080519051b0192908c08f7e44df83d69192c06c646c7226b809400d7606bb81b881b0c0866420902098085409ce03d2a3db9092a04b143412333c0d1406b40ae02321910bc0bf724eb0dcf4374a1ae81aee06c906c71935823b013e80b2005e12364214940a5009fa04ff03df91edcc6cb022091b980f4a8856238a4718820021a1519b60d2f0c86854d8265236e91aee0d7e105d05b54667219a10cd48cda4667819a419ac0cdb034101a500d5206b1068f833dc0d6c06a8080aaca900a28473d429c069f416fe84b246238317d09c413ba0b6a854d49a6987082daa31b91ffe1aea454b033390cd48ccf066b0337c19cc068d06a301ac40d6c0428021f0ca908e400c864e2ba1680778a862202e2824b89cec1850142c0c5f4272a1399188e04ec04af93c38d7626ba9199ca50240ed05b5463731bcd35d48a960667219a10cd48cda4667819a419ac0cdb03588347c19ee06b603540405565480514237491ba8117c88fb444702cec2bc216024643219300be4193a18bf186d071311bbd0bec6a8a18dec6ea047da2d1c346e192a31741b3a1b1c8d7706c308668231226bc8daa180b53cfa9d84746006824683a405565480ccf066b0217c0d2219c7447f43478d752333919ae8ccf0336033980d04068d0346010fa3104541d0b18059e410946b24dea21438088006c54363236390d740d7606bb836fc1c4c06e20382838bc1b0c06e90298319e1374427520e05ba1a82db23db98d3a8a1f047d011e808c286c5436321ae81aec06d906df838980dec07052339319213b28a75202e70af6a34b919c91c4c86ba022081b14230c6ba9199c866a466ba3369199e0cd603360336c19cc0682034681ac40d6c068c0354119e4087c04412310011850f4a86c546c72215832d686ba06bb81b64350c667a0b18ed8618dec605032521468137e1c0b139d046247b726b112bb804410230a36391aee06e9029822898334207a544d781424092a180b53cfa1a091a0c8d0753b08e8c0199e0669066b0405565480d17035c81a380d22085f0523a23f811fe19c7026f0593109c88bf7062f0cb68d7521080199c866843352335d19b48ccf0334833580cd80cdb067301a080d1a06b1068f81ad80d1806a81952118110b18043e02208118532bc06c646c7235d81aee0e2f0374918601edcc62003d2a2158143e199e32d709af028481254738e89c74258a1858263a137a18de84e00287026ec0a60c6050325228dc0a340f5a44bb83df9135c3ea321a4a1280188e07a55ce284b1861dc5058637a4b1918cca0f70309109501efc8f6e444386f510a1c06c646c7235d81aee06e2071781ba40a60851a0caf9bd29da6a1770762c059022f4a2369d7ece840a8d416d918de8ffe07ff8115009f2454d44878297c149c052a0297115408b080fee07f781fe10ff207fa073383b1c0ec8078a078b01f281f2c07d903ed03f6c0fdc0e9642450245c08ea86c94365236591b2e86cc435d035d81aee06bc06bd036dc1c1e06d406df0371c0e34070106db01c588a143b4d42ee040d81f8c842102c690bb835d887e962d1316900c948bee1c5a060985ff82d6caf7416d512ec07a5622f026bc59203f3313dc03d694fe61ba0445ba3df94ec2082f0c26a223867f286824342214e0199e066c03530359853e88b7f461f8174012aee80e1ffc0fff048f0245809180e7a073d839f81cfe074403a281d181d1c074903a503a5c0e98074d43a703a781c6c04754364a1b291b2c86cc435d035d81aee0d7a037e0383c0e340701038b1157515b626e362830e8f8637a3ffc831c0e8f421090bb80e90858e02d5016c50b42064a45ff95ee87ff838dd123c1cd208028ffe07ff914b1103c081f02110239c08e80e37471d01c801cac072e073301cd11cdc0e6f039ca39dc0e782f4a1c1c0e41d0ccc3da04360a17700d740dff20c701cc1084313c61ffc0fff228f238d90e38072a03990399d0e6c0738473b026e815beed3a7a88397e1ffc0fff225e03fb81fde07f843fc81fe81d8e078a078b01f281f2c07d903ed03f6c0fdc0e965c439141115bc0ada07e321fa508430bba168e195289dc45014210c500a27983f1989fa101289e90401471321c510d740d7703608376c0e02103626bd1272769b0a8f02f0816340c5c390c89a9055602c5112f8163c0fc6626c240490cc80e27438aa35d80d783cf502f090bb872180de703791134c0fd2855522608f5a9da6a177015ee0b1f2261c18a84d709d684ec224ac045bb133189865ca208c4b3d9111e21a09199e0674226122318089c882f6f953b65202b251d430082bfc567c1084163c3f1a18de8ffe07ff91205165e0b36059b816701674076203c401e240f900faf03ec01fc00fe20fe643fa81fd80e948666056f826e838fe86fc46fd21ae81aec0de606f7837fc0dec4497421081f890b23120a0b1c448203f1216d90b1a3cf502f090bb886de07e843db294740f58a75a022e222dd0878088e02bc22c390c3c6aaa206cf1420802840c88f3055046eda37790d740d7706fdbb8a8637a3ff81ffe43a9450381418141c0a0f03ad03adc1e0c0f0707c381f240f9a07ce07cfa1f481f4c046e046f819180e8ab85f033302b7c0b1d11760c02269e0ae443db42fc91159084207c6493939e882db3107d0bb805d5221881ec9886a443e4547840d91bfe86ba03608373c52428436421501e85135e1aba564809e1d5b083cfd782f07c642c690bb86f128f8f44fb818041eeea74d0f5510e344ff837fd489c557686de858d03e3240d91bfe8700435d035d80d8206fc07070e4a00c08843644cb021387792042a0f43441c42f08e7a03e34e7a00f8cc41102c690bb886de378947c7a1ec90c0209f787bb43de07bbb0fe80f54860105ff03e3d880807b25d1ba27fc0e20988b2abb05b653cf81e8587fe184c170f05f6060b21c211aec06dc877b09ae13b086531144e04a0191701a091a0e8ccf066b0333819f6068603450345c1a3c06a40348813390972c3e342848125619541ec9137609ff21a4a30fcd53c27ed3d843ddd49581eaa15ee43bc61eb2e7a1309840da0f8c842121e3a17708790058d217710dbc6f12bcf503d9227dc1eeeb69a6a07104b21c7060a4707a1c290d7406bc036481bf816ce85aa2177278d824f04c883d0a26bc875486ba06ff90eac0f8c842121d6818290e1486bc037f02d9d0b54ec7a0bb8058d6a7b103673d107048751291b87410c6f437e0383c0b6886094329278a860b2eea4305410051ffc0fff21b1a21b808720ea6075b03ae81d8c0ece076781da51dae076c073da199815be09ba1ed021638870e8421075f30dd60c7416d96b0a4375081b03af985dc076042d502d9d0df886fe435d01af01c4c4065438501700172ea4aa1bfe8701435d035dc0df8071469e504005e7a8ef64116eb1d860c52333c106c068204b3212c90a4503b21ffc0fff218d039e81cfc074403a301d241d2e074c03a6a1d381d3c066621a7a10841d1e8adb02c88f9ae197c3ffc868485dc21a290d0d15b6f11e144e04a009dd0c6e4284c32e87ff8164467943a3e0b1c0fff219e22b6c4dc6c2ee1d1f0fff1f3590cbc1d1ec2ee02c690cad09b209b603a121d054bc2389037411036788f3c914c2a8a478366b4429371bea18200231b9144e04a012562291d7b688b17022b10c350810b95b421686a900cac0b4f120f0ffe2176271e54dae26e3456f810841ff60768078f03e781f740ff685dd04561cb62251a181c16d90b9405cc1224213290e3086bc1b770462443d10be4236438990e2c86ba06bd01bf00d9828160b65067a467b2333c0cd20682068f8259909648a3a027089db86bb1c3782f0816353c2c937c0b6c8c6f47ff101f08512428442c510b31183c0c1f030801ff91f9c89ba85b713631f4a399b9f4a10b3c08ea85a202da237e90dfc8d76035e01bd81b0e10af0af104014364a1aea12cc3ff8858e07e543f2026e94b543ff885868ff744dd3e779e23a16d90aac296a4293014a409b009ba1f358ee596b0a06fc46fd237ed0d740d7606bb81bc01bcc0706071301c641c5e0dde02aa90a60854485d605c3a2e580a740aee4583855182db229d80aa2854502a202e1d687ea3d0122402368f0c431bd0b4405a103252416c851e19d951e821510567416d90bac0b87429d015450b0c52b21ffc078c078f21e4484301e120b6c8c6f47ff10765107c4251460b83078183e0610076b01f441f7c07f403fe01ff91f9cbb1f44dd033390cd48cda46678335819b606b1035b01aa0721429db5952031990b223e94212a03dd984b486ba0364811d50b44044683610401436081bd4086c8a760209057982daa31b93182ef321ffc424c43af21d9884301da21ffc058e210e107701ffc424420ed0f11c3f2c3ff80bb8423c61172412d13740fba03f9423a83f083e9c763e8cce433523369199e0cd6066d81a400d620cf7035b01aa210bc3ff8206c0ffb07dd01fc81fec3b1f5e7a833390cd48cda46678335819b60690035881ad80d51083a1ffc07cc07cf21f151375041e1ffc322e210701f951f8e07e603f2026e841ef05361ffc41df07fd83fd81fee040147ff0a5a909aa052602948295c09b404d807a7a3d7941ee32a403e023199772c8612037e237e90d740d76036481b380dc441e320f2811d508ec101f428b0291d0a1207b9422302759104c23ee11b40b574a0705a202d0811d520b6940e1374104b1ce1418e87fba26e9ce1426ea0d443ff8834685dc20ea226ea0e843ff8834e32a220e601ff81fee07e542c8bc4782db231bd83508c1e060f81f441f7c07f403fe03f397214bcf503532353d0d50b28746678335819b6088e0673019d819ee0cda022e2f0a408783b51835b05b442bc242986fd410010810887e4225011da096ce709ed043ff80ecc0768476b3da0a083226e8833a875e43b303b5a083d06651f6e0fbe20838fa7a0caa305c1ff441070fcd417820c781f140fc20fc783152e102205418d825f10367b4107d103fa01ff0080084084667219a119b48ccf03348336c0d6206810354016d541ee12c66067a2e98129c89ae67b3416420b9b05c50fa207fc82c307c507e3c161a0b7a1f32083d05850bd83da0481b237fd0e0286ba06bb81bf01b2c071472f10fdf03fa1041c3f0c100182a084a1041b0251882acbc27045baef64821689af5921414c20a72f09c820e88b75decc10fa0a483f380fc8ed3a82943dea135e2c908237058e7d130462608ca1a090d088ccf0336019e80d68067806b30c8b8116e845c4b1d0c6e8111c044a021e011b108ec32a414eda3199187e061220969041d0b22f9de0b6c8c6f4308018440f848f7642c88fa5013ee04754364a1b290d740d7603708371c09d0852413cd04bc04d7bb6284b3212c9309a09af0290814886d3440ec20859041d1efe87b843d7302807a741ec10f5287c260500f7689393da087ff03fec0ffc076807cf03ee80fe40ff607fb81f95784e40b320682da680f80c0e704b3212c9309a04d504d7814881ebc8f4f605001ee577b231d8422e2333c138c48d60d048d0643422f6d8199e06690336019e819ce067802ca022dd63743be54447011d8772c86fc435d01b2408ea8b57028c94aca05f010010b6a84084667219a16a0c12c65a142333c0cd20b6e034101ac40d600625425922e3ca67410010b6aa74c04b3212c90a440408466724d0d199e0b8f246b0400604910278116ec0ad44ed33f182003029d135c0408466d242759ecc10010b6a8408433424b190cd20ba67c9d050d04fbb28a82daa19d90cf2a63b13ad0333c19b60680035a0359c129c8ba653b7040042daa3ff8094204a4041b0da681ebcb287045ba1f0109b00b7f433c2ef640cd807b94342027dc35f20f4f4286b28a87ff02a3c08424063426d0136013740ffb03ff01da01e3c0f9e07dd03fd81fee0f4f47af216340bc2275a12f089d7c76cadd1a0b6c949f3563040042daa3ff87ffe880f048f812400922075103c103c3c1e2e078c078f21e400f22080702de0f6810bb804b2434121a110d0a8ccf03360336c0ce2067a0345034981ab406b4033c035981a5e322e02c68118918de8ffe07ff81171116e843c0447100617ea6275c044b81e1908d8843103c0211d810f40efe54edae47921c290db0286827dc187e0c9602fe1006c0a608dcf435d038980e329762144c05180268877e99520a76d723c8c66461f8184880048a7a0543a15a8153e8a6e02c70d614772c8af6437e216880b4206ba06f78416cde14f62d0ad43f6b0f0d040042daaf9897f9c8531029901d701f0c0fae07db03edc0fbc0fbe0202016e416ee3d8842ee016340a9c8694434aa34b91a5e8ccf0334819b019b6067a034001ad019fc067806b301a14645c045c445bae46d097832a414eda31997f9e04b244b3a2768135c253a138c126a0b6a8c6e5fdfa305c0c18060d031f031f818fe076a07fd0f6810bb8058d1fa038ed82daa31b97ed085ec05ed017b80c80064103b281ff016de05ba031d018f07b4085dc057b8fd000b1a3f8c5fd00fe392cea35b543f5219e10b54066c19bb01a10309a3d6e0d28869546972333c0cd2066c0667019e81abe0d5e033c0359835d2322e18dd01894785206190c630a9e42b53f6d82002fda47eda856002b50c29137923ba4025e01638772c86fc46fd21ae81aec06c9036701021199c866a4667833580cfc06820357033dc645c045c5ed4812680c32d4ee0fd4b92642d504155a07c6f2033b4100108c4bf3f4437810e008d0046903b303b58100c3da042ee0fd35162e08b6433b219e5199e0cdb035a0359dfa9415a95354436c6daab2a4053f8e5d8633416d50b1a3331445b215800cec86795b6aa333c19b60d26035a0359d4eec1649f36c178408c48c6e5f5d2235c08c808ce063b031ec0b1a3ed75f843f3284d7a8f4820021021199c8668433523369199e0669066b0336c19be0676034a01a681a8c06b10352833dc0d3206a81f27815500b523f164537814e022fe8a7f208105b547ff8153952d00a7f0214041197e1685c5030a8168055f418c518cc857c68e1089602a00fb9d14de05381f780fbd5199e0ce6033b01a080d621167445b229180a42087e4633227184b3c34ec0d4206a402b8016a457dc15a83d601675482021a51188c0ccf069d81a84d6e416d524269232091581a511a5c8ccf0336019e022ce8a4602908319912cc896745c7bbe082c70a6e81f1c856a17120834d48c806944697234bd199e066c066d834dc0d4806780342816a0447804004204229f843f205b54cde21595094805d1178609668231231b97d48859802cc816681fbe07f402328233c18f43da042c68ce5109783ea707e7ae24815eefa9a0ad49b3a1f9e85aa6751058e7d1d0a1f373505ac2201058d13c2b8dd8200a1bf11bf486ba06bb01b240dec047542d102bb9082a15e216ae0b67437e21ae81bde1313161f058d13c28f9dc71baa9ba1fb53b96437e237e90d740d76036481b400d9c3e7d45ab822980a32243a08ea85a20222810a45c20852811f7108f4707a1c290d7406bc036481bf80b688b6742d114629ed02438d1bfe8701435d035dc0df80d96038a02d9d5b44518a1ffc0ffb03ff01da01f3c0fba03f903fd81fee3e4d1f23a17700b1a040047ff0f9280810a9ba07eba15a8c3d41a044a7416280bc23e4844178e2c1c41ce431eeccf7e90b1a05e1020029e747c42895e1eeb2333c0cec067e034a01a685178856a1f1aa10706b6ef7620800846242daa10210cd48cda466b0336c19ee069903540c8b80aa808b7422e2f7650892396c14728f77880fc10017c32882f041b01070650e32891a9538838200216d508108cce4334219a919ae8ccf0334833580cd80676034101a040d440cf7069f0259d645c09ae045ba11717bb288971cbc825390ae00ba605d382be90b4af7267b88858d1eeb2333c0cec067e034101a680bc204004231216d512cc89af0290811717bb0040843352335819ee06991eeca9d70746a046c5cb60155008f008ee024d214e00b8c2afa68bad40e105e116771070ffe066701a9869aa3dc85dcb237ed1aee07101ed101f014f70344a1e9f27c416cf390c0dd0220bc6f9ae0320bc2058d1e7a812c90d0486844667819b0199c067a033c022dd6e8c888f374106825917bc308200212c90d0486844667819b0199c067a033c0c8b835c211660878396c423f011d50b440a1f042b08fb84fd818a831ac3ffc7b103d59471f01c801d4c0e7e448f0c9600f0884fa1ec9216280b1af63a7b1e92221ec60eda9ec68ee9876d411500842f6260964921c153d3897723d040042daa3ffc0a620532053301cb00e5c075c075d03e181f5c0746448f0c9601f4e84fa02f08f5cc7ab4858d7ae1058a1eb802c983b941189084238f302a721f550d2886954697215a8199e06690336019e81a6e0d36033c0c8b855a6045c4236223b808f02aea2b581dca0800846247ff8f501080a04220235038d90e380735039d0247864b00e5f5ea3013e87a8e858d7a8715ac1c77058a027d3d439c488e479c4b8391d135eee0e0b6a8c6e47ff8f4750c18060d031f031f818fe0e7703b503b5c0e9c891e192c01f997a4e858a1951013e87a540b260ef50454021081649c76cf47908a804f9021081634654438f31c76aee3ddcb4ee983bd43ffc78680e7a073d81d100e920e97071b813e81ffe3d0803a0ae90877283d0c448b0123023ac1639dcb42c9839f49e74233411d61ffe04bc04d78f391121e3cf742c5056b479fa073e5e6c8401991721160115c08af1dc00e4296c24f3b879caf3b6645c8cf7466b019a81a9e3b1f1c853c2782c883ffc1d1ebce919e53c6987ff83a3d720a909e35d53c4672d3040147ff8f1dd0b143ca20ad68f305788e0e8f421081cf9772cb585037e237e90dfc86ba06bb01af00d9206ce038281c28182ca7521e62214a0742085a20220823ed104e2bda08c2a1510220847587ff8f11c1d1e858d039f2f2e008c2846042209375863723ffc0a503a1044fd027f8679405a20743a3a19357485b44a8221a09722c0655066781d210d68279f464322f9de48c3ffc091c0916024601cf908ea86c946cb21ae81aee0ddb070781c040b1a0c16430525980747c12540a123c831c850259d76c086824683a1458199e0cd6035a01a446548291e0d4c8d4f4667833580d040688034801ad8096084c159520265c523c3ffc78e4b3ca0747a1651e37cf1680b1c3c695e23a2458091804754364ae5886cb43ffc1d1eaa7c53ff22458091804754364a36590d9886ba06bb835e81c1e070174230fff1e2a216500b2a0e8f4210873e87ff8f0f8788e2a7c1d1f06fc46fda1bf90d740d77035e037fc1bbc070a72bb3b96437e237ed0d740d7706ff83778154cb99e154f0fff0247024580918073e423aa10840d928d965cb10e8f8200a247877800816769d068243422333c0cd80cce033d019e008b8887b76c905b5452301484645cb94c433d233dd199e0cd6034101ac41a9e096744b3218c9171e9fa6080085b54341234191a0e86844667819a419ac066c066701a180d3006a606ab01ad019ce06890349034d81abc06b80348834e81acc040859520ef95142e084f0523aef85092c3be005bfa14e477d28b3f05f38c9ed64fe8986462f02a18097484cc0ba90c6e4643218640cb2317e08c4846c443f0223c22ccef70523c10010b6a8cce035327b3863724c6530aa13120b6a8c6e433b219e5199e0cdb035301ad01ace32a40c608a76d18cc8c8643101109822b3b5184d78602d092a050926330ffe034d0355c0be82afe774a55e2720e86c146c3a1b117222329e035d01af01af40724471301bf81c2c09af060b218297752859103982eeac164c1c7a08a804f9763d0c6f42da241fc5b3c13e8acdc27bcad6429bc153e8694434aa34b9199e06690336033380cf40d36033c0ed91167c157216ce8b5776ed06fc437f21ae80d78070a75b506fe435e01c28182cbb790c150b6745abb89583b7226bddc141784502689af53c105e154f90ee742f0a9e083532353d199e0cd6033b033dc645c11660df8bb73435d3ada82da2d3c90b4465560df88dfa46fda1ae81aec0d7706ff81c181c4c070503880598c4ea41f7418cf165d0801040053c304629c7a2d9e9c8529958231212540a12180b4a4c21a091a0ca5e113af8333c0cd2046c434301a24109e6bfe0800b33b081108da62eb058e63510ffe07ff83fb81fde07f843fc8399c0e680ec703b201e280f9407d907ed83a597638852c024681228122e0eee423aa1b251b2c86cc5d2101ae81aee0d7a03d2a1b581bb60e0f038081c5813ec0c164305248682cc60f5a426b0e4f00f38bb1e1cc98fc69929840082f081635d0b4e99111b404761d8a2ec5813ec3bba244604fa0f393af007772488c0f38b8971d8283f19085204364360a1b110d740d7a070b02c9c8604e3cc75f49aea466d2336c0d5034d502c80ebec2c703dba13fc47e675ea89fe08fca16280bc29f7e1edcbaf142c501784b1c41784d624115075563ad845478eb780f38858d1c860e25c0f4ab8f31816220bc7106b33417f22cb4d147e5ad6712e38f302c681785407437fc1c4ce8e61f8cba4503ce21001712e04291cd1a1e95086c89af0360a1b091b0c86c4435d035d81aee0d7a06df837fc1c4c06e20382837781c2c1663060b23d692cc0a75202c505a04755e04084250812c10928049507b7214380888e86a19b4a5e1466d81aa1c85410010802846242daa16d918de85561d3703f19748a079c441f0e25c085204085cd1a1e95086c86684335233690bf209af0360a1b091b0c86c45c88819a419ac0cdb035d035d81aee0d7a03f4a345819ee06a806ff838980e0a0dde070b011b12cc60c1647ad2145810be04d0425102dfd0b881d9405c3a17e10bb2065202a921054888c10842cca879c466723369199e0cdb035881aa00b1ae9527488079c491183bb913ec3a4545478163474a09665466723369199e0cdb035881aa05fc820f707bf213f0f514e25c0f4ab8f303f4ac1e96f9aafe4599a0cb4d147e0a172d6b39c11f8d04014204ba328364a36590d9886ba06bb835e81c1e0701038b030597292182a13fe0c370c6d0b171c810d3553464e8a020aa182a0d6886b64667833580d04066a06a78d35511e4e82c742ab8f303f4a4d1108fc043546c3235dc1bbc3a1c05533a0e82c502c79d0c413a97392275a1f8c856a7409042156290eee5d09213d5d08447b89a241c5890d414940a509d061f8c856a02c6ba0482db21764740404355c7981b0521602a3a0bc28c6613ee13d214ec040142db21558163c05451ccd02a9d1bb686ee46ef21ae81aec0d7706ff81bd81bec0d86038482e1d086c8c1642e6817d4082405a415ed04015ce42e74c182c8594053b050cc154e84364377237790824042a06bb035dc0dec070506fd89d4816ce85820af304014384a38591aee0d7a06ef01b10086c882702c88aa784fb89bf82ca3994824a81424273410010b6a8496214139bc1fdf0fff02f50e6e91fde874c4847a247882ac3ffc736639ad47cb21d15123c0591732d0fff03c481fb90e94891e1ca39c7f87ff8e6480ec80f16074b2e6910a58048a048bb983858f399683052383d0d7406c90c2d847582db2151414ee2e1e08ea8429053b010d9284a2a9e14ec1676154f1426086b0b1e2cc1040142db23ffc731284920493039fd123c1c8912dd0401440b0e5ed122c048c0296011d50d928d96435d035dc0dac0e0f0380b97a9ca3b9699c9e0c16843db25c82ca0e5c140bc16d518dc86a6035a02dfd184c321a18de859402da2551c5b3c100108c4887a2033059102da22d9d16ac0b571c4aa42190d740d7706ed8383c0e020c164b30060a8200233381a3c124c08110400423122118108e04240723a39390e50872542848289d946c2918645ca68318cd05b6493c8c6f837e237ed0dfc86ba06bb81af01bfe0dde038503059590e182a0b6c896f425c2b6a0173c2e1e1ffe0e8f5a7fae3755fc884fc027f01a991a9e8e8747432333c19ac0676067bb23582d5016445b3ce49167283cda0b6a8c6e5c78a18300c1a063e71db0784477bab87877d43cbd1f4e87a244d781785642c1bf10dfc86ba035e01c299ed41b050d8886ba06bd038599ed4e4085fc8d4f20b6a8bbb05df8b7f8200a109421a43ffc1d1eb8fa53c106a643542e3e5199e0cdb0244819d819b4d5f66544d35608c48d4f5943a33580892487a5920b30a20aa38ac086b38dd43d323ce9135eb1a26af8b1d40318a1ac51ace8ccf066d833380cf4067918ec01ee909fc09f7079f26ba43e0c3ffc0aac279d1c5501d210b5438921aaca1494716a074059e42e2fd1c1e870a435d01af00d9206f006f3038980e3206fe023aa15545b44b8be45ff819790b00159a6820ceca18de8e0f438521ae80d780e26037f01929168c2d9a095c989a5c22060105c3a25dc9f042258650e328902a0352a8360a1ae99ed42bdc714829bb1a270c291105ee0d20b24322d14dc81e69501ca7c405b3a16d116ac108646bb81c0421c6042a194f04368364838985b4411d60b24a6e6135ea9f21ffc04d5052f044b97070385b1c2f8d13070d00ffe07ff81fe113743a5a1ffc0fff03170df3470ee0fef03fc21fe80fb407ee074b226e9be543ff870de8a5e033301ff81f760fe607fbb7ca87ff0e0d109aa112e5c1c0e16c70be386403ff03eec1fcce15e1ffe09ba074701d281d3ce1321ffc0fff07cfa26e83a2c3ff81ffe0f1f44dd0e7f87ff03ffc7098076907fb81d3509b40f4f56c20b2402c74dd1a08c48fff04dd01364136c0e7b03a421d090e8285aa02c709d685b080b674b1d011b10df88476035d01b25495c3ff81ffe0e3744dd07398637a3ff81ffe380c459b816701674078903ec03f990fec064403a5271fd0fd0b7f4437e237e90dfc858e035d035d80d780de6037b01c301b0e070a128e81eb1701a0f37525609d680f7cb5b504fb8d6dc6bd01eda09fc552a6fa8840142db214d00a6a07d642c7016a816ce86fc435d037985674118914de33f8459f0167867de86151a3ba333c0cf406b41a33046c8637a3ff81ffe37d4459b82ce80fe20fe643fb01d2938fe87e8437e237e962e606ba06bb03cdd1bcc06f6128e81eb1135c275a08f10d6d46b6e054e422e229b80878058e523d0ffe07ff8df402768df2a1ffe0e9e54dd8fda820021189693416d60800846242daa31b96ede8a7e02a0820dc0838041a194382dfd0a703779433b219e10cf2a63b0667819b019b6067a06af81ad00d080d6719520a76d18cc8625430b02e3c0cb2065802590b86c08d884761bc30a46c1ffc0fff1bcc81fe11f2c0e9643f4a1e7149bccdb61ffc378f4809219980e2c873903b483e7c1af406cc5257040147ff0de246f0a840e1abe073987ff03adc6af83e7e4e76d7aa1ffc378043b4a1d5563e21d821ffc292b5a7f81b251fae86ba02d524c4845ba22d90912322e433d2333c19cc3477430a8185843f416d518dc8ffe07ff8dc2c0e720769078f83e7c0ff0874d5b8a8dcf42c743746433d233dd0cf88cfa4667833580cd80cdb033f01a200d2806b106a78343c1adc054e454f2a76d6548053802b5015640ab40c6645bfada71b904422d08ec292b4364a1b310d740d7a037e01c59a79416d518dc8ffe033b233b90cf086795b6a8333c0cd2066c066d81a180d4c06b4067f01a241a5c0d6719520a76d0a9c8a9e4633214e00ad4055902ad02dfd1fae862002c7016a8190c8b67430a01934689404990d7f8f4f8809238990e2c86ba06bd01b040d98370c423f112f8858a92b87ff8dc152024866607132412874b4a46c6dca8eb707cb2d5656df207b25b7a298ec6daa0f77427e0f2e84fb813f81eee8f2e5adbb69a86372d7a1148c322e5adb819e919f48f2e46678336c09f806b106b703ddd3182da1a1ffe3667039a01d901d2cb68503f4ada600f389abb5adb813806d340f7e44fb8db190cec8678433ca333c0cd80cdb035301ad01a5c0d6719520153918cc8632429c369c8200216d52c74045c445bad86d111c0836029c0d7b5199e067a035301ad0202a8b7f5952011d80ba036a34342219b01acc0632461f846cc08ea85ae028c824394c9c06d246bb81b540dc89746309a096647ad226bc0c0207a54c0997ce867f81a15a9cc11284c7622de18dcb36d427e013f81efc8f6e531d8c8d5667635e8433d233e9148c0ccf066d81ac41adc1ab60ae086328200211890b6a856a171202a7948c80694434aa34b94e720ccf0334819b00cf406a6035a034d80cf0322e14eda58e808b888b7480aa20d8083008ee023c0d20455fc10050b6a8c6e5b278d8ad148c322e5adb819e919ee8cfa46678335819b6069403588353c1adc054e54eda31990a700b7f4623b6368200a16d518dc86764677219e10cf2a63b0667819a40cd80cdb035301ad019fc068406970359c6548054e54eda31990a70353905bfa1880190c86141b16a9cec69fe8439043b82379ad741d546bd4d5660800963a022e222dd0878088e041b011286bae35595af409cec6bd4b44c1af90d7fc08c485b559f2015390d2886954697234bd199e066903360336c0cf40698035a033f81a6c0d660342811b10aa832a414eda319911dc0478055f21715a9cc11890b6a8a6e029c0d7b5199e058e033d01a9808d88b7f423b01741af841ca513ee393e4e5c29441a27280e8341098a5135e259a0f2a89f70f2905b546372c7616374b33b0667833e90d2806b1066d8153931820d6e029c0321953b6862016ff0401443b811c411b608de03ac2d7380eaa84fc6b5504ae1a2601d810b5435c619f20cff066ec1d5a14dc058e1ac282d9d0df886fe435d01af00d920def06ff838980e140b0e42a3292c991724e69a8941001106e041c045ba1484645c930b12cd05b542a7214e03274d65208008462422e222dd106e044a1aca015390d288d2e4667819b00cf40d660236223b808f0058e1abf8bc800ec0a739220f0a6e02c70d6146afe0579579001d810c242e24054f291900d288c66466781ad195241bd50dec86ba06bb038981bf4d3ca0b54262116cf3560080105b5463723ffc6ab2860c0306831f81cee07d202dc01d3963a8356e42ee327a8318a1ac50d648d6646b3a333c0cd2066c066d819e819fc0684033c8d57c45bc459c2044bd590800883618dd0d2a035f83cfa18de8fff1a7fa1418141e0e5703e4811b811be07454aaea373d0dd086ea435d035d80d7806c906ff81b700e14124e0797217846a7a93e019ef09e153c6cb8743d0cd4d9a84431990a44259e0b6a8c6e5a0b8b7f82daa1500112c116059438ca240a700a6f05bfa15c0188c11360afd046242daa3ffc6898351208b3a19d90cf0a75a0667819b00cdc06710350834b80a9c8538053782dfd0ae004a414d8220e9120c10ca0b6a85211917219e9199e0682034a025990a9c84a428c904004204233394e7aa6a92423040042042d1690a70d0a208028fff057b8d369084a0e37421a21b051b0e86ba035e038980dfc0c6f42c713658200217705fc8b3da194f018291a9cb2874398a4af0614885f90b31819a4111c056a041b810603ee8069c02b2a1694de14cf18685c34a042ee0d349802c16d50bbc05e016ff0400423123ffc105e05e117f221a991a9c8d4f5943accec199e0669066b02238111e0837020c019d80d380cf702362c8b808ec045c44778ccc80e90856a02c70d29d0df886fe435d01af00d920dff071301c2808ea860a4b31b34298b9b21282da22d9d0b4205a5082da15950d74ccc268d4346f4200211890b6ab47d42b5061e848c82739053f072950d288d2e4667819b00cf406a6035a019e0645c29db422e258e8116e846c441b0106011dc04780eb6a14e016fe862002e89c9287ff81e690e90a51c18b9816393e3c10010cec069403588153918cc8837052308b787ff8c0b168be840042b516d2940723ffc68c2b44c68bf32a40b1d231990cf28cdb1acf0fff1a2e81d214a38d13a0ad4187a171620d38200216d508108cce43342d0a1199e066905b701a501a4e0a870a9d058e1a2527c782b5061e9a19c1bf11bf486ba06bb01b240d9c344219f8047582d10287c10ae59a60b6c86fc46fd21ae81aec06c906ff81bd808ea8b874222816888f2415a841a6a68c469726cccb1d416a867b885dc19fa212b86796d0460b6a8c6e4667219a919b492c646678335819b6067e034101ac40d6c06a8195202dfd18cc862005d30321912cc84b2430a1afa908d8cf213ae885b64637a1bf11bf486ba06bb01b641bfe0e26036e0cf790b940609430082ffc12ee064a428813e084d70cfe567b29d7e135ccfd6298886150613b3ef959ea4e687ff8988842361d02258c102208fc9cba0b6a8c6e59f202dfd0a82054e434a24a25199e0620035a0c86820021a99650e8ccf041b81a502a7416d95b542e1e679624c506ffb3cc82daa33390cd48ccf066b01a080d6206b60b760259d65480b7f45c78c668713121a8ebb070a87ff817843a043ffc5c3a1d0608c48c6e47ff816600b32059a02328233c18f4074959b4a15800b54336c19b683cd9672884bc19d40ca7821ac16d918de8c16430522fb80bec0bff02ff019294a602e1e0800905519c9acdd81eaea75a0c26a26b809420682466781a180d1404b919bd217e4099c899e451d8106045bcb8743d243ffc0978172819bb03d5d4eb409ae19bd217e466fa8ccf0338819d00d0c068a0218812e4133c899f4250028ec089c22de19be0682034d337582db218250b9424c5356306014c7905b547ff85bb0135c0b7f44b3a17200b8c6a963ac6cb4a0bb805e119690f36820023f3d0ad42e240204210010b6a8a7e19a609190394aa6ce034a234b91e6c8ccf03360bd2c1a6e06a6033c041f50ac48ac6429c0106016fe88b742e8924b82ee017845fc88f3646a72bd2c0cd2060a434e017e42b142d5c498886ba06eb837bc0e0c12bc3ee106a646a7a333c19ac0676067b8c8b98dd43f6c35debf926638ccbe13ecbfd61c1eca8e08c4b2b8198b0cc7d09ea3324427f09ced1ede0eae072732fd823121d501e740722197f87948f5103c9d653040820b6c8c6f45ef83ced0f7084fe5ea5040042312cc15108c0424039121cd41c9c84fe17a9217c4177c0bba17f2275a00d4c90ab130f3301197721d51644e3aba1e74b2271edf09f703caabf910b1a06a646a7a1aa1199e0cd6066d819d819ee0cda191705994116ea24b6461040042312ca8013ec0bbe17f2216340d4c8d4f43542333c19ac0cdb033b019f80d100cf706870336865ae04990d7fa213d3c3417c4f51c336919b606a85fc909f665a3104b638b046245df02ee85fc8858d03532353d0d50b28746678335819b60688067b8343819b41ba042250223c3ad0273b02362bd49109e05f135ff04624637216600b340fde07ef83cd90f6a84fe17a9246905fc885f1021b21a99109c0ccf034d02af90a94157a24b031ba0bf2182a0b6a8b7b64f52fe4484f166582db231bd0d8286c4435d035e9948416d918de86c14362247280d740d7a0793a37fc1c4c0e1624f704d60848a430c4c341461940434ed650a1a7a0d4c8d4f4667833580cec0cf7191708b78811853087ff03ffc15ac05540ab90be7193d05b5463723ff81ffe05be060b818300c1a060e063f031fc0e740e77076b81e480fa40fbf03fa83fe80b700c7707fda1fe50e9c8666048f026e815be3252192c07e6820021189112c04492033059109b18498016ce906e0b69083e08110a8f192681de9244605e11e7d045404fb0c8b10ad407ec42f08c7c479f4c8ed19ee8cd60335010010bc231d4079f222dd09f81ae10f8305e1079f213f009fc07c143dd21189645c045c445ba21e8089011b2243a28e708c50501447505e1079f2c750644c07ba427f1ea299088c7f12cca8cce43342333c0cd2068d03588c6fd1a3e063042848147809ca845504ef01f0509f8224a02c7284a8231219d919dc867958e88333c0cd20cdb03e0a19e80d1c0d67027e018c10a4004e5443d011b108fc11720924912f845bac761199e06b118dfa18c10978051e02910c7bc6148a62102c7103c82002112822ce163a18dd220dc0830083603e0a33d909f8066917a5834580d3806a50305216a00bf20565026801fb10c023d7e08008cce033d0c6e8204411890910048963850400433b219e5199e0cdb0667034781ace04084318211280a3c277a5e96060a45ff920a8523011b14d06bbc60cfc068d0358812605eda18c208c4963a022e221e823643f6c0fd2afe4107b8a654258cb17a139a0c65963548538170e0a978fe6a1265790c10d50d828d87435d01af01c4c06fe0809284a82db231bd0b840b8605ef819200c92279d0ee7af5282c7296a8231216d54e681d7318c5a2318142e20f64d7fa5339171e126608c48c6e443f011b10910045a42410c5fd0a92053e0e2ba18e0312c16d5152e8565429c017445bfc31b931820c864fe6a1858a674c5b062e210da0df891a21bf7058e142521bf10d7406c9206506c146c3a1ae80d7806c9037f011d50b446f8a08c48ffe07ff811b108fc048818a501d010f388e46079f81d541e76079e479703cdc4db6079a43330a76d41ee29950eb98c2c90a70058e506f0ffe07ff8a76d41ee2995061f8c4e01fb407e9537183f580e908f0e03eb03f5d1ef68436427e11ca82daa31b91ffc0fff139a075cc61648b6e02e2014e00c4a8a97432a818e0299c8a2f0657829e80b400612030b02e3c0ab8887e139d8158408b4888e186f8c3a1622c873c03ff2c3cc74f43ff81ffe3103073d839fc0e8a0e8e03a501d300e9a8e8743a121998129e05180fd2213d121f89b161b8f0401587c210980e4c872957a5010d1129e05180269263e0360c3ff861e60769078f83eed87941999874c3ff861d69012433303fdc485a24540f8130e91216af46856fb0de87ff81fe80e680764078b01f681d2caf444e399d62826b1c69821b21b050d848d8646c3a1b110d740d7606bb81af01af406c906f7837fc1c4c06e206d781ba80dfc0e1614908423c616630c303fd03c580fb4461a080285b64637abcc838fe0475585b046190c948492049383bfd0a22273e0b6c8c6f43082f2d979787648231216d53f9a8b7f4330014f80ba20c66454ba1850155e087e02b12120822d416d518dc8ffe07ff8bfd460f48bdb02f7019000c820e6e07fb21ff01fdc8e9743f521e990ccc0adf04dd015a861182ffe170f0f3a820021189109e04084667219a10cd48ccf0334833580cec069c067b811b1091008b74241012002b24100108c485b5463723ff81ffe302c460b831f818fe0e77076b81e480fa40fbf03fa83fe80b700b76031c83fed0ff2874e43f621ea10ccc0adf04dd015a85eac85dc02f08b8a95fbc884f0204233390cd0866a466d2333c0cd20cd6066d819d80d1006b1067b834380d502ef14236214780a4005220523011f8116e888e0224012000f8284fc17b62bd2c0be2060a42fc871a409740f5f4260a253c17fc0518024a012d923fcb6621ffc0fff1802215a40ad4073107ed01fa51f1c0fcf07a3a1d211fae89ba03330c01460322ffe170eae2a8200216d5156c055a0204233390cd0866a49632333c0cd20cd6034a01ac41ade0d27035b01539534205d2150f3002080104005800a41797f2410012e502fb15ffb04ae5fc7040057fb8b8ac0b6a8a9f5718146482002bad47e7c100108c485b54437810e00eca076a075fa22d90ad40676433c2333c0cd806a60697061cd21aa16d60800afde03d401e985d6c3d1e0b6a8c6e5795a2f680be20be705f30be710928040042daa31b91ffc0fff17da218340c1c0ffb43fca1d390ccc0adf17ab21770182caf524384a13f01aee07c146d78102112dc8cce4334224fc199e066903588347c5de2851e09dd040057d60bec15d6a3e3a080085b542042bda484fc10011ffc0fff02b4815a81fb407e947eb03e381f9e0748478701f581fae866617c4af8b87ff03ffc5e582f8142b4815a81fb407e947eb01fb01f9e0748478701f581fae866617c50758d7a94100109f80f7b4204216d519b4a076466d82ee88f1c10010b6a8c6e42042333919b48ccf066d81a340d6206a817b22bdb109fc2f6905bfa18300c1c2ef143dd21480272416d55ed00b7f45dd2f5987ff03fed0ff286665ec30fff03a70b8903a4416d51ffc2f5942ee02ee816fe8ffb456faf5297ab0b8901f9e7f360b6a8c6e43060183558ac30590e128e1646bb835e81b5e06c422c31ea11c1f0ffe07ff838dd15be1ce61ffc07fe5e790f5a47bf2253c0a3004f446e321ae80dac25be1f3e0fe607fb83d790f8085183f49040142db21248124c12da080285b6429b2f2d8200a21dc0b1c16225d7010025dda1c5f0200216d518dcaf0b45ef0730c130e8a3e0985050c35ff0ffe07ff815a40ad4073107ed01fa51f1e07e803b003f580e908f0e03eb03f5d1ef6866602c70b840233c11d60a4418ca080085b54204233390cd48cda46678335819b60ce6033b01a200d5206b1068701ad80d501aff42900abe114de2ef1170a82dfd17742e13532b05b54637218300c1a18c20800846242daabaf108c8046502448bb105dc68b6f5d83040042daabb7d0b70bb060800846242daa1021199c8668433523369199e0669066b0336c0cec06b106b78bb010d6006b6035401171177c0b8f023c04b1941ee14ce14d086258200216d516dc1654033b019f808b8887a09332e5502002bad11f2e07d007c7215a85c4810220b6a8c6e5752a17b80c80063a03f5215a82b808ccf034d035181576855e453785a09709810010b6a8c6e47ff03ffc5cd88c170306018341cee0ed703c901f481f7e07f507fd03fed0ff2874e433302b7c562a85dc0b2a0100108c48676034401ac40c60851e029001488148c0986445ba10210cd0866a43348335819ee0d0e0236212e908fc04800224071a50f8285f902c7013f00c14ae1008808e0f8200211890b6a84084667219a919b48ccf066b0336c19cc06760358833dc0d6c06a8023622dfd09100bbe049781171532a21fa080085b542dd02dd816dc2e2607c703f3c5c580bba1718210210b6a8c6e4667219a919b492c646678335819b6062002e9033980cec067e0358835bc0d6c06a802a72a654190c8558157c0198041b4327a0b6a9ba0454f21748963410012ca81a520f348754079d03cf80ad41ba042daa336930f48cdb05dd02ef88f1c1784135eb21a0ac22aee2c7484880447819d9120e8ccf19f70bbe030a85c987e7a15a8e3349db02db452b918de86fc46fd237ed0dfc8dfe435d035d81aee06bc06bd0369c1b7e0dc606ff838980d9c06f60382838bc1b5e070a06eb0b7c9143e0530428d01929168c52960b6c8fff16dea1144114e2dd042e00b6a85ba685110298214604f880e7a073f01d100e8c0e9703a7038d81d1e874843a0a1cf90e84858d04fb013582486074042f0a8b08637a192917f69e2e0b6c8c6f45c3ab6dc0c94a78b5424832e818ae060004df014c109e4847a047d0255d0a780af6487e14df82db2b6c0170eadb71424826f96dac2d180a229d5218de864a53c5a32e818ae279a0c582da804f3a26f950928b465b4b05aa02ff1ab182db22ebc0bb4182a0a1c2849422214f58637a2d9d0b688b562107040042312b5ec5b08046c4b1d28fe82db231bd0d9206d9036f036fc1b8c0dff0713011d512ec09a64278a2e1d0c0009be432521438187405f54ed5040042daa19e919ee8ccf066b01a080cd40d4f4f6b04004231216d518dc88c6023b0213c142e0489045ba1171111c043c043d011e010f62cd6567ba1a091a0c8d074667819a419ac0cce033d01a180d1406a606ab01ad00d1206b80348810214496082f159e820d808302d0102622261909280496025d22dfd132c0bf60268217400ba88a26028f028b8187e0c86464b032790c242d24169ba423d1efe87b84707a27dc0d74b40e5a380f7a47b3a27dc0b1c2d034d1f01ae80a6087040707893114b1a8b5705ab0181108ea8e0e46bb06ca8200a21d80eb08eaf44fb8b40d09d286ba0dc3059116892416d16ae0b56035d011d50df80e0f09c405b485b3a1bf11bf686fe435d035dc0d780dff071301c643c308dde0385040d82cc0305a1b4e0dc64ba305b5463722f9c17cc0c8645bfa17e80ba88656032c8a478200216d518dc89664d5d020d808108cce4334219a919aea5e10667819a419ac066c0344019d40d0206a2068701ad81a7c044e44a7212e80ae0054205d30261915f48be702d30c8682002b34812cc883651fd0ffe07ff81a091a0c8d074667819a419ac06980349034d81a740554056b0157917ccb25e0800846247ff03ffc0ac02ca54341234191a0e8ccf033483358199c067a034c01a240d240d36069d010210aa80ad60b1d011b1109e0a17164ba2f98092c13120800846242daa259935f227f3020421290106c163a05bfa22dd1a9e8489243f046244278122408b88478043d814e455d410010b6a8676433c2333c0cd80cce035301a113dac1644b3042a3c0800846242daaaccd0ac02c6842030203810de04380234011a40eca076a045b219d90cf086794667819b019b606a60342034b81ace09664d7c82dfd174ca7d20800846242daab0150a620532053302df81f0c0fae07db01f78080805b905bb815390d288695434b234b91a5e8ccf0334833580cd80cdb033d01a000d0c068a06ad01ad019ce0689069b035780d22067806b301a1412cc89674c058b0bd12f604be04bd012e9157c89971619811b10912ab5218dc84880523a325c946411891ffc2c2116062213c12fc046c42440b058116e85fc0240011200902b03608c48c6e45f3825fc190cac1602362122408b8887b030c94ce8231231b909100a2f045ba291d0890048006570267c4a742619157c8a3f02900abe108b88ae618cd04004231216d556b82be2448f812440f040f0f0403816f012ce8682468321a110d0a8ccf0334819b019b6067a069301a240cf00d2f15f2011b14eb80a87054f215390ab2055a0985084f050b84c095bd8af7518dc864207ef29e082002118918dcabba428203e5c08c808ce147a0a2f15788054e429c029bc0ab2055a15c22a9a4199e09664667019e80d4c04084252104695e08259935f2adda0d048d064667819a44bac868905f310738200216d518dca9e045ed02dbc0c742bab55bb025990d048ccf0667019e8567a10220800ab844667833380cf4040855c8a33b90cf086794334819b019b6068906af01a101a5c0d670c0582a790a9c855a0537826190c32052018cd04004231258e808d8884f050b81224130c88b74344a20d80cd20d0612cd0ce6033b01a200d280a9e42a72156814de2af8130d046242daa31b90a0a0bde53c104004231216d518dc8ba7020e05ca008108b7f4820033390cd0866a45ed02f78199e0669066b019d80d100d27067b82a1d4eb8046c4427a8bd82daa31b90b7c060c030683fe856a68ccf035886318200233380810ab3404b32602c309a093f04a301ee91ebe87c144fb818040a3004d4436f21ae81b9e07040707896342984100108c48837020e025990d08866c033c058e958c4444c342416d518dcab1445bd816f80c18060d063f031fc0ed407ec42b50100108c4ab16054f21a511a5c8d2f4667819b019b60cce033d019e00d0a28ea0811046c424488b7853f06f24318c10010b6aaa9215770abd10d048d06434221a15199e066903360336c199c0ce70344819e01a5e2af542b509ec9153e891f0248829bc55f004c1455b84c0851f81424142ea7d60f0caa92080085b544b32602c35f20490559d04004231216d50a620532053303e181f5c07d542a7215a80d28869546972333c0cd2066c033d034dc1a6c06781569811b1109e0489055d211e022e41189091008b7424001208563410010b6a8c6e5552215a84f6e9eb005ed02f6c0bdc0bde0320018e85558841c0204233390cd48ccf066b033980cec0688034a0351819ee0a9f45378aabd109e28e620912aa144c32285c2d041001153c86944667833381a6e0408420c8ac787c701fa81f9e9ffa080085b5463722e9c083804084b940333916fe8ccf05ed017b80fd4869a02b5055e8200211890b6a84060407021bc08700765075fa22d90ad40676433c2333c0cd806a60342034b812cc9af9054f22e9c5bfc100108c48ffe07ff8a781108c0424046b038d91c7e072d039c21008118e046614f0a108453dea97e14f62a7a1a0c86844334819b019ce0689033c02619147e050953eb05b555068a90d0d4c8d4e46a7a333c0cd20cd60673019d80d0406940358819d41a4e06b604b32602c53b68ba61522022d910fc8a6f02a7268e054fc2768227416d516feaa23151ba1a511a5e8ccf066d81ad00d0a29db45d3096682daaa7d1174c0c4702e9025994fe8054e4341234190d088a6f0667819a40cd806740673819e0089c087e116d05b54358a1ac91acc8d674667819a40cd80cdb033a0339c0d080d2e033c825993016094705d3811380a9c88b64537887e82daa447853d60b7f453f831180a9c8a9e45378156453e886b246b32359d0cd2066c066d8339c0d120684033c8261930160a3f043f045c94eda18c90d6886600667a9ae85f30125835f29214098506a646a7a333c19ac0688035881ad821c2850c05f3898693cd8e3b94580a3d053b2a6fe150e85d2063724960319410010d4c8d4f4b942333c19ac0420034101a200d5c06b106870602c35f209664c26810700974054e454f229bc0ab2055a04c3214800a187a7e1ffe299b43a4a3f3d0b1c05aa220105aa05b3a1bf10dfc86ba035e037fc1c4c070a520b089602a00afb82daa1a080d5c06b10c0586be412cc8b7f45d382e980a9c863145378619939ea438517cc050c06130198064f4a5a508421aea46672333c0d62a63a0b6a8c6e4963248d0190c86560310281582c70100551f6296f544e8205c51fa290913ce8a60d41eea5fe1ffc0fff03a4256b07ebc3ffc207a86fc46fda1bf90d740d77035e01b241b1c0d87023aa10d408820e87422888be87ff81dd80ef0073e43a804e814254a5913ff416d50a9c922b053fa5d982002a4110d0486844667819b0199c067a033c010210b1c04004231216d55234a7b80b1d011b108ec0489045ba1171111c0837021e021e80a9c8a6e029c02dfd0ba0291b0200a16d90b540b67437e237e90dfc8dfe435d035d80d780d7a0364837bc1bfe0e26037b01c281bac291e14908a4b10a680536161d292a139704758200a16d91ffc0877076781da50af28b8745cb121a83d92557513ee3dde18de8b3602ce0aef840b840182d502d9d0dfc86bc06c383ffc522404350e7d0fff021a89e1c4fe80e8747432114413f404424e9f0ffe07ff83f992b581d2a21c6486a080085b54d7c8259916fe84a413f9840887ff8a1dc73dc3ff81ffe0f0703e203e7d0e8a95ac0ee3040042daa1a511a5e8ccf066d833380d4c06850d7527b584b3220d8116e848851b1087e2cbd040042312a35d0d0486844667819b0199c067a033c010214eb811674244846c8200211890b6a9af904b322dfd09480a7f05d305bb00810854e4667219a914de055902ad0333c19ac22604344033dc1a1c0449025d011b1142e261a080085b5421082a7d153c853812eb2333c0d04096645d381070f36c15a84f6e84210d75233390cd08cda4667819a419b6069406a301ac40d6006a802c701005513a08175139040c08030ffe07ff8a2590fe487494ad6077587ff8a20c1cf6074503a509bdc0e7c8fff10a8883dc1d0e8451023021b151b1c86ba06bb81b241bf6a05e1ffc2877143f23f992b581dda1ffc287a07cfa87888f711f98ad601dc415eea1d21ffc07694ad6075087ff0412c50d80779507b81f0108a209fa232715ac03bc083dc258ca81d142521bf11bf486fe435d035d80d7806c9037b01c141b0e070a021b2a15d08fc08da4e4d05b542db2a0dd08ea8a6e029c0168808f20b7f457b217404ea413e1170f107116cf0c6f437e237e90dfc8dfe435d035d80d780d7a0364838980e0a070a06eb011d50c94a78b428710e482daa31b9152e853e05bfa189517cc0655031c0a0890df886fe435d01af00d920d87023aa10d908ec084e02d01d6d8637a2d9d0b6885a113dc906e82daa29bc152e853e05bfa1258e1b416d10b4411d616fe861518cd0ffe07ff81e950e82a7a71e9f040047ff03ffc4fd027fe07a303bec0e4807a543a0a3d3d0f520f47448f026e80ccc9eaa1ffc0fff04d789edc0fd2874847eba2478137406664fbf27a118dd05b5466723369258c8ccf066d81a080d501af904b322e985bfc9f91135e27b7137187e987ff03ffc0f4a8741456f8f4f820023ff81ffe27d807a303bec0e489ebe1ffe09af13db81cc40ec00f0e03eb03f680fd00f8f03f4a3f580e90a7a6128e016384f880b6742da22d593dec1bf10dfc86ba035e01b241b0e163d08eb0c6f42d1016844f1a98650c9524aa3575040053cd05b58d7c8259921202dfe080096750811062a354f07a543a0a3d3d0f520f4742b5061e84f04279b0edd0c6e53c429e1c13ee07b44b26218e13bd4526117cc652a08fc08da4e5d0b262b59056a0c3d010212cea86944697a333c19b606a6034286be412cc84a416ff07e807c784758847816d90aac42961ef6a74c3575165d08d9040042b5061e84d18a0d34244034b90810866c0447819e045bc16d53016964c434121a112a408cbf0667819b00c2c06a606b302dfd0c4018ca0c1285d5182d053046e7a1ba10d740d760364838bc08ea8b460ca90cf74cde819e9199e068244790488022488b7833b219e1199e066c066701a1111e417d44890305a0b6c8c6f42ab10d385b3a460c45fc653118dc868243422333c0cd806a6035a03598356c0c864311128184fd0140813fc050028c3236f0b6b06a616ff04fc027f07b1863729cd0402a866003260c6682daa31b917cc0be71002a7f4c944c3ff81ffe272647fba1d310ccc0adf04dd13b287ff8987d09ea0a570296814940a5026d342b489b5c4dc6a712534609b6d09f82714456f89ac0743c3ff84d601f021ffc0fff138589b6d0a000779456f873e863723ff84dee8adf03bca27e813fc07c043dca51f135d48420103b2407d0c700660030a080f8142c0b3f3b9d0c6e47ff81cf913f409fe0743a3a1928f89aea4667281d926868ccf031c019800c28203e050b014e0267c773a1ffc0fff136f01d3515ae1d221ffc0adf02b60fd787ff03ffc0e808adf0f3d0ffe07ff81fc915be1d2616ae0fff134589ae14d341d261ffc0fff0210861e841a686944697234bd199e066c066d819c41a6e0d5a033c01a14447821fc021802b190ac8853e17f526a1535203ffc4d4c84fc1357a9ac04d341d220ad49ab61ffe269a1d0f26a7466724d0d40ec8ccf06131dc591e98c6e87ff893fc3a043ffc4d1824ff0e91269e42570846d34143ffc4d1e8500039f21638262652b2086a86c1436221ae81af40dff07130385821f89a364d003b6e0ad475ce2cc6182a0ad48c661ffc0fff125e81d240e9aa6264257099fd3414482c33d43ffc0e7c89fe2b5f05b647ff810844c820e8744fb827ec114c0e86532701d09135c058e05b3a1bf11bf48dfb437f21ae81aec0d77035e01b641bfe0e26036e0381c0e140977090d299700e8293e005eba1754d58c11890a12180b4b2621a091a0e8cbf05170333c19ac067a0348811b10912291e0aac0601048721b410da28da6435d035d80d780e06070781bc40de898aa1ffe24ac03a1218040c5c26353ae906794d9da336c197e062206b3863282ab01bf11bf686fe435d035dc0d7806f006f30381c0e1405552321067e03410126825943ff81ffe074d43a0275d10df8a5700dfd0ffe07ff892684a38074903a6a1d210ccc05ac056b898451ffe215104fb073e8200211891ffe055612e821354225c84d904db01d090e82a151039f2108423c425e10204261350d048d0643422333c0cd2066c033d01a240cf0046c450b8213c091208b7422e220dc0878054e454f2163814dc055905b3a13111bf4849406bb01af80d80042c105d05b5466723369199e0cdb034101aa02dd81af916ff064a45ff9e188200216d5199c06a6098f040884ab84f487ff8973442a21cfa08028fff02ab096b9146c051c028c81d091d0ea4ac03a0296c90d740da70378037981bfe055502b4243f024148ace42ff01c251aee0daf1209096f837e0383c16cc85a14a6705b64637a3ffc0aac255952ba01d0108422589435d035ec1afe0dcf037e01c101c1e053045b3a2d99143c050d0216015d00aea258d42ff02ffc0c94871446bb81c04170e893e105d05b64305218250b94765218de8fff02ab01bc01bcc0e26038c815544a3a0742525583a1d4af08a1e032522ffc18ae78620a608dd646bd037f8eba495ac0a608dcf437521ae80d780dff071301c28925428780a1a2560435d01c101c1e253345ff818290c128bce3b290dff0713043f02434870946bb836bcd8ac31bd1ffe252c03a0295090d740dff0713043f0243487084384a1c291aec0d77035e037381b5e06ea037f012e10a60a35e16cd0c6f46bd81b981b9e06fc0707814c116ce8b664653814490ae805751299a2ffd297c31bd0c94920a493e07148304a2638098c20ba095c04211262810051ffe05560378037980aaa251d03a1292ac1d0e8409045324fa830085689251893950ccc0adf04dd047b816ae24f203ba23f3c4a12079a526221ae81bfe118646d7a35dc1bf675d2084224ff451b014641eaca4ab1ef708a629590ccf03300185091ac93140da0090e42c71313908d043682db2369c1b7e0dc604df013c513cc8bb612af0c6f421aa92f50d828d87428e01ae80d780e26037f019290b422d9a23c4153a1ffc07f207eba15b00b5824dc452f0404920cc10d60b6c85561265844b8086aa4bd4360a28d80a3806ba0378037980e0c055502b422b390bb2301a1ffc24b3125ea13601ebca4c3435d01bf0eba43ff80da0090e51bb02298495a1de60aac0435493721b05262686ba0378037980aaa0581159d0ffe0293028d80a32249e47af21f010842194c434121a11199e066c0667019e80cf06ba609f409f60897092790ccc83321ffc0fd743bca15b08a1c3ff81ffe056002b508d6c0fe4074d522aa32f8149e0a5e0809219881c4c8e27438aa1ae81aec06bc036081b140dac06d1036a036f80dd806f80707036d848baa4785226827d832681de60b6c8ffe122b01de54632079e5216a2d5c0b8005cc0301012d548c488a602548479837848c3f0963018c9394a9b6d1acd090e4229064ec095a8976134f040147ff091580ef2a31903cf26c5c25c42c98c9a41639225438990e2886ba06bb81b580e0245b20d74373e1ffc09f60593077991e2a2d5d222c16d9172c05ca0ca90c6f47ff08f3848228a360242014700a3207c0521801e7946320779423021b151b1c86ba06bb838981bf620770c95242d45e7827b9216471ccf4f431bd4850064a464b23a887ff038991c4e86ba06bb01b140dac06d4037c01c3808c007794ff60906438e679b2080285b642e0017300c5a04b54de121078256c31bd1ffc23c903bca8c640f3c862e04fb08fa4404a86ba036081b581b9e06fc0298216c9194e0c6f47ff0243910cc86d1436926f4c1aec0d77025aa79151c4e0dda037c817100c94865511f606d843e0412a418ae11e6378523de435d01b401c4c0c6f47ff022980f80a3df0ddb064a832aa36b863723ff80d8208664de9818b83c8a85c4045301f012686239c431c235f91dd86c582db21754603c3ff80a4c112e518c81de5478c86ba036299348368237687ff08ee90a4c112e518c81de5326886c545ab8227c0d74809616ae0ffe11cda3258475023a946bb836381b5e07010c9a01de5463209f603cf245b0376a1f0245bc31be1ffc0484028c81f0113dc207611ce01de508c08d8e46bb837ed03bc7fa0dd9c100518de8ffe11c5a14700c948e26435d01b040d8a06d60433264d00ef2a31911ae079e87ff08df90d7406c5036b01b981b9e05304c9a01de54632079e51ae84b88637a3ff80da00e2603252195446d60779444f890e82daa29ec223c10f74940214e019b492c6466d831188f1c3ff813ec090e445301f0137361b9f4e52a29f840ec97280de49ab68dcd9ca58653824e8deac209825c43ffc0ccc2219519ba44b91374074902c908c640e7ca33f05ab88d350d748c9218de8dff071308d1c0c94a31c35bb05b651a1018d9329a061a170f071246bd01b20c9a4303c21c68dff435d01b140df8046042428b6787ff8889c444a22c203a0216484632073e5195a438d1bfe86ba3301225a118f08c910d740dc606ff83899182c1b140df80e1e0230a16c90aec18da46380c360c6d071246bd01b20c9e4100108c48421027c861e841a68694434aa34b91a5e8ccf0334819b019b6067a067f034d80cf006851122046c8231216d91ffe0b87517281cf9084204f90c3d0834d0d2886954697234bd199e066903360336c0cf40cfe069b019e00d0a046c51258892109120e87451b022dd12ac062936070c6f516786b6c0c94a2da4388235dc0dd20dfb02982329c2d9416d918de8635431b217600ca20c9f0298218210dd486bc0e150c6f42420147008c0864a46c721b211aee0d7a06fd81c480b6486500c6d05e902c9016d918dea2a0470f21c410e2286ba06bb81af01bfe06e906fd81c240db004b844b7a8aa00b64893b05c3a1768126e060843291af782db231bd090c105b4298232980c1085da22d10c6f431aa18d945108b5a024308a4444ca86d646d7a1ae81aee105b437481944298431bd1bfe8701435d035dc1b9e0714029821944325416d918dea271435d01b581b9e06fc03820383c0970a26542d922e7c0e02865006bb81c500c94851c065b814c1126e1d940c110c6f46ff8389844ca8daf46bb837ec0b648650032521470186c69360b6c84b844b7a2ed8173e2e1e0cd08cd74334819b00d440d3e35b90c6f42428121808c086c546c721b210d740d7706bd0416d0dd2071202982194431b413d8d7241bf122e037ee08008462511e03b79091208b7422e221e808f008ee0204220d9117462e0200437ec5b3c17a4239e1163435d037fc230c8daf436c235dc0d780709038891fc82daa2599096489af024d214e00b8c2afe1ffe0749456f810d50d828d86436221ae81aee0d7a06ff838980e200e1623f904004231231b91ffe21f142cc816680e928adf04dd047b80eea89f610faa1a511a5c8d2f4667819b019b60cce069b819e00d0a1665021aa47281e6c84084200229f8158c8419020c025990a4222de394a987a421087a8879b411890b6a8fff105f08348423c2189039f275cc4232112e03a0286c8394a8cce4334219a919b4987a49632333c0cd20cd6066d820fc0cec067e034401ac40cea0cf7068701aa008d8a0f7024483a1d089c0519022d210f010f404780477823b81d0c9d6d429c02dfd09321fcd431006bfc0cc01dce43a0a1848126c050d04eb214c10dc48d760dd1046247ff81a510d2a8d2e4667819a40cd80cce033d01a180d4c0cfe0344819e01acc16650236285a409120e87422e2146410f404780477823b81d0c9d6d429c0126435fe07414286814c11b9e86e9435d035dc1bfe0daf24870fff10b3a1a511a5c8ccf033601a981acc0b5705930227c398886c546c721ae81aee0e260374837ec0b64a1690743a146442da84d508952136423c41d0a18dea04d42982315cad4c6e6d356c6ec60b6c8fff10a6044b80e808b57044f873110d8a8d8f435d01af01bde0dff036c043f012de84b848b4216d9176e0bb637850b5705930227c08c0918316cf04004200a11890b6a8fff025704a2c08108cce433523369258c8ccf066b0336c187e06880358833dc1a1c06a8107b811b11d0e8519044f073110d8aa04d435d01364136c0da706e3037bc0e8284f4450b8213c35fe849605bfa174012ae841e05ab9bc2856f826e816ae04354ebb0d878200211893ae604210c3d0834d0d2886954697234bd199e066903360336c0ce8067a067f034d80cf00685023626ba4091208b7422e2113910f404780477020d8157e89664259214e0d7d46ad903b411890b6a8c6e4e52a33390cd0866a49632333c0cd20cd6033f01a201ade06b0067b834380d6c062542362321916dc0a17042782cfc0cc00c9e4d7fa185024cc31bd0c948c570f0c26f0917f62a3a25166e821ffe04fa04f7027d8225c20c9456f847203d443b6e1d0e8740439f22278398886c546c7a1ae80d780dff036c124387ff817c440e68526051b01210090c051c028c882c81d0e89ee414d05b6456f810d50d8286c4435d035e80e0c0e16060b218250baa18120b6a8c6e504b082310d288d2e4944a333c0cd806a6035a03598190c8620065f880185bfc31bd192c0be70325238990d7406c103628809115be10d6400a2083456f810d5239411ee076fa3b6d408a4a5e18de8fff039f273110d8a8d8e435d035dc1c4c0dfb032522c980b4216ca18dc866a4dd592c687ff87b6440c484d508952136409f4203e03a127fc440c6073e4e6221b150d7406d0272f11e2400b05b5463723ffc405e0740427d07fc4407c1297461f881141d0ea04d0e62080910e7c8be61002a1a51199e1eb03fa106c546c721ae81aee06d006df837180dd2810218dc86220a38a3219337c6baa13cc918a137d05b54637217c80c980660063321ac51acc8ccf0336033380d4c0d2e0d7505bb45bfc3ffc3fce84bc0ffc0809113dc09f60743a1cf9113c73120da0243a18dc8fff0ff8873100e7ca01543260198018cc8d664de4a19b014fc083f06970a9e82daa31b91ffc2005434a21a551a5c8ccf0334819b00d6806ac06b3032193ff217d20b8a319a40048a7e041f8a9e82daa31b937921ba04335233580d6c1fcd464321714a6741b151b1e86ba035e037fc0db010fc365d0fff044f81cf9114c0e874ddaa31b90c7005f236c30a7e37410fff03a0a2f9c17cc1f1b4fc327e1c3f781fc30fca016d518dc8fff0e6201cf93f9a8a7e041f87ac9153c8694466781a980d680b7f43100c868200216d518dc84084b9406e850cd48b7f466b01880dd4c1b151b1c86ba06bb837fc0e1210fc0c11040047ff8181417fc06000fc687e543f480e8749a18102114fc1bb3039f22d5c164c04604362a1ae81bae0def038682a380c5a6f0a18de894f04b7a1b591b5e86ba06bb836fc1b8c0e260374813c50c948530450f09be87ff87d3108008fff09a18102114fc089f3e6504a804b7a1b590d7406d9036f130387ff9f3e87ff81d0909ac1f76487e21c011aec06d10f9f03ffc16ae090e44530227c1d0e9bb50e7d1f6b435d1f5982db231bd196e05d80c0905b64fb6018110bb06f0a3d4031be0b6c86d603730373c1c1e04b844b7a14c10c1085da02db231bd1276093a05c3a14490e008c8721b10fff03680369c1bfe1f3146d7a35dc0dd21f4b05ab824393e86934304530e8787ff813e013dc09f6074323a1d0e7c889e2315040047ff8102114fc1f38427c027b813ec0e864743a6e5c39f43ffc16ae090e44530227c1d0e9bb30e7d040042daa31b91ffe096f48b6024fc1d0e89ee09a18289c3e3804ad42e80102116fe885e06a72353d0cd20cd63c091f0908031efa0f82a1ae81bfe10fc060b21c210e12870a46bb035dc0d780dce06d781ba80dfc04b84f840530841d93978637a24e83d86144a0df80e0f0304a305921f88bc70380235d81c1c060445ad1d748f7a21ae81c1e0c16487e22d5cf73416d90db206de06ff8389812ec1d7d487e02ff82cc68b874384a35dc12766c1218de8dff4380a1ae81aee0dcf037e0383c0e28053045b321825194e598615be09ba3da90e1646bd01b10810431bd3d8284354360a361d0d8886ba035e035e81c4c06ea037f038580a608609430001929194e0b5716cd1ea34f52841280e0c0c6f421aa361d0d8886bc06bd01bf81c2c0609430221970eba44b182512724e080086a643542333c19b60694066d0102125160a7e0e498edb82db21754e1e4415460b4469021ac4688384c32dcde14186463343ff81f3e0fe607fb81fe13ce288da0f37a2a3c3c921e8a4317016d93c8a86ba06f7837fc170e85d605d71cac82db218b83c8a86ba06f7837fc1c4c071905c3a17540bac0bae05d787861096a8dae46d7a35d81aee0dce0374837ec0a608a1e02881bed8f37a18b8f37471e4e42c2a3cf2ac5ca05bfc10010b6a8ffe0eb12247c3ba60ffb039c01da01f3c0f9f07dd01fc81fcc0ff607fb81fe1392a856e02b603f5d3c80062e02db279150d7406c906ff811d5170e8baf025aa36bd1aee0d86373310124332838990d7405b6436b03818096a8baf17ad05b647ff023683c040b8742e8017540bac0bae05d7812d50dac8daf435d035dc0d9206de06df837181bde0e26038c836180dd210120e5503d79395805304f0c228780a2009be03dca3d3d09e404f8026b01f01144e785618de864a482d865e8200216d518dc8ffe064b028780f72892f05bfa4d0c1a9c8d4f4204219a419ac085e0252834580d6c71ae080285b646ffa1c010e028702435d035d81aee06bc036081b580dc206e606e781bd41c0c06d1036a036f81c1c071a036d01c500dc004b5480902ebc17ac9d3a0603821993a7805304200a31bd081208270209012b53bb01dd70c950b5a3ba90c6f43288329cec04313c32f42f1c3b821dc40ed7076fceb1c31b918cc86b143592333c0cd206b4035c032786434198091ac2b7c1fde1dae3b7307ee456f9c9b8637a19241fde8adf0333046a8847c43f11bfe8701435d035dc0d820dcf06cb01c502024155d395308df0238023683af20fef0e1da37fd0e008701435d035d81aee06c1036b01b981b9e06f5037d01b440da80dbe036d01c50096a90120ec884358637a1558194c17e20c0a04014637a21990854097602048209c08241d7d0256a14640a609d7c08ec014490ca2057a457b22bf8dcc428d84d3c31bd143c1b960c950adf033304ec8eb1c1af00dfc058e16cf0a7b088f06f59153c8c460963166582002441d157e8a7e0b2a069a82daa2dfd093286a64667867e882590fc87ff0756d1cce8736039c243f115be412e0b6c8ffe0e4422a3c394e85690e74237fd0e008701435d035d81aee06c1036b036dc1b9e0e06036a036f81b2c06da038a012d52024093f05d7855743a5687ee456f8fe6828c81024256c100518de894f051b02199137e053042150104812ec09a743012321c0a248c3709d3062e05eb22b7c15b40605030303fb81fde07f9076381e280fb20fdb03f4a72a508fc1d00429f02199109c1cfd02002100512ee0f5a4e7782fd80f4a8409026b012b50a3205304284013110d108ccf066703558081085d4442f01880e4942199109c1cfa451b0269d085425da0800840142daa25dc1eb49cef03d2a102409ac04ad428c9cba8637a13210a1a0510029203db936ee192a0b6c8ffe0e1a070ed0ad80adf07fd81da01e3c0f9f07dd03fd81fee0fd745c3a17400baa05d605d702ebc096a86d646d7a1ae81aee06c9036f037bc1c4c0d8603748404839501caa07af27308e54c2c9823045950344410010b6a8ffe0433210a81e9e84d60e56014c10a1004c4434421a25199e0669066701a980d2a040845bfa29f80a702a5e090c0484378517980dcc8475842708668e518412ce1dc599425146e820b6c8c6f47ff0412c392a8bdf07fba1998e20c3ff81fcc9c344333037fd24e271fe0b6c9c8c389b1665153d0d370352035580aca85d4462305a882db22ebc096a91911b5f1c764e3c871f0209605b647ff02e1d21f805e40fcb0c6f459b02cdc5b343ff81fee85ea0fc90ffe056f815b83f2c3ff80ff085ea1f8d040142db231bd38968bdf0e2a21818239440c2190c8bf709a10681068b012982684118918dc859802cd01d840abc9bc80d3504624637214100a0a075903d02261d37901a220d340d4602d00abf8200a1558126e082605f7a219936341c1620962e1e0d8a6e9a363286ba036481bc01bcc0def06ff8389820241c38387705b64637a43f115be05f0082a860987ff03fbc21f81fe2127470c60d9c23ee0b6a9bcd16ff0ffe03f8843f07f3416d91ffc05560df0843f0170e8ffb039c01da01e3c0f9e07cf83ee80fe40fe607fb01ee50ba005e402ea81758175c055503f2a13e038269ba646c7235dc1b0c6ede1ffc1bf9423b070241fae9c0803bca2c9808028826332d056c159f05b54637215a837821bc90b9402dfd0c2c0c66465f81980190c86b6466b019a8dd04100508ea89370413021990d848d8746bb01af01b9c06ea037f06f9137d2058e05ab8b6782d806f090908053042d0851282c702d5c2d9416382da410050b6c8c6f47ff017c01fee8adf0304a38591af406c420611b48378f09370a25044008c3082608030c6f427421950137e851a0c951234030a831b922a2533e0d628ccf2b8105b5488f047b537408538213f058e0b130a7e041f82a790d288d2e4667819b00cf406780b1d108b8d8b8401864b06ec114fc1b9f4dcda1888944c100118dc84084dd0a19a90c440cd6035b0c86820a02c98230c3ff80b14058d0c9e0779842b086689630102020042a79152e9665429c13438d618c6e842b04c9821488668453090e844f12428200a181421f88bc706ffa1c010e0286ba06bb035dc0dac0dcf036881b501b7c071a06cb01b680a60850d0287025d808ea8409049d012d5134e04ad4c782121409e0197a09c01b6c487e237fd0d7406c103730373c0a60993b36b1066c1a5d1b670d9626d880a60893b360d1b63424e012e132da36be36ac16da36bc6cca367613430b329b4786d7236bd1aec0d7706e7036180a2488f710cd1b2d029826d4117f60b874d980dff849b812e11b5e8d7706c301c240c10898e10cd0a7b230504004231261e835c80408453f01128153c88b7434a21220199e49a618dc8676433ca333c19b606a6035a0359cd5e419b033c424ec25c46b9080ac1ae80dac093709710937360d040142db21558362804b84d8ca1ae81bfe0b87441302fec10cc86c24362235d81af40705070b1af086bb06c28200a1b04104c219a1aec1c02127412e20b6c8556036b236b91b5e86ba06bb035dc1bfe070503849b028286824d80a6086e946bb836bc25c4223827a417e0170e8bfb0c1104c444c3a135825d42599096489af093509af024b096782ab0387d0e208d7606bb81c140e1205f80c1106a64d702333c33b43db913de6b12214e100208c484210d72011b1089058e608008489045ba112820445e290912087a08b90c4e0c6b05700afd05b646ff86b4921c60b874cca0189808c2847a354f05b646ff849d80b6c86c906ff81c6408ea90e305c3a66500c4c04604242865e8c778f6e834a234b9199e066c035301ad01acc1ab6190d18491edd09af04b3a2599092c4c760b6a8660031923199188e439e0b6c85560378037981bfe055502b3215185c3c1af01b0e10da0a60988b33150428157d042e022619c78200216d50b6c8ada03f4a61b10d740dff071302e1d31ee05d00d430102114fc09460259224b816fe8d4e46a7a19a419ac0cde067b84055085c044c10750cce433523369199e0cd6066d81aa40d6c06a8317d0538263b04004d2f069741fb618ef4cbe83d69135c04a00513825990d048d064667819a4199c0686034501a980d6806aa025c81335317c86ba0360810d115b407e9442f040883e522b7c348c1a4102db237fc0e32105b05c3a2d9d17f606fe432f21af00bac070a0c150d771b2d05b646ff81c6420b60b8745fd8189832f431bd0a380cbb023aa52985b3c1ae80df80b5616cf0dcf46eb21ae81af4105b06ff0b6782b50a878ce1016341ddc89fa07bf210a80b6c98a10d01868590d7406d90d0ca1b711aec06c20384010d90c108ada02fc8180017f607e947ad22e1d135c04a002e2068104b34132512ee8600334b05b64360836dc1c1e043642652182115b4049402fc8180017f607e947ad22e1d135c05c404b3a4420a4f416d933d685d605c3a1730172e0b96026521b711b748dbb46bb035dc0d7806c606f7037dc33dc8441045f216102bcc15580b48088615ed040142db2155833ac14614302867650d740db7037a81be81c2e04ca42d201730082c0c3e020a0af6836481c6431f211d611b416384302861b10d7406d9036f062ec0b6c84c94265225dd0b980b8745d784d48200233380cdc0408453f10e28627066d10d7406c1327706b6466b066a820023ff8199c0d3706ad0102117f40a7e0acb06d906ff8438c085419ab46bb836e80e12199a099305b643880319d186c0b8745fd818211c2c8d7a036208668cbe2662d10ac66621b7406e90264a6654298418210c0025de0b1a0eee48fb0866851b897782db21b150d9086ba06bd037fc0e240b87431306358cc39916838081c4021c618d6330086ba036481b4008ea851c044f98f08362993c86bb83658993c2658c99c31bd0b1a0eee4cb5865c90d7406c50ca78656d17dc64e60d920475444f811811b1c8d7706c3193b8637a2158143e04410230a1b150d8c86ba06bb038980d9c08fb45a3864a836e235d80d8c118618de86c506db8373c32a88510327311b00e2d0530426521181090811ae08eb0401420a04618314063584d7012804b3416d50a1209af024a8602d293093194342a2adc19b61915069782dfd0a7c40ce110c11860854219a188e2dfe0c94871646bd01b3008ea889f08c105f10a4c01e95325c848d322d0c6f42fb02fb832348dff438021c050d740d7606bb81b041b7c0d96038a011d50c948a3603000269d098a219a0b6c8b8745ff010a8c82c1634777410010d4c86a846678336c0d280cda0819a29f820441408187c0c56044301979117c8b060af10c6f4c81061b8325428dc30da05b6436481b780e320475426a22ed816bc197a0d741b7a0d048d064667819a40d4c06b40355188a85af090e8c2483bb9091a186342b482b6815bc07e947e3261ac301607a54c3d0608d0d28869546972333c0cd2066c035301ad00d540d660c52861881eb4842a0c5f831b918de98bc42920144030d886ba036f038980c948655030001351190c893f04b321488c60419800c28319a30da0dff0713188a8c5ba1b711aec06c210cd184d0811040042652125012ce84b244d7024fc1eb4986c435d01b240dbc0dff023aa28d809a897020b458408842b0287c30de18a04c368dff8c3706228295a0f7e44fd01144311a86ba036c821990d848d8746bb01af00db806ea0264a14c10a3025de0d8a087f08bd0d770dd305b542db231b918de85f102fb02fb8170e864a42e80195416fe8c864497014e0185e17260b6a8cce466d2333c19b60694035402a7d153c8538029f0b7f8809238990d7406c110cd06824342a333c19b60cce06979823838b235e836646184c2b426b88f142368232c86ba0713040480b2058e21c4c1012021481829264c10da2094614e17ce0a2e190d06c90713055692024052504fd13b184d711d986ffa1ae80d824082080085b54ba8060250a14087a0244811710cec8cee433c2333c0cd2066c06670345c0d4c068e0342034b8301607a54c1186075081098130b8102dfd0ba016ec025203d6909648601024a05dcc0fd296751f8d040042b482b6815bc07e9494c0fc68200210210b6a98130be702dfd125c04b244e3a251826f437fd0e0286ba06bb81b041b2c04754245102084d7812544b3c16d52d0016e40b4081e952f1417970bdc25ff816fe97932f9d040042daa31b91ffc0fff04970259d09648521051d028f8128c0419041b01070116e86764677233bd0cf08ccf0334833580cd8067a067d8345c0d6806700347034d81a8e0d3a069704055120e84de0214013910c3005c505c7030bc0a9c0c8642d002d3815ac2afe0b6c85d0025202e1d096485f6024a05ef50d7406c90713011d52024042a024501825264c10d21b6e0e0f0304a29580854132a080085b542db25e7c16fe85d00204219a919ac0cf7080aa11f808ea86c946cb21b310d740d7706bd0383c0e02071605c3a40480bec1826125c09674291010010c2c0c664b2a06b1851b04d482daa5e1c16fe970246ffa1c050d740d7703608365808ea848a0215043482312353d2e405ca20ba016ec07ad218040fd297644252012c90928177c0b818fc68bb9a37fd0e0286ba06bb81b041b2c04754245043582db22e1d206c05f6021505d9c182c8a560809213291c4c86ba1b6f0e1646bd01b10433c10012dec040847e3219a919ac0cf7080aa11f808ea86c946cb21b310d740d7706bd0383c0e020716081b170d8200216d50b6c8476048b85a000f4a88560b7205b792cbe170c07e3240d82e4e17280b4085c0816fe85d005c3a17d808108cce43352333c19ac06760358833dc202a8488022e25ca9197c1729025922e983194596860b4271863344178200411890b6a96810b8105c7416fe8d4f4b5aa33580910487a0b6c85d0025205bb0170e84b247ad217d80928166846dba1b710d740d76071301c202024598e2df696810b8105a2c12cc89ae07ad218040fd2856a2d9b05b642e2024b8170e896745ff026b87ad416d92dd016f605c3a1710b75410012ca80682034a05bb01eb4860103f4a15a80a7c2a7a135c04a212cd0400485005b582e8017f82d28856a0fd3040042b482b6815bc07e94b698fc68b6e2419c8094597c086c86c446bd038580c12860a481b05b287e345b342d288408429f0333920de2a7a251686944b3d0d2e82daa16d90be205ca05c3a1740175c169e4b4085ab50a4205220b5a82dfd0c2c092e029c031990b9286b2433486aa83532353d199e0cd6033b033dc116e888f202b040042daa59d112cc892e041b02dfd0d4c8d4f4667833580cec0cf7045ba122080ac5a510ad407e942ab010d10d8286ba0378037980aaa2b3e080085b542042333919b48ccf066d81a500d5051960b6a84a4025082dfd1eb486a643008333c0fd286942ceb1653080109af024a8599d12ce868243422333c0cd8067a033c163b88c88dde82b5128b84b3a16d50d048d064667819a40d4c06aa05bfa18580a701726088a23ee143e132a135e04952caf0400441f84088637a4c280c00192a217016da232e37fe09101172091008b744478408870b235e80d8842c60800896743412333cadfc1a090d088ccf0336033380cf406782c790c6e4284826bc092a0967434123419199e0669068b81ad00d1c04de064321850272410a421a41021202a888f024408b78637a15580c5c15e5447b011f011f4109c0911810d90f3886c14361236190d740d7606bb8369c0db206de0378037981bfe0e26038c843000db806f6038281c301b1c055507e321185117c852504fd03df9168e064a4228016d918de85560aff22c180cb8060a4304a521c0b9405f849e8a13504bbc3ffc19be069a02140abf82db257a00fd295ee42fc8180017f6097707ad22e1d135c04a002e204f80293c90aa0f4b05b64305218250cbc85ca062b0b8785ff815990b0c197a23f28528043f810a4888c16d50c4409df462fa251c884c31b918de850802888287c0c9487a5432a826bc092a09674341234190d088ccf0334819b00d680ce7034703598190c8660030a0319909cc858c087d0622190d04004667040882daa1a510d2a8d2e4697a333c0cd2066c066d81a980d6806aa06b301a14269a2dfe13f4050228c3153918df04014acb02058ad44329c3254100518de95a00acda1418141c0f7744fd15318637a2cd80f7c85b444fd15808911852c82a34852504fd13b784eb855782af0158b03db01ee00f6412230a59054690a4a4db218de89fe0ac002d9d166e157d4aaea1ba51aee0d8e044384618200a37ed2a5c1bfa2a3494b102da211f02272466a08028c6f421c810e810ec0472047303b3c1d5e89fe045fa1b150d8c8d8e435d035d81aee0e260371037ec16ce85b44a87231bd194e065009d104e02ab30c6f428302838298447b823ac31bd0c5c1546459b016700c8805b446fd21bf91aec06bc037b01c301b0e070a021b2100508244f9e0b42415e2a7615400aa121f3892bc52c82446547e0802843903aaa140023241186095c15122a5506c546c721ae81aee0e2606fd81c2421042d9e0a6086e94375235dc0d780d8e06c390ae8637a54890a0c0a0e075b851840a60939f0dd5151f440b04018a6a8c6e888024154211e15184294047b823e411d62a28047548f921494a30c1214090c4c4a08dc14b102da223e8a86c2d5832543ffc2964074c0a7a22d580b445412185c058c053794cd8637a16d10df88dfa437f21ae81aec06bc06ff838980d9c06f6038501929088214de11f7040142db22d9d0df88dfa437f21ae81aec06bc06ff81b380dec070c038501688088208fb4a6f0209c15ec93e2187d05cd182d040142db231bd104e0af6464f818700c12949f182d068243422333c0cd806b406b303219197e319a28c6531211ec0b560843235dc1b1c0dde03809424889d0b7f8637252e024680c66465f832190d6886b64667833581a7e069e264106b1499206b287ff03ffc0e9a8b260a5721bf90d780d87216305a20b69056a28f90b67437e21ae80d9206d004870475884386fc82db22fb80ca88609460b22e580baa2e1e0b6a86a606ab02dfd188e053e2737050904d78125412ce868246832333c0cd206860344812e8260c26bc092a0be704b3a3279230e341a0b6c8baf095905b547ff014e00a900b7f46a7219a40d380d5b20e904004a38a19800c280c664358a3599199e066c0667034b894c416d518dc929743110311c190c86b4435b2333c19ac069406a782a7d0a702dfe0c484eea16ae11d60b6a8c6f47ff03ffc276e8a07050781ca80eb40f0607c383e590f9a07ce07cfa1f481f4c064503a2a3cb90f648f774593050c10bb805e105dd82efc0f8c8b7f43532333c0d101433021b22138080288270215041380f428c164284826bc092a05f109890d8646bb83778a13c5085086a86c146c321ae81aee0dff06ef040d814ec2a9e154c90ac1b0d08be481b0161455341f192620888e045d010d50d8286c246c3a1b110d740d76035e035e81b4e06de036e01bd80e1806fe070b02d9d0b4a13f3022801001160c103d09f383e3d27a2056a03d0a1424135e04950258a4fc10d048ccf0667019e80810885e021704c65109e40e6127e04a0026907aa89e5a12c527b40c47034121ea9199e0a27068f09df8200a16d927b8882702bca1734172c305a0b6c85f6060b2173026441005187c4e36279684b142e8014f80d0484ac0667826991a6e4366080284c944c7a17d8082c0c3e0af3040049e18102108400a7e04b3220e9263e1a0a0b6a8cce466d2333c19b606820354012c5125c2dfe185c0a6f0919063187ff03ffc27628ff743a624154847c3ff81ffe13a803ff01fe10e9a8b260637a4dac981416d918de8fff09c6230780c2007fa49cc8e9e837f21af01b0e10d609cc852018bf09470ba910161a9f0b2609cb130185ab890e8200a22e8262604754364a1ae80d8206f5021b2209c2bcc3ffc26d8137f1d2d048508eb0c6f46cb21b311aee0d7a038081c58206c1062182d1376059304ddc08ea8b5705b3a4c386fdc125485444dc8637c22ec18de889f023aa1b250d9886ba06bd01bf00e2c4d9626504c4a2626047548d901b250d7406fc05b3a41802da410050d9286ba03608376c086c8827154f0c6e46238175113be85fa028f032190c28317e0b6a934d098e82dfd12cc8c47051d09df863721858125c05c944b3a17c80a440c8643110c5f88d9847582daa3369258c8cdb062391e38200216d518dc8694035484a2c152e8408429f019a919b492c6466b0336c0c4406b603540321916fe86140327024b82e4c46cc113e11d60d888d7a1c2d0ccf0334834ec0d40057115cf0ccf0cdd054116ff040042daa2518128e42820d048d064667819a40d0c0689212904852201130642c5010d51b0c8d7706c70221845f44874341416d90c148c1645ff10e5898224c083c544c0897f425d826942c9825d2047545ab926d87f701fe41cce0ec703e501f641fb6079c47bf24b910bb805e1091083f1925d204754824a1ae80da00dff071312d48200a1b250d7406c1036292708200a4b8008ea92c20d9312c4091083f19209286ba06ff8221814ec08be48512363d0d78377e0b6c8c6f421aa24391b0c8b5e082a835dc0c948c1646ef017d4154c8545170f0cce491c12938200a4ae50d7406c10362810d90b200412117d05b648f30496454741b401c4c12aa121d0cce4334219a9199e0669066b01a081a2c0d0e0258a1335092a12e608008c6e4637a2d780b5c064a43f4a32580ad412974311032190d6886b64667833580d28066a09458408820024a24251604084637233390cd48ccf066b01ac40d6c4a0a197e321a08400a7e153d0c6e434a234b9199e066c035a03598190c8cbf0c65040042b5029ec214e2a7a1aee1c060c148c1645f7017d80c948bfb170f04a0051384d082fd0b7f88259036835d06fc845f2104821b416b0086a890e4360a1ae8368419e8236431bd20aa105b421aa30590ca40d87487e85b486fda1bf91aee06bc06ef0361c21842a9e0bb2182a197e465218de8fff0283028381f4c07454797214000a608dcf48d106e9825289df85230632887e121a8364a36590d740d77036b01c0421f845b20884093a022f21b151b1e86ba035e037fc0db010fc09710ccf033001ac431941ac463341980184e319a080086b146b32333c0cd80cce06971224820021a090d0a8ccf066d833381a5e12130811050023ab0b260f150b2605938fc6866b033dc2364333c33d41a1519b634be0b6c8c6f460b218290bfc0bff21cd11fd1a0d042002a0054e8667219a9199e0cd6035881ad8870c333c358c16d918de90fc060b218290bfc0b8742fa82e780c9484b8471321ae836b419a4344c438c182c90f90c1511f2023aa42c51b0c8d7706c7021fc230c1b250d7406c108d70436844f91eb82b5029ec54bc10d51b0c8d7706c70221822f416d9175c2a3a172c2bda0d502dfe080086944697a333c19b60cce034281021084004a112cd0c6f42ab0329c2d243ff8238a91c807f781fe1239410d61c4c8714435d035dc2336458e0d829195234911c6424291428593119387ff046c8202411bd07f781fe1233c11a4225f11b3023aa10d51b0c8d8746bb81af01b1c06fe0593119a882506c9838b246601af406cc08eb04014364a1ae80d8a42b61c1e8e16435d035e80d9206c4225f06c146c321ae81aee0dff06d7918686cb245951aee070121f90461447b05b4871321ae80d8242c62126404a0cc0321a08c08d8e46bb910382db21829159e860942e502eb85ebc14c1121c8a1e20b706690d7110fc04b7a40bc25c443586fdc27d8107e111e153d05b543342335d19b4866903360336c0d440d3e0354015c016fe8c4615f506c146c321ae81aee0dff06d7816d912de84b84255024ec5c3c20fc112c22de0d9286ba036081b58206212e2080085b5488f01539107e04084667219a919b48ccf066b0336c0d6206b6035410ec82daa1ad10d6c8ccf066b01aa41a9e0b7f45f305c982db212d0175e082e45cb8b8782d6010d50d828d87435d01af01c4c06fe0809109282f90c9e821b236391aee361a0b6a86a24893219a4177c0bba06a70b7f8858847587ff044a9136e09ba0f3d0ffe07ff81d3509b81d020d4286a24667819a40d6206b50870a1980319416d518dc869446972333c0cd806a6035a0359821c2863921d7063143360d66821b21b050d8486ba06bb01b240d9c08fb08eb061616ff0ccf0d050abf454ba34d90cd21a561b0c10d60df8908708eb043545b3a361d0d781bfa0b6c8bc705e70b8782db24344637c16d50bc204fa054ba1a511a5c8ccf033601a980d680d660870a19800c648c664623030985bfc19290bea2e1e197414c2218a16da128c20ea0b6a8c6e486d832190c18060d0c630cbf0310863282fc856586bb03838302435dc6c742ee8177c2dfe193e05cd0bf110cb05c3a176017f60634464f864a82db231bd0b9a05f5031a232dc325417940bc42e1e20e41a22086c8827080305b64364837fc08ea9036060b2182921680aa74553217380bb22e1e1bbc8d7706c3010a421b41ae86ebc11e421b410d9082411861aee377a199e1a22092a0ccf034104b18210040886bb06f68304a18290b9417e2206c0596154f040845bfa336919b61aa21c1e8e16435d035e80d9206c4023aa11f021b412e826041ae8713416545b3c13584cfc1290204416d918de8bdf02f80609823123ff81f3c07f208d906ba0d930c6f46cb01c5081dc2d18325416d1182c860a43290197032541a510d2a8ccf0334834dc1a6c056242ae217e482b42fe82b2c1258260c333c345416d120ca41ba199e1a5218de8b5705ab011d5168c047c0325210d92048389a0d988d7a038b10618329064a8637a2d580b42192a0d508408466d8cda8637a1b241c4c047545ad064a82f88609870b235e80d8810d608c48fff03a201d2423641c251aee0dde154f0dff435d01b0421ac14e00a7c046242daa410008d88fde07f38b7f82daa3e5c0fa02dfe164c05aa16cf064a45a3047582312281c0f9211b20b6c85e605e30b8782b5054d821484758200a209821b410050b6c8dff0413024ec086c8b874362217681af40e160c1506ba0d8306ea435e0361c085410da0800846247ff03e781f7407f20204211b10cd48cd619ef046243e503f6c236431bd1ffc100807f781fe10ff40f9603f701984198c192a18de8ffe03310331c0ccc07fe07cf83f981fee192a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17692 21787 == pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17692 21787 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [2, 4] (by decide)), ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [0, 12, 20] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 4] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩, ⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 4] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 15] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 34] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), ⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), ⟨(m.upC 57 1 [61, 49, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩, ⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩, ⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩⟩, ⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 1 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 13 1 2 (by decide)), (m.bitC 13 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 2 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 2 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩, ⟨(m.bitC 36 1 3 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩, ⟨(m.bitC 58 1 1 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 1 3 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩, ⟨(m.pairC 4 1 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩, ⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩, ⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 52 1 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 106 ||| neg 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = true) (b68 : f 68 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 96, 121, 133, 136, 142, 155, 193, 213, 215] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 4 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 133 ||| 2 ^ 136 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have hb4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      simp only [Nat.testBit_or, hb4, hb65, hb77, hb96, hb121, hb133, hb136, hb142, hb155, hb193, hb213, hb215, Bool.false_or]
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b2 b32 b38 b48 b60 b66 b68 b71 b77 b96 b106 b107
