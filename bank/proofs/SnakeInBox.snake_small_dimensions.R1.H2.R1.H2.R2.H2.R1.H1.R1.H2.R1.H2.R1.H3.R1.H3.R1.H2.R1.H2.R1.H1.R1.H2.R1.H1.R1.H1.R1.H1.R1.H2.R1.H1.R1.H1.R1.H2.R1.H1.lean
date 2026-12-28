import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 10939850883) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114908697059465)))) (.fork (.fork (leaf 114910844559503) (.fork (leaf 97316510998665) (leaf 114908697043081))) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 122109330011298504530632850))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 48929945346069)))) (.fork (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 18143619751945))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64324987412517) (leaf 33538661720085)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 48933166948361))) (.fork (leaf 57730333810761) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132727140421)))) (.fork (.fork (leaf 44535388872717) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939107644646129676) (leaf 121509793800333))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 1712209)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 64327403610181) (leaf 48933972254741))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785941) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323878914215296663700) (leaf 1761367))) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 123709622509781))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216701431968)) (.fork (leaf 226) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 1908841) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574767))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 62129856913489) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227361) (leaf 4292897))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4292991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4440557) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13825064971)))))) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 876579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf10f8a87a0414260a050ad885d0a61530ae50efe89ca27e5324f10b314bca618860a43063849ca610f2080b060587d4c19a61fab0bb585cac120639298ed18a4a615ba085c9894c598c15ba1783131487b8a6c531d910f14498a615ca1dfd0481821e43f563c298fa98202a585308010ba488a244be20c490524883243ea6178b059582bac10ba21c90fb5823ac29d60cd30b698274c17d6158b0f258b622439308010b318568c3b460add04ee85e0c3dc61dfd0be18240c18d616d30b25831d43a421d349064c20042e921663054587a2c18961fab0f3585dac6a121da30464833942de21cf10f8a87a04140a0a130ad887d0418ca1743063a853f43a6a09030fc5877f419a616eb0f714c1262cc615b305d987ecc3ea616d30ee987eac2ed61f2b0af58b3c25b1337090be485bc439e21e810fa0886263a6a0c749f44c28e43db12e89840082ac43d621e810aea8748418e922898ba482ba411d217c89a44c204c3dc524898659898c4136620f10ee982b7439d61da29b84c5d242cc617290f9487c5415ca1ee30bc1884426a130801065987a2c17160c4b0bb58568c3b462c090b698212c3e56085d04ee8f6c418e92c09840085d242cc60bb30f7585f2415d20a490b9482ac43d621f150f4082b943a421ee3063a85e0c2ba925f1840085e843cc21e8098f8c598c2ea60ad30ae987d4c2da61dd30fd585dac3dd60cab1678c768c10ba24f1856e85e0c51e309031878c77f43dc520f18b31832cc2d6609b30fa985b4c3ba60b2b0575831ac39d6085d04818768c3bfa31718bc187b8a42e31749065985dac18921da305748310c2f922271842e82ecc58e316d30f954d1c62d6616d30ac54e1c62e922bc10be482ba418920cb30b5989ec63ea616d305958cec615d60c6b1cd04f6c63a422db18fa6874d26b630bbd12d8c76f413bd39b184008268410c21e8090d8c7acc7d6309d30f254bac6189236b19018831aa4d630c01054e82f543baa0c41046e82a842d421f750a9e855e43af21cf90aec4fcc63ea617530f404dcc617321d990eb24ecc610020ad3057988cc649421e809e98c2cac10b92d3195e08888462423931849982ccc3ea61dd3059582bac2cd639a09318c217474631f5305954a8c6512208ea9918c7e0c3b452231840082b4c2d661e8104f88212270630a9d047a85f74612120318b6985aca7fa30ad5042e4bf462d5e08230f1f49f4673a214f29de8c32b416c215a316e885b627ba309a316e8c5bcc13a614ea92e8ca7443ed539d18fa987c2a53a30cd30ee54c7462fda3e1090e8c7fb418021f49140882be471a21f610570831043c363051048d82b6c3c5138d18fa48b54461820c9d0ea48221c2d0e0c1b0e8d8236c18b61e290b3487f425aa30c010fa4889443c5208db066d8306c2c36179b0aad8766c3fa21d490f9085d4244a31f490eb4825a43fa21d49042d8a14612360b5a9828c798c10361e1b060d8246c110e15c719704ae46153a1d3d0a9e8314a7b231e63046d87b6c1836171b04bd8221c178e0c55064e85fb44bc126918bf68e78275230a751548c31ac2da6164a9148c217411fa17029648c28542db134918b6c85c0c71230af31448c5b4c18d53091857a8203241230b53045f4fc4650821e289788c7d243cc60adb0ebd82a1c2b8e1e29064e82da4163a0c55044985f8a5223091b0ebd8315242231f7d0a894f8463e921e630bcd8316c18361d1b046d87b1c2d0e1e290bf182c74193938118ef285f8a50231f490f318eb84193a17ed1cf0878a411b61edb060d85c6c12f60bc7062a8978610a617e29cf0c7d243cc60b1d05b485f8c18aa1ec71370c306c12f53ae1907087d2255c32ce10fa44cb86193a17ed1e70c2c742fc52ce1842d82b6c150e08310f14875a4193920e1844385a1c3d0e0c1b0e8d85c6c11b60c5b0bbd878a410621569062a49586153a1d8706638237442c308630e9e8298a5cc30b0d0aef4d9862e921f15043482e2254c3080105908748418893c618b318e5044a4217029230c7cac2da61eea9430c7b1c60c30c1b0443481862cc6175315d0888826f4316630ad98af0457431f530b3e879f471013da1854e85f74147a0a6292d0c2b943f7139a19ca08dc825343085d0e9a8c5042e553ea18b048ba8617ca17689b50c2004680217489d50c5b4c15a52aa1840087684548122a18e9a821d279431cf50efa4b2863db208390b6c4928614b20ad89c50c586c137528a1840087ffc126a1d211790c787414d137218b3188c843cfa39211aa087b8a464316630a8182c0c2cfa25218f2987b8a724316630f3e82172624308010ba48bf043d020c510ed083344698216e90be4488862cc6175305698574c3ea616d30ee987eac3dd60cab10e04bf062e920a611c608d3042f912bc18b31856cc17661fb30fa985b4c3ba61fab0f95857ac438339410f718bb066a82085c9b60c5d243ffe1eef0be44ab063e921de90bf4878a27983174919a08598a69830ce9052883342718316e90b0882b426183155b05ad8306c12361ec705438ed0658020c9c95a0c2b0c11b93341857185f22468317490b31877243dc535418f2987df42e0539418b29877f416053141866987e2a42831d4905a4824246c83157106204990614c21ed50b3a4a90614c21e809920c7d4c2f9522418400824d4199a0821053a4910619a6086a9c20c7b643f712841860d8236a6083085d1020c7a047f030cab17c0c774c2ba537818fa985dac2b453b81860d8246c10360b5b0620824243a913581847e821724b0315c716008da0253030c010f0d82d6c18821e090ea44da0610b60adb05438aa0614620c310fa4832743ad215a90f14492061836081a9c40c7eac2a0528818be2876f42db1208185d282b143e292f0186008786c16b61d4905a4878244603097106204f4062ef217b89680c2b943bfa0c789280c78a42aa20c409480c7de4127131018fa48798c15b61d7b0ae38b00418aa15e50ef2888063c523c01840e85f8a580330010f314d0063d0217c9056985b4c176530018aa98754c2fc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb0565831ac2fea090305dc8234412192eb59a5c828c26d6b17490b9987ccc3ea60cd30ad98262c596b17c9067287c52496b1663048982e94171a0c70905ac200440c21e80979ac5a743d3a099d0ace8c7e4491231f106248292472aa27d5040085d242a0209f10f788ba542e5230350ed185dac3ed608eb0fa98334c2da60aeb05f58562c6e1130358bc182b744fca2079190a8568a4fab08010ba487a046dca1de105f085f843fc20ac90fa88c2a455aa0a4306218c4a418e20aeb0fa985cca55ab16630fff8768c2ed61f6b047587d4c19a616d3059582bac3e661f4b0565831ac6e421ee30fbe8b794121a17f5047687a6418e13955840085d242cc61fff04ee85b7459f21da30bb587dac11d61f53066985b4c15d61f330f1582fac2a66158b0565831ac6e1209030efe87b8c5d2a1e810ef082f8411a23195048682b545809319584ea87bd4700a0c70974ac20042a021cf11f324ea5610361e1b060d8246c110e15c71da04d256100217490b318922418920a49055885d047cca1fa9057885bc4722a0add0fbe8a5943b4630a91fac4e456502a178313f28568c642a1dfd0481831ac742b16d3057985b62642b16630f718588c2dd60cd30eb54905613a616f30b6c4a05610021da316f2873ac2e821dd31c1249f962ed608eb0fa985b4c15d60c6b1f944b7963b460bdd0fb58334c2d5529e58b868757a63cb1fff0a9f487963ffe1da70b868759a6dcb174911328cb94179237449972cb1946cca3965040087a042ea608d30fa98334c2e660c4b0bb587e2c18ea15a30ed1874d414860c430411831c415d22e789cb2c2ac442c92965856e853f44d7121658bb78f9962e9230490be44d9962e9215c918248c7c449122c289132c283411fa37249632c20042e9226250f408be942b9208e91244829225f4b2ba50bb587d4c2f1622c495d2c598c3b461783056e857746e4a1e0d05068a294196616b30fa985b4c15d60c6b0481877f43dc617490b3182c942e4a08a50b648a092514b0a490424820543c2a0ae91d924dc962cea2725954885c0a764b17490b318b494114a304916144b4962cc631250fa98b86411c628249892c2f4c10660bf306608d5e4192126258ba98234c3ea60cd306598312c2ed61f8b1f4282122704b09b305244a096100217530b198202c2f16156b0f4088b142b461da3056e857744d8a3ac5042482acc19a617d3061985fcc19821539064849b163ca217b89d62c21142c461f4d141c48b1629d61ceb04e98774c2de61e4b04d9831d43a6a237904cc8ef426e8b08010ba48598c3ffe31f118248922458520be10bf0858042a020ac918548da14149208490f0a8b61462521ee30ed187df42ed61f6b0a7587d4c19a609d30bc58772c3c560beb0f258544c18ea16ed0e9a82d3410992d85857585bac3ea60cd3062585dac3f163e85863a8b6c42b453685914287d4c750b17330bb58bca43b4522858b3185e2c15d631290f718768c3efa1f6b0475853ac19a616d304e987ccc3c560beb0ac5831ac2de61e4b0481831d43a6a2c051b02878543eda15129b02c598c18920b4d147c82b6412261db90f8a4b0163ffe0c710b768e016174a15129402c598c3bfa39211ffcc91843dc52ff9858487b94118927f98fa987eaa77f3176b0e7587d4c3ba615b304d98f3e26bf317490b3185c94114a1fb898fcc20042e920a810f18824c43b920b57066b8936265f31f530ad988a2279f3228905244b3e613ba16dd0ed18a8c42e0528f986218768c4ba20b8c9fbcc286c2c361e5a9bbcc786c188127798fa9853ca76f31ef119bc4ade62c4615a299bcc27c42c452379840087d3458f208489abcc20043a7215390aa0878541491217985958f9e63ea60cb2973cc22cc15660a4b0fb58312418ea15a30fa68202258f317410b6c4d1e629e616d8923cc200412420b210bdc4c1e63c421fb8903cc2b943bfa09030fd5829ac3ea609d30ad98762c45121f1496dcc598c13e61df30fa98274c3f5609eb14784fae62cc60a130fd289ae63b461ed90bb587d4c13e522b98f14831544dc208da9a5cc306c2f3524b98fff8772c3c5609ed0bc6482e62cc617730b7587b8c3f4a0ba50acc4ace63e9216f905c8828c42f360c1b046d8e4e63fda1e28949cc5ca42f9131398b31856cc3f661f530ee987eac2ed615eb04818768c3bfa0a130f714d0e615e217c8921cc246c3c35383996008315250730c75181cc252c3ba61ef30b6c4bf663a720c649becc205411d222890ed98334c3c660c0b0f288f4026bb30c33063985fcc195215390448487662e920ce50bf285f243e5215129d6cc598c11060cd70ed1897c42ed634d98fa985d4a49b3248904244e36645120c48946cc21a43e2930d98f408836639e217c89facc7b8c2ed637598fa982baa4eb31fa9043c4ed663d0216f1055885f2246b308010b3185e0c15ba09dd0aee8290c60b225f112cc8b6643d021d21063a8312c2c961e4b0fa985b4c13a60aeb0635853ac673130598b3185d4c15a61f530b6987eac2ed61eeb19ccc240c473315a3054987b8a5b330801050088c624b331663124c87d4c2b660aeb114487b8c189216b304d985b4c3ba60c6b0e758240c152615a2924cc598c19661fab0bb583124120615a3114482a4c3f661ee30ee9857aa463316631af48e0645c321f53062587eac2ed60c7512748240a5c3317490ad985e2c451217c9043485bc43e2a158b0b698592c431138198b3182ba415620a49065985acc3ea616d305758562c18d61ee30f8a8264c120535e98ba4878544dd2172904548292419820ab3066985f4a4dd3166310b48240c6ed21f53062585dac18ea24e98ad187d3415261d350f7187e2c19a616ea9bb4c5d242cc615b30bc5876ac2f920bfd0b7882a4c3a6a15a3063a8fac429d52169840087eac10d60c6b0fa98334c2da609f30bf985a2c2d6609d90632829242a821d389834c20042e921663042e82cac3e560cab0fa985b4c3ba60cb30f4582e2c18961e6b0bb582ecc2ba61da31144897c418920a49174485f2410d2) (ReplayFast.packedGroup 6 0x3fbd0b814ec8e153a1d8713618237246470a9d0f31820742fc61ec70ae38306c12361ebb0fa38761c11ba16c316814e88e3d8e17e29511c7c7c57fa2dfd100182c8c6b86167105a488d742ab60af9060d8b574673937c385eb859c416922ffd19e1ce2843ab523c38eb6825b42a6d2dc3860d87dea6b871f490ff6856a4103a0bed0f548f50c4d86091b1ba149b0e18020a9d0f0d8326c3f7608fb06638958418820c630b9e85ef4168a0a350b8282f026e870b9b042d82b6c3af61fd1105e85d427a870c0104b685eb43e3a2c83060d87c6c2f361f7b0fa387f4414620a35057c8b10c17823b0306204b10e153a1e631ec185f8c138e15c70b0d8246c3cb617bb18c1822242e0a08c50b9e87e8a7b072e830fd185c146306091b05cd85d426307095b0fdd822242e892e83854e85cf457220827048d8256c3f76088904624b20e153a1e630b2d82eec3d8e17c70444823142fc608bd062949c0e2a4617e29d81cdaf414352b03856987a026607080b05758b4043dc52d03860087d24153a1e63040e87aa4130a0b99061e831043f461e1b0a918246c2b8e17e29e01ce00c18361ebb0f548bff27007165b05dd822243a892003854e8b7f411b92ffd860082a742a32171906424aff63b0e3e7d048d82be44b012dfd860082a742d8638fd060d8206c5aba0c4105b882e64130a09bb0edd8586c3a3608c7054d8298c107a0bc09c7ec7d24153a1ebb0fa38298c3d520c3d04c249df618021f49054e854643a3217190afb85c8c168a0bbb060d87aec3d520c849f3ec7d24130e1587060d8586c2f361d9b0ad48d67278fb1f490f31878a43ad20b1d0fe885f8c2fda17909fdec598c2ca625209bdec2bac3dd61f530b69853cc76620c990b6c4b6f6141a16fd0faa8dc92737b1cf10f404a6f67d7a1f4898dec7ac4437b16f10be44faf63c520cdb1b5ec586c3b3617509d5ec7ac414912abd8b3a8caf643620a48915ec274c3d653cbd8bd2881e2597b09f10ad88da82497b1ffd0f3c4e2f64b020b75048d827ea417b0af9172e830c25e7b166105d0881d24e7b097b05bd85dec18361d1b0b8d8236c18b61e8715404e4f63e921fc905a8830c418b63e110e8d8ed724c7b1e63046d87b6c1836171b04bd8221c178e0c55064e87994607b151d0bf1480f63e921d6d18ee8b3741806155b0bad87d6c61820c1b0e8d85c6c3d8e0c470b638f37263bb0c03046d87b6c1836171b044387e1c3e8e0bc7064e8f37618fa20dc966ec2d243a9216711f2e4e3762dfa1702946ec7e8412c220b4906ec798c14c60c63058982e4c2fc53b5d85bd8799418a9335d84758568a46bb0b491428896025abb0c010fa48206c11b6295d862085a443c51215d8621821727cbb0a090f144b9763e920b510b72878a42cca0c54992ec5d242cc608a514808223a68bb0bdd055585aac3ea60cd30575821ac51e12f9d8efe8240a6f3b1f490bb68798a773b156d0b3682d7a673b2f01048d82e6c5b3b085b1acec5d443fa1259d8ba485ba419d217c898cec246c5e01219d8aad8fa7618360bba974ecc3043a91369d9a4e820024d3b08010b318202c1656085d1c90855f4693b3079043c492762cc6167d0f3e8240a613b0c43042648276133216d89f8ec5b4c15e52f1d85f6878a26e3b1f53062549c76752217029d8ec32cc14912b1d863687f5416e9231d8f7282c242ed12d1d8ff68c7426a3b1f530a7982b62723b0c010f638571c1836091b0bcd8786c14623a1d84c883102543b08010a90858847a013c1d973687ba4102a08e91cb687e9c4039301d943085f8a403b22890ad9876cc176617b30fd987d4c19a616d304e98774c29e61fab0bb5878cc18161f2b0ef9857ac3b462aed0b4e8fca255db08010b318bdb42cfa08130f71877f410ba170116508794410f13f6d8e8e878a25edb09030b8f8e4824edb1f490f3187b9413ca1e290bf187b6c2e360bc692b6c306c3d8d396d8400858643c32092705808df625cdb08011936878041602159d10fa4c9b62cc63ead16d68f6b4755a1e7d0abe85a741206354d0fd5831ac3ea616d30b598312414920ab11b464f6b6535a080096d6c20042cc6167d1d568a6b62c021501179a887d27d5b0801048085c04133a33749d56c922418920a49125682ac45e6a354c9a56c2bf43dc524ad84008598c5d9a27cd1f168d3d440f21ee3164685e0c5eea15410ba08c63413e60b2b0f6c8e4842e7209031096c91042fe53e2d840085d247d723139182c8b6e42f922e950f6c82bc42de21e810bec87d04722a202d940282174120627f9059549f362cc6296510e68784c14723e8904f987d4c1516176b0632828143b4521cd9a7a898c479992ecd9b268c33469ea3ccd0fa98da343efa254c9e66c598c3d16176b0f8a8768c15ca34889866c598c3c26254d0fa9879ac2ed61da3050282b742e8615b11aa64b5362c421e809aa6cec3440e9254d8ba48598c2b660aeb0be487b8c3f5230a89b26c20042e92238d189c85f2439e21fa9057885bc44c52378d0fa985d4c6d1a1e810fa08d2526f1b16630bb58568c3b460a13190a48e362cc634f5103c87b8c591a17831b468c6363ea61e8b0f8a833947cc9368d8ba4856cc10160b2b0be48e48419ca27589646c768c2ed61f6b047587d4c19a616d30ad982fac2b1621d90f8a4ec3610021663058085c04641a167d0f3e87d8c12061fab063587d4c2da6156b0b59823ac18923b790ad14c8361002085d124482cac2e560c490fa98334c2a4209f10f78858842ed60c0b0eb58b40456f133f58b318768c2ed61f6b0fa98334c15d60beb0a8987b8a43eb1cf719ba4fbd63ea63478977ac7aec13760c1b0b0d8236c3d8e157b15608e0e259eb30f10fdc4d3d62e920aeb0af587d4c3ba61e8b0fd98b2d25eeb16630fc18284c108636b506384cdd6100217490b318c1d419020be10bf082d9c1592085d12448c2a416561f2b052487d4c2da617330bb587bac3b461ee30fc18210c18e130758b8f881d6100216630f4085d4c63e21f530b3e879f43f5609029edac7ffc2a66))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3edb0b318798c177a293b064e8587441ba2b3b0bf187f8c198617ed0431895843fbe083f0e8f823dc3a6e1d6f05cb85e9c17860cdd05e282be42df21d4f0f478def4766228051fde87b8c2da60ae50ff58564a56770a9d0a918547410c608890b61823142e7a08dc949dc28b414da17ad0b3182be42df221db0ea787f7c107e0bdf0eef8747c11ee1d370eb782e5c2f4e1e8f050e82f143fc637bd1d988fef43dc616d3057282ecc2b1622890f8a85e94619624aa90edc26446b393edb986d8557a5db738db0aaf8264475b70af91ace4ab6e153a096d064e8837459b717bd0fde8237249b716c3046e4e36e16c21d37186dc2be413223f5b94de87f425eb71d6d04b882d224eb70c01054e8798c2a321d190b8c82a14168a0cc313814e56e12522d13047c828b43ada096d053685eb47f962e1b162d82f5c16c21f76962dcb2ac60b6285b1ab58553a50b70a0d1c754c16e100216631d8d828342dbe0cdf04b78769c123e17770acb854dc1742166105e28954c6d421e810b7c823a419ca175305698574c2d1e1f530b698774c2dfa1e8b0fd587bac19563fbd1f918bc6e3e2a09030fd28c3c2763708010fff82cdc16c20ba10b308769c123e17770acb824343d0234d906654b86e7f560a0d1b2982ef4166e0bc50f1f8e3ac79d625530b7c820042e921fa70b9f8f7ac2caa1e55054b831bc18ea0c4b1fc98792a7bd7256b040085d243c62093105ab8305c10923eeb865987acc3ea609d3059585bcc65d716d91175c2a6410b93ceb8a9387f9c16ee090f12b54e3ae18020a9d19b5874642e3214f70fdb8fa8c15f21d91175a4cdae4aa6236b857c82d3a7ad715770b278d5ae15f2255292b5c5dbc178a30cb0e9f8b9aa42d71753134e87a025cd717491a358ee4c74d715b305d987d4c2da614f31635c2b4c5555346b865987acc3ea609d30ba9881ae2de62aaa9fd5c7ddc2dbe0cdf04b78769c123e17770acb854dc2ebe0bc518658fc8c4aa616f9057c85a3c2a9e085d1c9582a647de92aab8400892844557085d104e87a0259571e0d0eaf4d2ae164608dc9255ce4ac7cf22d2a9455c20042cc61fff04f885a243d0216d5063a82d346657178d04268304c13d92d2b8624829242de22cbc9c95c5d242cc615b3057585f2445123fbd0b7883394189216b30b698562c18d61f150fd287b8c3bfa09031015c53f410b93fcb8ba48c52c3eee16df066f825bc3b4e091f0bbb8565c2a6e175f12a985be415f2168f0aa782f14569630cb1f918de846f7a17c91144821742de214fd06248dac478c130cb8ba482cac3e561f530b69832cc17663b9295a5c2004174216610f40882d42ba6254b84de8e52e3ba60cab042e4c52e40963c4b1d2582d843d6e1dd715254e92e16c21e369525c892c64970b610ef34892e177a2c4a9e25c2d84146d2c4b85b082f5c2c4e2553057c8a3743fad204b840085d246ca6208b1285832041792152705b38339c18ce25530b7c82be4164e172705de8ca2c7e260c4b0b2587d4c2da633b09945c598c16561f2b0fa985b4c3f561eeb1ca08d2b478c1208b840085d242d021e31049882d5c19ae1de7062b82ef4178a349304244942e68160bd70b9b87cdc146e0ab70f1b87adc4aa60af90feb82ef46d260c4b13d88592a68172ef30400855dc18de15ef0ff78954c2df20af904478593c177a0bc51f498312c12961f530ee985d4c3de624a10b6c8fbce19321e809779c20045ce617150a8a88a242b660bb30fd987d4c2da61dd3062587eac3e5615eb1eb98adcc53a616550f2a87ed256e716630b3e879f43a053d738bce8243c2b7e2553057c82b3c177a3b310b6a859d25ce708010ba48598c6d66179d064182a0c121e17630adf829fc4aa60af9056782ef4178a25331d9885b4c176609730e9585f2419ca16f10624832cc3ea617530be58d64c3d0228a10b664dace100217491499857dc10fe0a9f065f8954c2df20af90ec787d3c177a0bc51bde881846f423fbd0be4894cc3d021cf112508fd4c746214f29299c56c42daa2abc9499c20042e9224330b2a879543f6a0c4b0f2587d4c13a60bc50ad987acc437a0c489219c5d242cc62ed30be4856cc17661fb30fa985b4c3ba60c4b0fd587cac2bd629d30f3e87d8c177a232094e9cbc4c7f7a21d38b3a8fb4e592617029769c5bc479a632d30fa9832cc5b2532d3859582bac61a53cd38b31859f43cfa0bbd05e28bac42a0530d397898fef47ea70bc5062485acc3d6616d304e9831ac2de63d538b8185b646aa71edd042e4954e18aa097b05bd8306c3a362d5d062d828c26ca708010ba4828642c3209270bf3879dc3bae09f705de82f1419b214f30b798fe4e3ea609d30ad987acc772717c9114485bc4189123938b798f64e457a0c4896c9c2f14189135938ba4856cc2f9617c90fd4831a415993e938e77823bc6d2708010b3a829d47e2616d5049a8810279272f810f404b24e2dba085c9a49c32cc3d661f5304e982cac3c963f139fe8859d25e271ebd042e4dc4e10a217c89389c24cc16661f530ee982bac2cd627229689cca8c3e3e36129289c7d545b7a16751fde8dd6418953e138fa9856ca5c2717230b8e4d84e3e920a9d0f318818c3fda15a9040e82fb43d52089d18718898c7646091b0ae38209c2fc60c5318f182d242ab61f5b060d85c6c130e16c7046e8a78e57220c6298f1c2a7455c608dd04c38306c3f0e1f4719b14ab8e153a2b910f9e8318c3e8e0c1b0ffd8241c4d462c829871c3004153a1d190b8c8df0c5ffa0a8910d187aea66c70c63060185c3418f92d639d5087baa6ac70801050c878643bae1db7047b82f142dfa08d90e9c873cc19a617f29931c9fe42b652263854e8798c2a460b230bf1823742b8e091b0ec34818e153a0c5d0f2e85b0c674608630a9188c8a67470c010fa38231c1836161b040d826ec18820b7117914868e18363ea385dd8e00c2e460b449351c2fb4113a0a8d05e64ca8e18021f49054e8a88c3a32171913be8df0c3a9a0a891e014fc8e137a085c9791c2e64130937238e78831224e47) (ReplayFast.packedGroup 6 0x1d1b046d8261c2bf61e29100182cd43ee9361f840087a042ea608d3056987b4c3ea60cd30b698274c3d16088b05d987bac2a1622891fde87be43e2a0c450bd282bc46d413def840085d24178a270f04de8c3bc42de0a810b40824c42a620b57066b8745c7e460af90b958585c19a60c590bb28222c188930ef840085d2411020c8105f085f8416ce0ce704538fc8c15f2172b0b938334c18b21765060585ee242df08011657876bc2f5e0a770f978fc8c15f216f9059585cac3e560cab052787c3c3ea60cd30b698774c10e614f30f458302c17661eeb0ae988a247f7a1e81052c87d644d5e1f150fd285f64500a369c9357c5d242fca0ce50be487ac42e220ca89657c20045d1e2c2f1e17888bc765e3f231597832ac2cb23c929397c574c3d013b2f857c82b3a565f08011f9185cac11560cab19c78334c13a61dd304728222c3ad6150b0ae98288c3df21e810f7887912445f0af904674f0be15f2094e9617c200418b2176512678595412aa085f0b8085be4151e16fd176787d4c2c66080b0b0587c2c2ad61ef906228291415e20a230f288b4025d9f14f30f4585d2c3eb217f50afa858e43fb216031a67cdf643e2924cf840085d242cc61fff19278320c2d061763052287c2c11160c8b0fa98334c2da60cb30469876cc12e61d2b0f4088a243de20b890f5885f242ca22f209927c598c671e3f231c90855f43ec61fb906058282c19a616d30f058322c16d61ef915c7c288c1489338f840085cac11560cab06698274c3ba6088b0a858574c4fad3e8f90b5820025d1f08010ba4828642c321e19048c82c043eb20af90a7985edc3ea617650b198202c3e1617b91c0789b124e1f08010ba48bddc501e3df7050c858643c320919053b85b6415f216f90a7985edc3b6e35630fa985d942e2215b3040587c2c2f7217c91c07c7ea41889280f840085d24126215310e8b82be42c2e0c590bb282b644fa20c449efbca5dc173e085f0f9782be42df2094f0547831642eca16fd056c853cc15e61f530b698582c3e16156b0575831ac3df20a451fde8be7414452f77840085d2417c217e1045382be42e4e0c590bb282b647a023c290a794a5de2cc60af90b7c8b1dc190616830bd782b3c18b21765056c8f1de4fa20a44963bce1dc3b5e343704674e1de2e9216631e5b8293c3e1e3b311bde85bf42da63fbd05d98562c3a960c6b0bf58240c2e0622890efe87b8c39ea1fa50a8987c542b1a0ce51eda85c442f913cb784008d0dc161e16fd159b859643d0217531f9bc574c3ea61dd30a79832ac65d52b3784008598c15b214f3057987d4c2da617530b0587c2c2ad60aeb063587a043df23fbd048187bc4188a1e4504c98288a686f0801062c85d94506f0ad90a7987d4c2ea6160b0f8589f5e3d021ef90f788311267af166318d385bdc11de0c570adf8227c18ce1ebf0f578bd6c2d8a0af90b7c85cdc2e9e158f062c85d942dfa2a571dab8def476623fbd0b6982ecc2b160c6b11448bc6a76af08010fff82ef47e460b2b0b95822ac19561f5306698274c3ba6082b04458542c2ba63d6705564a95e100237971f9182cac3e560cab0fa985b4c3ba60cb305d98574c5f2f22891ccb4de5e100236871d9882b642da614f305d987d4c451217531ccbc31243de21e8098cbc7d242ee21ec305f6826143c520b99056d8246c4ac1229786008cc5c634e2f5b0b9b82be42ee21ec305f6877b4130a29bd1f0885b043fa12b179f888556a662f2d17051b8f45e634e2f5a968bc2004634e2f5b055b878dc3d6e16270eeb8779c186e256714f382be42d8a3f230ea687f5c2e5608ab0655831642eca0cd304e98774c1816088b0eb58542c2ba61ef90f4082914188a0a230b108b40253cf080112b3826f4634e2f5b055b878dc3d6e16270ef387cdc186e085d057c85b142e5608ab065587f5c19a609d30ee9831642eca2b6784458542c2ba63d678f7c87a042fe20c4492b3c598c634e2f5b055b878dc3d6e16270ef3830dc15f216f90b6287f5c2fae0c591bde8ecc42dfa0ad91fde85b4c29e61cf3063587d4c19a60903059585aac3bfa39210f7182a643c8609d505ee4c69e3e92155b05ad8306c1236159b046d8216c3c5215a91d6d4f29e2df217d69653c28b43ada096d053685eb47a4e23c3051b82adc3d6e1737050685be42fae0bbd12894f49e5e8e25269693c27c43de209ae9293c2f14624e34c704b74c49e784e22270ffb8583c2eee16f70b7c828344a261db69113cab1c404d3c2785cf8217c113e091f0b7c828344a260a8e9013c5d24638e0b5f0adf8319c3d7e0cbf050682be42df237fb0ba78563c1192328b17354c71e458e0b6706738769c2df20a0d128982c9a558f159705068822a458f34c7057c85be4718d34c785068ea1a498f1659056c4e31e2dbe0cdf0baf85a3c6bf6154e97a3c25b414da17ad05de82f142dbe0cdf04b78769c123e17770acb82d7c4bf6175e90a3c30043e92395b0f148236c19b60adb0f6d8306c2c36091b0b8d85e6c2ab61ebb04bd8741c110e17870fa38766c3cb60c3b0bdd87c1c3c361d8705e38315416f2275b0620829045eb62adb167d4da1e19663a311a354ea1e1002174918a58232419920ac90b6482ba46e0e3307050c85bdc2db21eb1163d4dc1e10021655044f88c1c2ce93307857c8f41a460f1eb1195e4f41e10023a070adf82b3c3d620a49065987acc3ea609d30ba985bcc46613a0799fd8dfec3d620a49065985acc3d661f530b698274c16560aeb06358792c53a537fb865f85d3c416a09f11c384cfee10fe08cf1e69827c4416935fb98fd897ee7e4639fb986582ba455f531fb9d9885b4c17662289157d8d1ac757a24aa957dc2cac619622fb8fa987ac476392cfb983d8798c2dea267b04f18330c3e260af913bd891ec1939277b854e85eb41112357b0fd1823142e7a15589abdc3004153a0b2305d182374173209850ae0824f26cf70b210f40499ee3cc617e3050e8548c3d860a6d04314b1ee1492347b915e85bca48f72e1304314e1ee3a5a1f2d065f4c1ee5db6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85d0a7e8d5e28d231749056c90c0429e60af10fa994a462b6617c8b148c7d24153a7f610f5483214187a16f90bcc55246180217490fa48598c3cc617250f92855dc18de15ef0ff78f5ac18820c590f0d9460412360c45056d8571c2be21e290e7785eb46dbe3a94b188c5d242cc642e1140796784fbc22e8f0bb28316415b214f30fa9858cc2b66080b0b0587c2ca02276110f92822942b9224bebb08c7d24860214f1390882f5c3ada1d491be18ac5ae4230c010fa48310410361e1b0a8d8306c12361d1b05ed87aec3e8e0adb0b5d878a43bf209293ff0540462cc60c830b4182912ffc317490f7c90c04148a0bc335f0875b42f5a1f3705f885f22d7c31f49043187aa42d8616f921f0c5e6419097de18600859dc8bc20c36a6f0cba3cf5c175e1860082ddc3c6e45e18620875b483c159e18600979043ada41e1062082be43f6d41e18fa48206c3c360c1b048d8556c15b60b490f54878a2f5c316630bb2831648ec20ad9064185a0c78ed42e1860087d24157a0bbd11e19fd84188237c30f148236c3db60c1b0b8d8221c3e8e0bc7106e83272fec3081b0f0d8ea541836091b0fa38571c41b94761a32082002f6c30c010ba487d242b020a412d5087aec13760c1b0b0d8236c130e1ec70ead8321c118e1e2917ad8ab6c12527c610b1387adc186e5e41051b878dc3bae1de70a9b85b142eca0c59372082ef486020a0d105a8de843be217c8be30c2f1471be6fa12a308defc80815461bbd097e842f5e0caf057c85be4149e1f6d0ff682fb4155e53a10f5757e865d1e63a0b7d0ca03c177a1596bbd0c217c785e091f0b7c87db43fda0bed0e8f8227ca7431f2d330058e86e342222f1d9790704ab825ec10bf28205411ca1f65057c8553c177a6021056c5c6862cc61765062c99a84190616830b6f82914177a56a19a8e87c2acd4334372f609ea86177a0cdead50dda04808254a11c6f91284172e280f057c82644177a504104b68565aa9430bc50b6293502894358a11747829dab1434b21042f87cbc3a3e3c2f057c85d9418b209912820875b412da17ad0f1b8247c153e0bbd0af890c02964363412b10876bc2f5e0aaf057c85be413220a4f0f879c484a0820a2d053685eb43d5e31fb04d75c4863e920abd05de832bc12da0bd5047a87fb47e2216faab10ddb04445e3b2f20e095704bd8217e5040a823943eca0af9301082b64177a3f2315978553c165615f104b687d4c632e0cb30ba7824b418916021840085d242cc614f30e7985bcc3ea60cd304e985d4c2b6609f3057585fcc3d661e810be4827643dc61ef1057e82e2416520b38aae0c20042cb21e810ba98574c3ea61dd30a79832ac7e4632eaa0e0c2be42df20b0eaf60c2004671e3f23141b5db062cc61765062c91304671e343704de8fc8c7242324f0abe857c43f720c0b05058334c2da61e0b06458f9fa898308010b318320c2d061e9d052287c2c11161f530669832cc29e608d30ed982b643d0222890f7883124145a31970adf824b4499d6341bca0935048a821eb72aa0820fa9a830c370557955063ada099110e8515062eca6e40bca0c7d24bc822f5b0aad8306c11b61e290ff682be43a9d5e41857c87f5adc83080104dc83164f0820bbd2320cecc415b243010b69853cc14161f530ba98582c3e16156b0f4087be42c4217f105228b4041445784191e18c69c5eb61d373820c2644a0831fed18e88fd6a808317490b3185c943e4a08a5055385c5c3cee0c6f0af787fbc2b920b2f0eb78f5ac132216c5062c94604188a45810f78828dc3ada21d0a2c0c20043d0208d30669878cc181626c4a8c0c7c2c11161f530669853cc2e563f23056c5da062dea2ca70fb68c65c67ae28bf2e405aa0610021ef1057887a046d421753057488beab903229705e28e37c6f7e0801057c85be49a023c2f11178ecbc149e17b70b0b97404796e15f12d8087a042cb20ad9218085bcc102a3d92ad80c5d4c15a61f530b69832cc176638d8a180c2b644ef2317eae80c26f44bf62caea680c20042cc666010bce87e7419061683066b85ebc2eca0c59052287c2c11161f530669832cc11a61db317cb59806100217492e0082a042d021e31049882d5c501e084910bc8fc8ab80321ff0ed7829dc3e5e1f0f0b7e8d7ec80023b311fff85b4c102a0bb3053989aba800309bd10b74fffe100217491bde8927c766236871fde87a042da60bb30ac588a243e2a0c490bd28836243ff08010ba48ba3c2eca0c59173f8595412aa0b9f0b8082674151e16fd1cbf87d4c2b66160b0f85855ac15d6317f0f7c829147f7a15f105788288c585e3cbd0be44e5fe29e62ecf056c4c5fe2c161f0b1f3fc7be418892e7f8b318d0dc671e09bd1f918e48442de3e8f0abe87ee42be21f530605832cc19a60c490ed988a226f7f17490b3182c942e4a1f25045285c5c3cee0c6f0af787fbc2b920b2f1eb585be418b2088f0b7e8df7c7e46172b0669878cc1816088b125fc9b14543a0c44945fc5d242cc629df059285c943e4a08a5055385c5c3cee0c6f0af787fbc165e3d6b057c85be4111e16c5062c85bf46d3e2f5b051b824b43e5a1cef04b78df7c157a3f23118f85cac18c60cd305e18222c148937df9d9882b642da614f30ff98282c3ea615391afc82cac73bf0a991c904a77e793e26df057c8ba7c3fad2edf8f148db7e2a3a3c00936fc26e45ebe28df0b628e37c49be30df1e8b8779a49bf3d170f5b4e37e61de2f76946fcba7c186d30df974785d9418b2375e97afcba7c3c6d375f84008c97c634e2f5b055b8857c7e460ad90a7987d4c2ea6160b0f858f59a42bf08010b95822ac19560cd304e98774c56cd325f8fff8a17c177a09bd04d68fa3c70bf1f5304154a17e10021fff056c853cc2de61ef30fa98274c3ba617530b0587c2c1456094b0f4087be4135a2a61050687d5410e92e9f97ad8da7e2ab60b5b060d8246c2b362d5d16ce4f27e1512092d0f968f7ba493f16630ba982b4c3ea616d30f4587eac17661eeb11448fef45e35331f8f4485912463f1f490fa382b1c1836) (ReplayFast.packedGroup 6 0xa031f9185cac3e560cd30b698302c2be63840aeb4c27cc1016160b0ab58c5fc3db21ef90af887ee4148a1dfd05115c5a63dd63fbca8b4cfef43e296169bd3485d2282d317490419824cc3d1608d10f8a822a41521666984698334c11e57a69845482ca43e2a347105c45c9a617fa1f7d0481589a6ab825ec0a134c254411a17c698ba982b4c2ba61f530b698774c29e61fab0f75832ac2db23fbd042e87b742e0560698ba982b4c2ba61f530b698774c3f561eeb06558fef445217ba9849989c4c3ea64ba9847e8f4c2e75308010b31876742cfa1e7d0a8187eac18d6166b0fa985b4c3ba61753057982ccc93531e810b6c8750415a161a98f3e8540a83530a9d058d9fd842e361fbd0bde95aa6170e08dcb354c7d24a9520c55177a825ec16f60c1b0e8d8236c18b61e2912a99b2a63e922ffd0554828c2a9530b7937e89cdc4178a166105b082e84b6520c190a9387f9c2cee157705bb8303c121e0af90b7c87edcc0120bb6ad94c2004a0520a190b0c87864123209270bf3879dc3fee160f053b85ddc15f216f904b685edc3b6e7bf10bb29c10411ee16fd2d1487d4c17e652290b758334c3c660c0b04459c8a2b4531633040587c2ce45370291362548a62e9216630e9c854e42e221fa50f71877f43f720c0b05058334c2da61db3064593c22e0530af10622540a6100217493fb89bb249e921de105f085f8417920b6704538c3bc3b4e0af90b7c825b42e4e0b273df885d9418b217b938208202c181617a70fa98334c2dfa14f305f985bac167208d91fde82a644c5220b8b764c20042e9216810498854c43b920b570e8b8565c15f216f904b68585c182e7bf10bb283164e0820c4505cb87c2c111616fd0fa98334c29e61fab0b9585bac7e463fbd04818e77c11b14f498400959243b5e0b2f0f97832bc3d020af90b7c825b42ea60ad30ae98293c3e1e7bf10fa985b4c3ba6704105f987eac3dd60cab05578fef47e4616fd04818927c724217e50adc82a642a71564984008598cac12165504aa831bc173e3c2f048f82be42df21765062c825b4151e7bf1382087db43a3e16fd25c487c2c11160c8b0fa98334c2da61e8b0ba5876cc2dd60a0b0bfa88a247f7a1f150fd2830e459e94b89b2448fef4ee1261890ad9876cc17661f53066985b4c2e961e3306058242c2bea1ef90501831148d120c78b0c4c8a24d2121dfd3d4487d4c2c66080b18bf8b4048d130af10f285ea262e921e8b0ba587c542fea17a5061c85f243f720af106058311419a61e0b0f7c592262e920aeb0f75857ac3ea616d30ee985d2c12161fb30bfa87be42e224f099a1c83112ee133fbd2184856cc3ea614f30f4585d2c11b217f50b1c87f64699d43098ba488a24d2121dfd103c8240c2f4a1fab0be487d4c15e2317eb484c598c3dc61fa50f8a87a2c3ea6160b0ab58c5fc3df215f115c75582610021e810ba98234c15a61ed30ae987d4c19a616d304e98774c17e61e8b066587eac3c660c0b044582ecc2be61eeb0a85832acffe247f0b004c5d9418b2361ebff8c5d242cc617250452857247ad60c59136251fc63df279f0bdf8c30043e920c41040d8786c2a360c1b048d8746c17b61ebb056d85aec3c521df90b7c93f42f3e378f111179070413b23f23257885f94182a08e50fb29bbc62e9216630fff87b8c2f920afd0b8182ce42e22090ca578c598c45123fbd0f8a821742f4a1fa50a7e8da843dc60903057882a4c2c8978f18b3185d9418b20c450578916042afa361f0f6c5fdc61002179d06738335c2f5e3b2f0f4085d9418b208d3280892dc619a6088ab9b8c30048ce265713ab8935c4a2e21eb6b6b8c7e843d014d71bcb89a5c2eae30c0128b88775acae30c0128b88589af2e30c0128b88779ad2e30c013f38828dca2e31d6d20f08f45c18817e71a73887cbc2d8a5fb0a738d59c42d8a77b0ab38c30dc7a2e7de0a338c30043e920a9d0f31854642e320bd70eb68df0c3c5208db066d87b6c1836161b0b8d8556c3d7608870f2d82f1c3a920a85064e832241986303cafd8ddec4ebc20af917af5dec618021f4931588310485c259e1040d8286c3c36151b04dc85d9418b20c1b0b0d8246c3a36179b05ed87aec3e8e1d9b056d85aec3c521df9255887c6411b214f30fa98582c3e1673310f7c82584148a23c305e19af8295631f49064282aa46b3962b185209b2c42eca3d172f205b2c615f216f932588ba7cbc8164b1862c9ccc43ea614f32798875b42f5a23c3055b85f5c3e6e0bbd10af9e4c29e631f493820908c43c526e3118d38bd6c156e7d310beb5ccc61002175318bf820843d017d31840087f4c29e61761041087f04d2623f233c98c2174153208d8b498c5cac42be0cd306058222c3ad62d01051182512dc63080105de87e843d0220b50ba98574c141a1f530ee9853cc19564031046c508c611b60adb0f6d8306c1236171b0aad8221c3e8e1d8705e38bd6c55b615370e9b82834549540318ff687a3c3fbe22eab7e8ded84cfa14fd18fa48b7f43d5243e0b3e8d6f44178a16c53ef056f4618021f491c6f98c4499a21d170ed785ebc14ee0b2f0f97859dc18820af9040d8786c2a360b1b05278306c12361d1b0b8d82f6c3d7608870fa382b6c2b8e16bb05c38ab6c3c521df93148832bc12520a2d0bd682ef4135e30cb1735533462e922e8f2a48975443fce0b7706078243c15f216f90fdb82edc2eca0c592f60832643eb214f3057987d4c2da615b305758c5fc2b1622891fde82bc43e2a17a50be45754618021f4906208206c3c36151b058d8306c12361d1b0b8d82f6c3d7608870fa382b6c2b8e16bb05c38ab6c3c521df937d0824a4f8a23b2f0b6f85d9418b20bbd2128d5a84a0217c51b148828b42f5a685105de826f4123e0cdf0baf8c32c10b96851b0288f0bc2eca0c5923485814610025fa12ac882b648d2214f30e7985bcc2fca08150bb287d4c19a609d311179070413e617f30f598326413b209390aa082922ab230c59111790704193216d90a79873cc2de61f5306698274c13e60b2b0bf987acc13b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb67124e87eac18d61f530b6985d4c15e67b858f408598451016b8584009f6142e9173858b3197c143dc61fc32dfc5f6163c6215310b025b6163a160b0b0fa98334c16561f6b34bc5e61610021749214285a042a620b573342823e4dd0a770535425ba1611b214f30fa982caceef166858ed1853ac13a616f3217c5aa16f9f208d924bc853cc6eb22340a142c20042cc67305064082d9c9e0a08f9046c853cc2de61f5304e982cac15d614eb0ed18568ceef27e38af82c2bac8a0a1eeaa782df3e4ee0b08f9046c99c1629e616f30fa98274c165614eb34bc5cc16fa0a08f9046c8e24449397d05bcfc98fe42e3e49051144856cc176645058fa985b4c2ed61f2b34bc52416100217490b3187ffcf7f21da30bb587dac11d61ceb0fa98334c2da61dd30ba9856cc2ce6160b059582bac16160acb0635826cc13f254390f029e0e43dc616150bf287694136217c90f40873c4189239b112f887f0414d21e93048182c0c6b02090cbdfcc290c97f15bf98ad19afe64c62176aa5fcc2174a5f20b2aa9fccc18411b563f9a17c8598c29e616f30fa98274c15d614eb0ed19cde42b4579f98b319f3e411f208d90a7982bcc2de61f530b698274c2b661dab05758562c18d614eb11448768c2b461fc3233c87b8aa5f31f530a7990be611f208d8be7cc598caef208f9046c853cc15e616f30fa985b4c13a60b2b0575831ac29d61da30ad19dde43dc66f7985498a4a4120577798bc182172aef31f2f041282f3a8ef31dad05d682d7ab6f31e630f6385f1ccd71737984219f8e2a6f34e190e8e8ea5286f33681121c9b6e2baf31ded1f085b5e62cc60bb30fd985b4c3ba61f2b0af5965e662e2085cb4bcd85e43b454979847287f0c6f027138b0bcc290c10b941798fe18568afcf31e630ebd8571cbe720c54bb3cc2aec3f7615f905a2519e6142608130f8a8240c2eca0bfcb93cc5f8c17ca0c54b13ccfc4412f542798b31856cc3f661f530ee987eac2ed615eb11cc82c0af0f36f390b31561e612f21679045e87ff2e0f31f491ec8878a42bca2691302c57ee6af720c00b7dcc598c10160aeb31ec55ee618620a310ea88e872f77327f9058156ee6d7b20aeab5dcc5c0c425a1538b9dcc5d242ed63bf90fa985ac4a5215db9857982362db730c010618992643aa20c40b2dcc579416a20c5537cc830c2d37316430ed89e0e2e37316630ad987ecc3ea61dd30bb5857ac3b4615a30fc191ae2cd730c530bf151ae62f861ee2bd5cc334c15655ab98b319886411b214f30e7987d4c19a6080b057585fcc87b21ee30fd297da2c9731e630aad82d6c1836091b04ed87b1c3af61769062a82c74be7315650bf15bce63f56176b0b818204c3b4567398fd585c0a8e7315c71e005ece63e92081b060d825ece6731da9062a54ce62cc614f3057985bcc3ea616d304e982bac18d614eb05819e4e62e061da30ad182a4c691171398b3187c2c15d60a453f1cc7f0c3dc55e398ed487d22dc730c01062a829942bb209790450879e2f4730c010f3187eb49c320c41053882d242ab630c1040e8306c2a3a3a22ba1cc2d443c515439842192f64d0721da2bc1cc768c2a0a68398fb5920e619a60b0ab81cc300415421f210abc500e618021f490618828c43aa20b5114ae55f6618020c31051887c8415820c40b5ecc7d4c3a154bd98ee28210c174a1e04b1ecc7b8c87b31dfd12d05f76617220a30aeeccc6743af56dd986008752416920c091180597663e921e630f3482f943a92155b060d87b1cc3b31ded0bf15076618d678d90b6985f0c66b94ed9840085dac11d614eb0fa985b4c13a66b58b56cc20043f560c6b0b3587d4c2da61dd30ba9856cc2c960b3331ac553663dc664d992308217289b30c3d046e5e3662cc61fab063587d4c2da60aeb04758c8c43dc57f598f1083342beb3259d06685bd662ea615d30fa98774c18961fab06558fb4c2f696b598ba9856cc2a661e4b31acc7a045542259d053a8248419a14d598bb589ec411d5555984e28208c2b4545599ed08770c4ac15959860087d2494b2153b0e9d8306c2c3614fb0ead87bec190e0c9d0e8e825a4129215c105ba9a966c5320ab4a52cc3004e3321dd92e4c9f6648b320c1b04c392e64197208b90f6091e6288b31f4917888246c16b61d4904b4879a4c0b30c9d062a87a1c2e36177ab7ccc2dec3a360c5abbccc79a418a957998be2857143a5d4799854e823d4c53217dd046e52e6618020a9d0ecc8770487336299046e5f6663e9209fb0afd8246c3a360a870bad9a6628b331f490aad8221cd333094904b483272e3330c010fa48798c2c76093b060d8746c2ab608870ee38327412d20b1d04a485f8c13820ac10f8987ae2c5330a9d05ba82cf411e95c99a04c83002d9330b5f0f1685d7ae9331dfd043c552662c7a09fcb24cc7a44146144998600855b416921d49064e85704191215cd05ba50266158209c1045c57c6618021e6306019a46418821e91051885e6c3f360c1b0b0d858ecca321d3b05238776413c608b90b5c87664567209fcb28cc7d243cc67919846d87b1c440169198fa48206c3c360c1b048d85e6c15b60a310ac8878a29c331f490f318786c752a091b0a8e9686615b615c711005286672420902b90cc200412c26d70b10cc5be43b6d42198b7c8763af83315a30bb587d4c2c161f0b0f7c82912c83316f905935106618021f4920f08310412e20b490aad8756c1836161b046d832ec137609470f14877e42d0a0bed040e83214173215c2b9f4c5be4182d53e9a8c083112c7d316f9044750fa62e92166305928587c12a61f14baf4c20042b420c610f40517a62d4621470fa899aa2d3d3155b05ad87d6c1836091b0b8d8261c3d8e0a870b638ab6aedd308010ba485d4c2b667ae99b8987a02b5d316fd059c5aba67e4616d91aa989c4aa5d316fb04fd857ec1836091b0e8d8261c3d8e0a8705638ab6a89d30af10fb283112b1d30bbd043a5a3a62b660bb30fa985b4c29e61f2b1f9185b62bed30afd0a9c5bda612a20b2904685dda6a3025d690fa9853cc15b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5d2b9a98dd63b860862a1bac2edc2d1e5555156d5b5d6eaea098ea6badd8d43c517575a73a915d4d2ea1f76a2badb6e42f362841292a5a5d618020a9d0601856043cba1d5d043e823d42fda1634a73ac2a743cc60c030bf19cad43bca0c5504b28f84418620a3136dc992643aa20b910f2e875743eee1635043e82ad42ee97875860082a74180673350e8c82c642e320b7706078243c17021e5d0eae87ddc176e1ef706368960412361fbb057d827ec108e17470663823e4d36a1d0f043e8254c3b7a08f5301a8793446b969b58f3182d4c4e7a58b50ef685f8ce56a1de52b9a82d14fe6976b584438321c1836161b046d874ec3c521591045c5cad63e921e630bf1877942a3a0c55064e82594110e3e11060d830c411b67438ac5ac7b1c178e0c1b0b8d85e6c110e1edb15405fcd6156a38bd0b268218c154657358f31877943b260b930f3c8327460c2173ab99ad50d458027a35269a50cd618da096d05df574d62a6e0c6d0b9b534d63e921e6312c089cf4946a091b0bf18786c3bca5555062a832743b520b1d1f08878a4db727635846d8759418360a7aa31ad70d4d2f17a358eaf831b42c7d6a35a61a85d7a946b52550ef68236c2b1e0c1b0bcd90de2b86b16bd042e5b0d6edca1de6a61ad1de418da0cbeaa1ac7b1c2b8e0bc7060d8246c2e36179b0f0d87b6c807160358b3191654e5aa096305d28210c3b46176b0fb5823ac39d61f53066985b4c3ba617530ad982cac1616158b0565831ac13665b1530ea87ffc166e1fa7114491d544be2090d176058756100217490e7e8cfd439da0b370fd388a248eaa17c9270a87e2413620ba10f405cb56f4aa0b4f24aa9735285ab16d305d988a22b9ab1fff059b87e5c3f4e73550fa985d4c2b667b151144823ac39d616d30ee9831ac1366475512f89b1541606090325d4824328eab08011dfc83124e77209b11cde5cd563cc6176b0ed18590c1486163f30ec8598c192654d8aaaac221c2d0e0c1b0e8d8236c18b64038a4aac7b1c2b8e0bc7060d8246c2e36179b0f0d87b6c15ee1f1f201c599562f861fc304d75e95619960acb0fa985b4c11d67b14a92ac7d243cc6081d0449996e43c516c558ba48598cbb2a0a430ed185dac11d61f530b69856cc15d6158b114487b8c192609930f8a856943b4a17c905d487c7c3e921e6304c782d3c15ee691936dc85e6c18367918aecac598ca9b21663054996fe2ab2b72190f4c85b628b2b5a9528ca92654166d69958b4c87a02932b1f9738cacbcf478395195840085d242cc60be10bf09a2543ea6176b0ed18290c10ba30a91ffc56a56174a08430ed185dac3ed608eb0fa98334c2da615b30b0582c2c2b165b150fd39fc54166d589584768544ad12b1663040582bac3dc61dfd0572821e2fe2b1749114487c542eca0ce504fc85f242d620904bd8ac2cacd2f15b15840085d243c621531048254c563b466839048250c5618b60c30be8ac23ac2da61d730ac596452ea2b345d0b3155456130e0c1b0fc35145666061662bc8acd54c120559158ba48598c3ffe17250b648572413d243e8bf0ac5d242cc61f2504fc538562e9217a9146c558562cc60cb30b59826cc3ea616d30ee982cac18d61ceb37bc8568af82b79850b8f9d052d82b2c7b0b6c530565a3a5fb8ba0ad5e943b46176b0fb5823ac29d61ceb0fa98334c2da609d30ee985d4c2b661f7304058582c3e160b2b0ed582bac2fe60b0b0b458562c18d616f304d99b79411f2249cb6f2c20042e9216633e729eb94edca09f9047c9749417c217e10a80958943c0a4bd90bf287b8ce9321e58bb72c20042e921e31049887e22f5cb1e1529729ae143a2e0825048b54b9613f222890f0295892f9cb158533328217419ba08f9040085d242cc628810b2c8316416c21ea10b3087a043bc217e10a938569c159217270ed388794fcca616504b182394b2ca1f153cb282c9c18ca0bf90a92821ec18f60c1b048d8206c10b66db8bcb2c53f43a7159658f0a8762413121d050f7c85912c2cb1663393487b8afccb0a9d0b318208c3f861667283287b8acccb08010ba482a742cc61e310498854c43fce1697042487e243d4208150b2282d8410461fc3042e8565c2cae1ee3066e85c34a0cb0bad0fbe8da045bca091b0baa827ec3b0e4398abd2c20042e921663047c9fc943c6209310a9882d5cc94a091704128745c18b27ca50fc482054a54a1f530fd585dac2b461fc33b5287b8c10267779048185cac19a60bab05fe5da962dd61eeb066985b4c17561f2b042e82b74e54b0bfd048154a963e1670450fe185912f94b0cb304d987d4c3ba670450e75905e2c94b6d850b02878543f120cb304d987d4c3ba60b2b0e759a5e2fe4b08013be291c94493a404506358308474294725840091894ac4a5d25114482eccd1d216d306108598456055d258400994941842152111c985b62ca4b0801209287d4c29e628810b308bcf43d0266690f2c50496100217530fb987a043cb21661193655896114e08250f935189610020843052199c1451020c210b30820042e921663042e85cac3e560cab066985b4c3ba608f30f758574c3cb21ee30f408a01415ca0be10bf089ca2df8b1e150ec485812ef8b1659062c90114d78a084305219ce12d78b08010ba498314102a1e150574823a4e38a1f530a798a2042cc236a10ef085f842a4e15a72b6285c9ae38b160b0f859c1143df21fc30ad18591429d60989120a55b163e921e630a7982fcc2ed62881049c955643d420b6105938599c3b4e21e505d690de42f360c5b060d8746c11b61ec70b439c316193a50c58e8e8bb7ac18b08010ba48598cec8a1de10bf08580415924d450ad1821143f861f85382287d4c19661e8b0fc487c54750a0a132a6c535162cc6176b0fb5823ac3ea60cd30b6982cace08a17f30b458562c10ba0963047287c5415ba2fd8bb22c2004a48a15a30bb5853ac3ea609d30ba985bccf709524584008598c108a1fc30fc29c1143ea60cb30f45831243e2a1661050987a045ac61ee2b822c598c16560aeb2cbc501161002) (ReplayFast.packedGroup 6 0x1ea2b8eec217419561dd30ae99c862fdbb6b9d276e858faddbb2631062553b7610ba0b2b0fa98312c3f56176b1b4982c0cf9ba166304b19e1e4138a541cbe6ec5f14bb295cdda06e85c0c3f560c6b0fa985b4c1656164b390c859d4a1ba70dd9fe897572a1bb44ed356c5837618860bdca06ec5d4c15a61f530b6987eacb6b9775d95508298415a66ad90b6996d76e2d21702b5aec5d4cce3a0ad2b9aec7a343ea25d1d23ce822fcbabb08010ba48598c3ffe09530b8189c746e4a1fab0435831ac3ea60cd30b6985d4c2b66167304f985b2c2f96092b0595855ac3e661e2b05f58592c11d6088d042e8777413ba08d50f6a8b3e43d461e810a8a87f94142a1fc50ee2827143a420b210490824d410e255ed0b1182bb48a2a169304ec937b28f3b08bf04a990e74d73b1f7d0b6e82b742cea6fed358e50e76100217490fa48598c10ba0b2b0b9587cac3ea60cd30b69821cc18961fab0f3585dac3ce60bb30f75859d414ea0b033f8e8258c10261cfd0b098784cf0f21ea33a76854543fca09c505a087d041952541d0be485d343e9a0ba91730829a43f220c310bcd8306c11b62f1cbf8ec598c3dc65d950549877142e861ea2b38ec7d4c2da61fab0f759f472d63b0c4b0b2587d4c2da60aeb06359f4767f7a0b02ae8edb7b4ea3a08bea68edfcb43f55751d84a98598c943a6e1d04b194474d23b085d2eca9eee41655511daf0e82b743b467e1dbf9685daabc3b3059390c5b8762cc61ee33c3c87d4c16567045042e8768c54623540a50ec2bac3dd61f530b6987eac2ed61f2b1c9485c0a983b3681142887522a83b1663200e821742e561f2b066985b4c3ad61eeb0b1192fb2803b1f7d056e8c8543d456fed8b318312c3c961f5304e982bac29d61ee3054987a8a97db34890f515cfb62cc61f7d056e874d43dc617c30f515b7b62f8a08bea6f6cd76414d217c8aaf6c5d242cc61fff04b18544c2c4616ed112082324123961ed860082a741692155b0ead82d6c1836161b048d8206c130e089b0b3d875ec188208dd062a8dcc417817cedbc7687b8ab9db0bc50be2856da99db2c930b3a5d3b62cea15d5131882e2a89db2641042e5e3b615d61eeb0fa985b4c3f561f2b1148583b63e920a9d060182c743ad27e790aec961e2aedb0b3f0bf159db63e92456d0f148236c3db60c1b0b8d8221c178e0c9d34d68798abadb15fd05815b5b6153a516d0f315d5b63e921f4720b68fc428adb0c010f0d82d6c3a920b4906048d902a2db1e8304c18218a82db1f49066385b1c1236171b054387d6c193a09690ea45e9b618021f49054e8798c5e22091b052d82d6c147615470663915643a920b490604825a4141216690478832741382088706438306c2c36163b0b9d87b1c3a7617e3055c87764e75a0863063187f743b8573ad8f318788c3b261d590abc5f6b6ef321d48aed6c7aa416916dadacd6822fa9b5b0c01061899264188208f10f9082522b35b0925059b5a6b63bda094d0bf182e4c10c561adabec87522835b16690f145fab63d521f48af56c56444a016ead8eb6822fa9d5b1e632a1a8e044b15966ad860d85e6cafb17aad8fa488d743a9216a92bec8798c11263e10a156c206c11b62500ae56c75c42cda235ca656c28342bbd74ad840085d242e7215390ef082762b15b65b9062a8954c16f61d510e8d90c52815b0bc5059b5fcb669b27218af96c221c49025554a796c3004153a1e6312c089cf4b16a091b0f0d82d6c157615bb0fdd823ec15f609fb04038781c3b0e08470aa385d1c198e424d381682f64b45a09e322ba855942b021e5d0eae87ddc18aa1ded0b729e3d4ad9a6ef4ad16c3004153a1e630bf18779418aa0a6504b29fdd47c220c3105189b6e43aa21f390e8c85c643aba69b50fbb5c0b618021f49054e8798c86ea1f793566917342fc61de5062a8e4f42cca1e291f088236c19b60c1b0b0d8741c110e1f3b064e82e4c3f2608630f61986328b9b0a9d0f318278c3cca0cc30ef68315414c616e5040e925344ac21df9061e82a12ad9b16872aaa8746c929a0c5b36545ab363cc66a4d04f185fb43bda5ccd040e92532b99b0a9d0f319555455b60c9d0ed38565c2dbe17cf04b78337c2abe20dd044994954162615a50b7e8315411b6086305b285b9418361d3d044c82a8c2f361dcd051887524142215370b9c82fcc2fe61f530669856cc15d6098b1144945a2929b0c010fa482a742b021e5d0eae87ddcb49a65b9062a878a42dca08db18309e3d2b49b08930f315a9363e921e630bf187794d09a0c54a126c7d243cc643f52b8685f8c19261de5062a82694c91a478d3426d3e34190e16870b0d8746c2cf60c5b0eb2826a414614f8d8fa4832743b520b1d26ba51e3618021f49054e8798c727a16650f148f84411b60cdb131e828c41836161b0b4685a6c3a0e08870f9d832743eda1f93374698636143a5fb90e8c82c643cf16e8d860082a742bda17910ac082b043d82154d05c18270c11ba629904ef85b7c12de0cdf1ad88557c12a616fd19fa5923618021f4905db85a3caaaa0c9d0ed4854747c220c3105188754418821ec1352c8e2f2ae1b0c010f3187f8c2fda0af70ef68224ca4aa0b13040e8315411b60b650b728306c3bf2169b0bcd828c414221791052082b043d8216c10f4288d749c1a6d750fbc958329c1b0abd047a8d6c2ac1b1663200685694117e0953210685a0c3d6e15bf044c9a6e2841b09530b8f9d03411de1ebf396a5d0362c861da30fb5823ac19a616d30bf9831ac493a72d5044c8c972801b08010497878bc2b9e1d2f048b82f3c3e4e09cf0fe7820dc12a662690b7e82e8460b21e80a1fac2f64dbea1ded3aba5b7d63cc617e3273a877943d1a0c550532934d42aee7875063b5c7d62c361d19058c875743e761647125e5bbd618021f49054e8798c4e7a58b536ba90dd4feea09e322ba855942a320b190ac0879743aba1f7732dc831542dca76b53c7ac798c193a17ed0589858d410c638bd04e682a8afeeb0c01054e8798c2fc61de5062a825947c220a3136dc87ce43a32))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42f90b029798e90721cf2b731c798c3bca61d8bb31dc9f43cc556638f728328accc715e52d3183152f4c71ded3a015698ec8fa1e62b531df3b42cc54a638fa487f249f4552638aee82172c4c709050e8582c2c3ea60cd30ba982cac39e66062b231c320c2d06092f392185ebad0c70b57048b96c54b7722340b031d565410b94063866185f8aff4775e92fd1c5b64df471e99042e53e8ebc7267a2bbd1c7434146157a3841e8298acf4754c332619c68cab4631e4b5d1d8e8c3cfe175f0b96832fac7475da304ef858b4177d5da38a969b262db471f7505ba820f42c6955a385f69668acb4709d7062b878b42cad59a38b1f822fc93471e2d0f1f5c68e9a4650a3048493a8c18aa31e53d5196a8a9d471d7b3d118246c14e20b5b05a45ea8e2e1a7a38ad51d528c3bca6623053882d242ab60b5b060d8246c2b36085b3e915d28e10861512aa51c798c3ffe17e3040e85bfc11be5d230b9685afaa1471e630ea48556c16b60c1b048d87fec120e1d7b062a8c794c6463c010f318214c3f9a0bed054658c8e3cc617931e005f48e2d225b42ae91c798c183a17e2a691c7b1cef7a0c1b04849148e2ab61d48bc91c5f5411b95923a4919afe4134549238b3187f0ca9b151238b318220c190609a2bf11c2ffc2b7e172d0b6f5388e2bfe0cdf0b9687afacc471e630bc99288af4470c0104bd8ee043af54a2386008798ccf861d490aad82d6c1836091b040d87fec120e085b0ebd85fec18820c55042987f34185a0a8d065085cd417da0c030be8830c43b221f0cb3e1c30043e92090906208206c1836155b2ed654f0e130e1d8705c38306c1236171b0aad82b6c1636557cb2e1c7abc2c5a09aebce1c5f243eca1644b4e1c58fc2c5a1e3eb8e1c7d3c2c5a174eb0e1c777c2c5a0bdebf61c5bf42e061fab063587d4c2da60b2b05798cbaaf587091b14c056b0e100275e90f4085a642db152c38ba48598c2f921f250637857bc2b9e68430b025530e930664c398f28300486860981053882d242ab60b5b060d8246c2b361ec7042d875ec18aa6b430fa4877942b525b438ba885f42d6873c010f3152d0e153a0b23063185cf43e8943438fa48798cff065c4304f19de0c3c464afd2881831542ce209e50ef282d242ab61d5b060d8586c2c760cbb0bed874ec13760a470eec877e42b521fed3b4190f82e4870905202185912c4872161054e5090e2d8a15c504e75710e3e9258432ed65310ed086082eba21c300418823f7906445110e2f961f530ae55610ea0861e62b421c20043d32169918205410e2ab60c1b29815010e73a21d0abfc1c2a7418ba7783040e96e0aef071f490f3196ff42f266303062a56e0e18021e630bf187b1c138e15c7060d8586c1236155b05a38786c530244bd0ea49aaf4154559838fa187ef414c54983bf5682d2416b6091b0ebd8315439ee1fff2541854faed070a9d0f318300c2d7208b90f8995262d5070a790eec52a0ece060c0d047c85c7c2e7e176f0fcb98cf453c94c838a868577ae9070a433d5e5520e2c861da312e882132f1071f972c41d8cf43abd68838ba48598c164a1f2504778573c2c865314af81c798cdffa740305898218aae070c7d063159c0eb6061e62a381c2d2467861684ad81c556c61820c1b042994c0e3d8e3c00b181c75ec12360b5b2ed65740e18025e3917889d5b412360a5b05ad9180c169273fd04c099db411e151038fa487aa417da0b490ead87d6c2c36171b04a385b1cc6e94603860082a743cc61e1b05ad8551c198e44bd062082d2410c60c5d0b89915f2e8071f4920018246c16b6456d0ea4879a418aa157b0b0d82c1c143940038f31875ec2b8e7278b7fec7d24198e16c7048d85c6c3af61f5b3ed656ff63e92597d2ed652ff612865894b9fec7d2416920885043187d1c18366dfd840d8236cdbb21e28aafec30043e9216090484878a411b60adb060d8246c2ab61e1b17ad83102bdfb1f490ea48556c183608db0ffd8241c3c520a8d0e8e87f3295fb0c010fa4825ec2af61d7b060d8586c1236081b046d8251c16b60cc705a48752410c6457d0620830243c5216710f388770abefb0b492bbe875229efb6dd90b38878a2aefb1f493d3e8a6028efb15090ea4886742e896b7d853282a1296fb17c90fb288202a6fb2f012bcc58df62f8a75bca1bec246c3c3657d8aebec200412c21675046085b62aafb0b492d3e875228afb157104b88770ab2fb0a9d0aad87d6c1836171b04c385b1cd1797e7d854e8206c16360c1b0b8d87d1c170e68bca33ece52c2ba57a7d8504936f2b4fb0c010fa482424bb79727d842985c72a4fb1f490f3182d243a9215710538878a43cd20c55323ec224c1439447d854e8206c16360c1b0b8d87d1c170e2cdb0631501f62e1a2580bfdec7434fbb15fbd8663912f42f7a0c62bbdec30043e921ec70ae382f1c1836091b0b8d8556c3c361edb05a487524bb7b0c410b04936f614e21e28badedd7a415b155bd8ba482e944102094305c287d94120a0bb10be4546f63e92081b0f0d8306c1236155b056d82d243a921e710b04878a2f57b733d0b3156af62f866fdcb55ec242418814abd8fa48798c15b61ddb0ebd8571c2fc61de50a8e8fa8418aa5e390f14512f6153a1d8706639a2f611ba0c630fee8218aa17b1fff0e7e85bf43dda1f111e505bcf668f60848a79ec7b0c3ae2086305a485b1c2e361f5aad9ec55143fca1e44a59ec7b141889733db7ee8258cd239633d8fa48798cb47a0ca5055287a942d4e0bef0f0f8315412a6157b0b0d874ec2f8a166337ee8258cd23a4e3d3a8e9a0f29c7b177d047e853f416de0c8f05c885ae2b47b1fa727ee5a8f610021753046982b4c2ba66f590fa98334c2da61dd3051085dac3f161eeb06559cfb410b9683d938985c0c6e4a1fab0fa9856cc165657dd386e5bf76943a6e1ca7eec74fcb7b977dd85fa87f7aafbb080112ce9ab6416820ad0adeedcd74117e09532e6e9fb749bba43dd8f7585b4c15a67218b6eec7d942f914dddaaee9ad74e43155dd8b319c7743efa0add0f7182a4cfc3a) (ReplayFast.packedGroup 6 0x42cb845382cbc15f216f92ed998ecc149e1f0f0ba982b4c3ea616d305f987a2c19961fab05d987bac7f7a574b0672880ac493d574b8b318da842f4a1f15057287b8cdde20afd0adc8240ac697650b1c6f92c2c15f22afb05278d1ac757a2e6ab2a5c5d24b2161ea1328592e2c2a4e15a70bb382b9c159209c90453857c418920cb30b5987acc13661f530b698274c3ba615b3059582bac18d616f30e758fef415b216d92d398316413ce1727042e87a643dba0a990f9385c0c164e1e25060682994f71651b3050685e9c8f171fed383c5ee2e180241a935c5c2384f6154b8ba58582ebc3f5e167704578abec83162d2721059d62e100217530fb987a042b620a490f598da1c13a616f32d8582b6283170801062496c04196616b30f59826cc6d0e1f530b698274c3ba61f730575831ac2de61e4b0e758fef415b216d92d39821bcb6161e813845821743c4a1e9904e75c22e10020c010be082c8410ba1edd0eee85c0c18ea0c0d0657906a4f61716e1062056c2e10026b0b850087962961708010af88312419661eb30fa98274c2ea60b2b0b799482c15b1650b840085d24c2161662ac85c20042e92166329799882cc21717250f9282a9c165e15f10624832cc3d661f5304e985d4c3e160b2b0b7992cf4a417165911555882ebfe616aea105c7d4c19665c0b9d5e8b4aad817400b06575302e2e92095338dc969cc2f921eb11dfc5602e10021db105249b054196616991f985002e2d6a170d279657fce100215f10624832cc2d661eb304d987d4c2da609d30ee985d4c16560aeb063585bcc39d60ad90b6c8596418b2085d104e87a643dba0a990f4082c9c2a4e15a70bb382b9c3e4e172705328fef4aab2170304f3830343c4a65b927569a4648ae952f385d08598416c264f2be79c7e247f7a1eb10ed88da843df26c72b279c7e9cfee544f3854e903ccbf7a0a630fba823d4197a1e3d046e503ce59b60a9cbfb9c20042e9216630f4085d4c11a60ad30f6987d4c19a616d304e9832cc3d161fab044582eac17661eeb0a85919cc2e4a1f250abb829bc3bde081f04b782cbc87d2407d0af88246c3f1216450ed882f0c2b9e1e252fde519ced4e615f10b57569ce42ba1da2b539c5d243f121eb10ed887be47f7a17c90b579b1ce2cc66bb30fb2859143e2a0c230f718784ce5496873840085d243c621d3105ab9b0d419660ab30fa98334c16561dcb0fb687e342f1a09dd042e5aece2eca0c59259e5cece2bba1ddd042658ece10020ba10b3087a02bb67080106558abec3ba60ba10b3089cba8b670a9d0f3182c8c2a4649b3846e87d0c2fc551b38ba4825bc2b2e1da70be457ace2b7e092d053f53acecd6617370596832facd671e2d045687cdaf5671ee91cd883122d5671e632f818287413c60b13299950ace3e92756d17888246c3c360a5b05ad85d1c16921d4933b6918cc18021f490f319740c8666160936ec8282412d208f1064e82b04190e161b0b3d98ccc13c617132999d890c15456333bd368759286671f490f31878a411b60cdb060d8586c110e1f07064e877341726171ca499d584ca4660c0d17888246c3c360b5b05a487524b4661f493d56918ce18aa4459313c568ce3e921e692519c78a4cd5a08daa919c22fcc46709533529873dcd1a61f493819878a411b60adb060d8246c2ab61e1b2c699ab4ae0670c010f31915b412361ddb0ae38209c5e2215ed3d3182254d5a653c328de858243a3a58d30bb48556c3bda0c1b0bf18241cf3a615510b68831042ae271d2bce9c2a743e460c530f9e830b2e3a70a9d046e830d4c3d941d3844687b32fda716630fd5821ac3ea60cd3057582fac3dc61cfd3a5156b4e2a5a1e3eb569c78fc2a5a1d5eb969c5b7c2a5a0a7eb169c337c2a5a087ebe69c236c15b60c1b048d8556c16921d710ab88a604139d58d390a083002d1a74d530be2823e481a6176f3c415034e100216630b2a8795418de0b9f048f85ed4d63a0c4b0b258792c3ea616d304e982bac18d614eb3c9c5754eecc60c54b6a9c7ce418a94d538b3185e7411060c8306738335c2dbe1ea30bb5853ac3ea609d30ba985bcc3c9617c50400823e4bafa7219056c87a0416420a74b529c20042cc61f972dc985e743f3a0883064182a0c19ce16df0adf9f88c3d46176b0fb5853ac3ea60cd304e985d4c3b961e4b3949820fc3eaa084d0bda859d414427b938f2087a02b72717c50e7b823e4eb2573938b318768c2b46463504219764e2f863ff8b6c9c208418420944bac9c20042cc6176f36499ae8cb10616550f2a82e7c123e089f054f85ed483b20c4b0f2585c0c3ea609d30575853ac3b4615a3040991ae2e5270b0d17889307446ba31d121be5724e19ba08dcb649c200418021f4931898306c2ab60b490ea4832c42c1209090f1482b6c12361e1b0620825c4d62616550aaa8247c113e0bcf0b969520ad62758830eaf85cb42c7d53138ff19f3b2c6271f49046d8276c3c520c01054e858243a3a1d492f7e8556c183614fb0ffd8241c3a8e0a8d0be6832f49c260ca1065a5384e2ed23ea12b315584e2d6a1f9732095184e3e92170d203e88d74983a091b0f0d82d6cafb27aad0bcd911647e214c138b2b9968cb57a15a2b209c5cfc9025441384009d6f4ebd2165924d45204e18021f4914f28bc4412361e1b052d8256c16b608fb057d827ec3b0e0b490ea49b38c89c670e314c08310411e20c09048485a843e420bf90f1482dd419b616db1ec88586c3a3608950f9d824ec4d621cf70bb7822fc2f8a76e384a9858fc5fa216af05a7878fc3c5a1765062c9f062a5c70b033171c9fe47a6142e38f57826bcb9c71e2d20ec5b38e18021571062085a843c9a0b74a271dc38cf1c70c01054e831042d426da2b871c3004130215c1314c82dd4156a16090a84969f4a7f24498b3b1c590c8ec71ee30fe18268ab6c716c504375ad8e2cc66fdd0f71878b4f1da0bdea1b1db7f43e917d638fa4828242dca22b8a6b1c741cb4c575638e7e8544aaac7161f0e77823bc12a61e2d34415a58e10020a190b0c8246410ee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b0f9587d4c2da61e8b05d988a2459696afb84b28315295f7170d0a8f5cbee11f20b6105819ad74b1f57cfb8efe85abc2dca0b4ea67dc574c4be174fb84d887a02a9f70bbd048f593ee109a0a493d5c8772ab1f70c6b3bbd98b8a91f71f2d0b1f5c3ee16560cab0fa98774c126614f30ae998eea9ef747390f315ddee7e3a667aabbdc56cc17661f530b69853cc15a61f2b3b3d5cdeefd5a235ca9bdc7d2415b608bb0f148579416a20978a6bdd57f4bdf9757b8fa385b1c1836171b040d8236c3eb6557ca4bdc79fc3efe15b730bdd348c5801417ba8ed85794fcf15e7b855d856ec3bf20a84bb3dd8eccacf7085d333dc200415b2209d35d5569ee3cca627ab53dc56cc44e21f53047e99ce2c4f70a9d0f3194f0c9a4655fd0bf1875241986155b0ead87d6c1836161b0b8d832ec137616c70efc8298cc48644d9054253eee3cc608db0f6d8306c2e361f4705e39018c10c54bbbaedd82d22e7771e8f0e7c8753ac777259d220950eee13e617f33a56576ee9efa1f48b6dddd6ec3e914dbb8f169eaf2eb77456d0f38878a2cb771585321d82cdc3f4e46bab4ddc2004eb7a75e93fac87962c37716e53eb1831543a9228510ebd53aeef2b6091b05ad8331ccab546bb8b8f873dca87672bab55dc28642c3208d8b95dc89c4fe760ba90fa482d3c2dca0af92531878a4e52608db056d8306c1236155b04bd8a60416920c550ab89358afe7717490be4824a42e921663042e82cac2e561f2b0455832ac3ea60cd30b698274c3ba614f30f4585d2c3f5608f30fe58752c139615d3058182a4c13261e930f1f82d3c39ea16e5057c924cc856646132e1d8b9843abe1f15390c854a43a520ad90efa879643eaa093520e9570ee134a1da5062a97764105d543b940294b8ac8775bdb059b8798c2a124d23174e875242fc6155b05ad8306c123609db0ebd9476cabb61ee504498274418a95bdb8e8e9cf6c166d4bdb8b91912f2e7b71f490f31854249a461d490bf18556c183608db356d5576e463a51dab2edc7ba4171145db8f319348cc3b159dba9bc83102d3b7164304d15276e16b609fb26ad5476e3e925a190f315076e2ab61d5b060d8586c3ff616070b4685532cdb70c1b0fa351b6e3e922e9d0e8e9ab6e103a1e28a56dc58142bba0904a96dc779cb9b64cdb3e6dc7454c8b55cdb8bc48545410914cdb865985acc3d661f530b698274c16560c6b0f258874ae1b71f4931cd8798ac1b74a6339495036e18360bbb046257d6e153a685b058d911f42e360b232b5451d6e3c520c09062056d6e153a40f329ad9e48c11e9535b860098a6481e61fd50fba9b56e3e6a0c40a6adda16c16926ce30ea45956e16921e7133b65e56e3e921e63056d82a1c2b8e0c9d0ef682fb4fb357e5bb42d9996abcb716630fff85b34199a1693048e5996e3e9269e929749be6c16921d49048d82b6c150e0c9d0f54825a43c516c5b859a85cd411ba083506205916e2e2a3fbd05758f9e4d869685ba82d8300290b70c9d0ff68fdb2a0b70ce10f708310280b70c4326cd8768abf37091b37cdc761c198e44f2bbcdc7d243cc609870ec38306c12360887056d8571c193a639b8ff685fb4fb373ce10f145766e153214fd05ee5366e4ba2309cbacdc20042e9255ab0b8a820543c2a0ae9047490eac87d616310f18824c42a621d31051387f9c2d2e1757056b8745cdfd61ea105b08565c2e1a4b1b3c4d8246c80fa0af90b0b9aecc11160cd30b9582172f13709fb0ec38331ca136085cb84dd03cc3ee9509b859585cac3ea60cd30e8585dac11165559259e8275c16b244f337e287894122d4b1b854e83374ac363681390d8246c1656172b04fd8761c198e1f530669823742b96176b044598a64aab216450baa8275c1786084d207982e0c2f45561b857c9cfa42c2e0a99062c9aecc4fa242f8b90dc2a746d02091b04fd8761c198e08dd314c85d54e0360c450f8587d4c29e615cb31f590be2e0371f6d3ef58a3e4122e09d70f12913cadfd70849065982acc3d661f5306698274c16561dcb0b7982174e76616d8b1f5c5774109943eb8fd39e7aafbd755eb0aa185c2c189a1dd305e5557ae16b2085d0aa187412f3d717490b3194dac3e4a1ea7044b829bc3bde081f047182cbc2be270eb0f5082e8416c263b30ec4825bc2ea608d3056987d4c19a616d30e8585dac11160bb32aac9aecc2c3e164f057c94b0c3c4a400ab875c200480d653e9062c8596410ba4bab0f4085d4c11a61f530669853cc3f560bab0b6c87b74e549536b840085d24a756646b05d787ebc2cee0b170653822bc2f9230cb17359302c2b661db305d99a3a4149e086f0fa98334c2da60af90a798312c3f5608f3056982b64b6161e81111882c843b62085d04e7877743c4a0c7538459b02ac8d708010ba4857c42f925b010ad987d4c196614f323d5501ae10020b2b065587d4c3ba60cb30a798574c8f570849056c856c4d75716590f4052eae2b626f3d104e54eae174216611b5050eae2cc616e305b382d5c493a32631144556ae2cc668732a95829f42dc60b670fb387d5c3f3e1eff0b4e8758c3b5e15f1285587a8416c263b3066f85d4c11a61ed30fa98334c13a60cb30fd58222c2a161f89124e876c412a61e2f0f7c857fc3c4a6bb311179002c119d50ab840083124b6020ab30b5987acc19a616d304e98772c12d60c6b0b798927415b216d904a985964b0161e8105a1856c411821f6d0626554aef056642b3a159c4ac96160b1706539952ae2571ea105d08598416c263b30ba98234c15a61ed30fa98334c2da609d3065987a2c3f56088b05d587bac2a164c2b058b8329cc9e54c2b8af89f3cae8571ea7044b9952ac85715e106139952af05708010ba498d2c1742166105b090b2c2be24dcb05f085f8417926419057c85c9c18b217650bdc8302c14160cd30b698782c19165db935d9822643df14dcb8ba48598cc7661753046982b4c3da61f53066985b4c13a60cb30f4587eac11160bab0f758542c3f121eb10ed89cb2c3e4a6bb3057c8593ae5971ef91fde9b1cc6d41) (ReplayFast.packedGroup 6 0x38c10f405f55e16561f2b065587d4c2da61dd3065982ecc2ba67ba6acabc2b4419a215110f089dba2a2af0b770b3785e7c18be1d1f0f1b9d25c98ad76578adb855b413bd66578fa482b6c150e485aad2bc27ecdf356a578fa494ba4df36091b056d82a1c193a5c578a8e87474aff54c578a869de6cb12e4397048d827ecb52d58578fa4943143cc548578f0d94de412360bdf0ae3824b45802795b0eef53e5e90720ab2bbcbc20047e466e270595832ac19a21f530ee9832cc2ba62d4d05c450e5e3c363a95048d82b6c2b8e70dabacbc598c3f560c6b0fa985b4c15d608eb23b15265e2c4a4bbab8cbc7eac10d60c6b053587d4c19a616d304e9856cc161608eb0ec5956f413455a97860082a7411ea1f750eea82f54dab608dcbe4bc30143e295c978ad9909e43ea67878ba4bda16c2a1a1e1b048d9625af12f0b23126d5625e15b60a870ae399f1ae12f170d39bd9184ac12f69272d935025e18b20944bf8bc7f142b7a40d2b78bc2ef4802d4f1785b082ef44e4a58e8b38bc798c8e2f15c730ec5ec5ed7160c00ad8bc2924637a0c48a58bd3dec5e2173178ff494c5e83527e5ab18bc2d6cdf4d4317840085d2419a20ad1048887444f5d155178fe09185aca2f0801288b85b6418421e8104a085904a2cd511785ac88bac555641c0bf0bd8ecccc2e0ad8b70bc2894124a0ca73b3d8789acc2f58170b6c5185e18f217b91c9082a643db14a17840083084f72655eab10bc2004f9b658170adb87894144a0837061b9905e2d326baaa20bc5c34824d7817a2099a6eab02f08010624829242a4217410f405805ed5760800a00bc5c7c39ee57e6aff3c7ea412a16fe78be294ce29fcf155b3bf3c7b6cdf4d57e7847c9bb9acfcf1f49054e8798c10360a1b0f0d82c6c1836161b048d85c6c12f61f3b0f838591c3f8e0adb0f1d8571c170e17e3046e87794d64e1e2306299369cc1da1e28b773c7e5cadce176f2f9355b9eeece69672573981a4de4e41a7385352b9e100217490b3185c94114a08e3376e859d414ea0cd51e9887d4c3f5617030581933b42e560cab06698774c18160bab0ae982ff448f21e80bbb3c594c3ca61d1535b385dbca9b21662b5b3c23f411aa167506258592c12961f530b698774c2ea60b2b0ed5831ac3de61503155582ff2d2cf08d511325259e2ae61e8b2c8a5459e39ea7527042e5059e17da5d78bf33c5e6c10b60c1b048d8236c16b65926b333c281c2c0e1e07060d8586c1236081b046d8756c2af6170735d35719e1836091b0e8d8206c16b60c5b30d682d22f0cf285105a45619e18021f490518830c42aa21f210f1482aa43c915fa7847e9eaf2df4f166d2c9353e9e4ada179abbd3c7d243cc60ca5055283152f74f0c4921d382922d74f0c010fa4875241692527d35fd50e9e100217490b58826c461b14da78fa487f2412ca5d52b2d3c798c82f609e30ef29abec143949a7840085d2413e23b58b0d3c24843d0141a78400859d414ea08d5066a857143d020b21042e82cac3ea60b730a7987eac19b217030b7e85662f94f48a712ce856cc17661f530b698312c3f561f2b10e95629e12a678273d5e5229ea64e0cd0b853dfc9ce43208d534c35029ef04e6986bf93c59d4be4f6069390c5bc9e1896164b3b93c7d4c2da60b2b2393c31ac45217b27a531924cab64f4a6331195ac9e2a3a1de504918314aa64f09330a9989c4c3ea616d305958592c99d97527847e82fd2aa4f1663056e82ff4152609a2ac93db6ec16916927a5319584a924f14fd054c9aee2a24f091b0f0d94e1a824f7b8b297497e6c6d016e278499854cc3ea616d3059582bccd5d17a278600825942aca2ae11f088246ce84d622786008571ca86a091b0b70823846ef174278f0d820c4146217213d855e09ea04e17031b92831ac3bba3a14a813c5b743dba30390b3a5ff1e2cc61e130409873f4120a1d8d0aea59f1ee1b60c9ca3e3c7c543b720bfcade3c24fcc78e16a70bb382b9cfe8d63c78fcb9d71c8b8e62e30b8185bf4f38d75c78f818307c13fe5f46a2e3d8b8cde8d79c784008217416560cab340387d4c3ba614f305c58312c2ba60ad90b6c9d61c10b20c990f4082964164208750aea85cb43e5a162d0fb79331c167e5f46a663c2a743cc61d830b3f87ebc2d9e17ff36b6826dc2a1216e50fa38fa743a897f478fd397d1ea28e5946b7a3c5c0c10ba16fd040082cac195668070fa98774c29e60b8b06258574c15b216d93ac382264193267070f4085cb4164215d5043a5651e63ca08670f8f82bdcd70d5147860087d242cc61631059885cc43e6208970b6b98b8c2e060b03057e8a014f8d2085d0f0b82cac3e561f530b69853cc3d160bb30f7582b642db275870f718216411321e39058b8264c2a2e08250b7287c543a8a1f69114482eec17ce0c1b0aad85522d70f08190fcb85cfcf30d5387860087d8415c20c40bec3c22642b4a16d92f3187812eb0f0801056c85b642cb23ef2bcc3d8b8c930e6987b40382172930f1703058182bf42dfa080106008598c10ba0b2b0b95832ac3ea60cd30ee9853cc17160c4b05d58574c15b216d9044c832643d0255c10be082c842a424207043a8238c192615d50b96858b43e5a67070b57878fc166e65bb173082b84b3b56707ad83821bc104a1d2ead83c28943c4a09cea583c5abc104a082ea983c2a74195a1f2d0e9682ffc2b7e0a7f25ed997ec2e4662430b9e9641e3d867678b483c20041656172b065587d4c19a61dd30a7985d2c3d561fab05d58574c15b216d90b8182c0c840e1e81064c9f01c3df94207852c82ff2f80f08010460875043be94c07857988274766154078a7e82a64692144078b8182c0c29fa3920b403c200416560cab0fa98774c29e60c4b0ae982b6414ea5d7d1b3d55fee9ef61e28b3fdc318c97f60a62bdfdc318c87f60a62b5fdc79c48eb54bfb854e8798c12461d2324d950fee153a1e6305618230c9bf708dd0f1185f8aabf7177d0f5c597ee153a1d8706638318c14c61d2315a05c7ee3f560c6b0fa985b4c16560af330315bbee2e92))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55ef8fff8217416561f2b0fa985b4c2c561d4b04f6853d4d20d41ef8b8f8598c167e6f6f04418320c19ce0cd705bf90e5cd01e480f3bcd8246c81e60b5b04fd82ffc2bda09530be28268c2b7e176b0a75873ac3ea609d30ee985d4c2b6616f304d99f9bc90de1eb6b7b7c7e9c3f2e16633737859f43cfa157f0a8190e5cd01e480f3bcd87eac18d6091b207987d4c2da60b5b04fd857fc2ea615b30b5982bcc2bda17c50f5f9f9bc90de0ab6bf37c8a24115a7e16b737c7d243cc6176d21cb9a03c901e779b048d903cc16b609fb0af69cebc40c24d5938378254c2f8a686f365798ecc2df2158f2c37cca2cc55d686f859b921beef5e0c00b837c3004d75e16f904278ca2cc55e2b4b0adb9debe3a9221d104c8831042d421ff505ba5aebe178a614f0adb5cebec75e0af90f6758ebe12a60af920e085d3c2f8a44af28d787d3cb35e1fd7114497abab35f0c010ea48874412123a1ca8d7d738c3c5a17030a7e9eaf2bd5f6caf045685dac39d66fe70fa98774c2ea65aaf84d99f85ad55f39311bd092fdca1ae5f58b157cdef47f7a6ad6be57c30c419420c40b657c22b4995f1da306219eaf2a95f1f530ba98e6c2895f15b30ed982ecc3ea60cd30b6987eac2ed60bab0f959ae3abe5f71973acb5bcbe2e060afd0a7e9648aae5f712f3af49d7dc2ea608d305698574c3ea60cd30b698774c3f56176b05d587bac19563fbd1f9182c0c2e0608bf0be29549c8cf9712fa317938bc3b7a662f060782fbc3dfe7bcea717c743c3c3e17ff3de7598be12a64a2ea317c2adc2b6e09530ede928be2f8a6e2737a78967415a20cd13c1787eac18d61f530b6985d4c15e64fcebc17c2c0c2e067c6927e7853cc2de61f5304e982cac3b5614eb39c753f3e1002288131be99f3e3a821e210f405ef3edd9e4b4f0bef828fc3fbe09530ede85f14de9e6e2712ce9e75c809e73bb055783094c12e2c010f638571c178e0c1b048d85c6c2ab61edb2fbe5bb3e153a1e63053e875f416fa0be30eff8333c12a61dbd0be29b89cde9e259d06689e75c3f22404f0bc782ebc39f20c250b72825e42e761f3b045d8306c2c36091b0aad8336cbef96f4f8ad982ecc3f661f530b698774c3f561f2b0af59c53a969f4e4f0ad982ecc3f661f530b698774c3f561f2b0af59853cb29e1dbd0aff8fc8ab29f166338a79253e2cfa61a8b8a7cfef4dc9e1702b0a7c5f143efe664f048d9a03adc9f355334745393e4b3a528f3d27822facc9f0cc529be96d8af49f1f490f318254c3b7a17c52b6b9b89c15a20cd1050887e44809e176d340790e5c901e091b05ad87f6c13f61d8729c79813e184a16aea027d735ce1f614f3057985bcc3ea616d304e9876ac18d614eb35c7c2c0c2e06738faa9382172a71f1d4904c79763c39f20b4eaec7d825c152a0995160087b1c138e1dc705e38306c2c361d1b0b8d854ec3e76093b0f6d9265cf51e0bd51358877543bb21f99045c5ea3e153a629923cc82374187a1eb8a947c57fc12a61dbd0be28adcc3f560c6b0b3587d4c2da61dd30ba987dcc15e60b3331dd9a6eaa11f490f053e87d9c3eae0c0f05f787e7c2afe1eff055b857fc3fbe09530a868adcc872e1fab0b359a16c3ea61dd33afb9203c2b660b33055e8967419a20c510be29cea2921f620f0adb8257c3efe15e70aeb8743c3bfe1e1f0bff828fc2a1a4397342d9203c97ee0abd1bd089674b4ed620fb6fb98fdc4b3a4bf70ba48334469820c510be499d5c71825c35105a5a03e2b8e6bf6a407d315c872e2c010f638571c1836091b0b7d8761cb52d77f785ba85bec13f60c1b048d87b1cd7ef2c012c4b52fdeebd215d312a588182c7ef09331c9887d4c16565c34b6fbc2eccd3ee37a0bafbc57fc12a62b730fd587d4c2ea675e8b4fbcb1c4b86949f78fa48798c16a6379d38bb87494194a0aa50b538269c192e1d770b37879bc17de17ef060f8287c16de16370a8687fa4124a44d7062a9bddcebd2175305698574c3ea616d30ee987eac3dd60cab1fde8fc8c73426376b7bbd0adc2a2a1d152ebb824cc16661f530ee982cac2cd63f231c9898dded7ae1e4f0e7c8323abaef0ad106689aedc3c9e1cf906479655c95ae1f531f9187eacd7ad7177854e999dc2eba1f5d0f7387b5c187e09b70a8687fa4f26d6677a64182cfc3e3e4a76ad3bce4c4d76e0cd0a53bdeedc3b2a1fe9051b82f9c3c6e0bd7055b87adc2c4e1e2715608236c15b61edb060d8246c2e361f470ec39695cbf7a0bc7207987a8414c642b722d985b14186d7bb7bf9b82bdcfb6d6bb78ba48d30418a267571f918de849ead7db784339e6dabb6f0a9d0ec38331cbf7a40f305918936c14c579b7a5eb82a74b12e779b048d903cc198e4c5728ab87a84e92e0a37055b87adc2c4e42b7066285b142b8a5fbd0531830dcf12e0836a15bdc2dc2e2a259d0ad982eccd1d21f530b6987eac3e563f230b8187b7444e170b7b05b942de3fd20b36b05bdfcdc3f4e6336bf9bc30043e921f81042082cc42e620829046b87b5c2f2e0be70a8682494d3d21548b19bc219c3e3e0a9d0f31904dc3eba1de3061f826dc2a1a793784929b5b43e8e0c1b040d9a16cc26f1fed3ab6504dea46e1d770bf782dbc2c6e150d04929135cef4e6a373ceb8323ad46f1cf90f279b89cc9ad5237859b8249499060c01054e96f5c3a320b190507853dcf3ae6e27326b82edc19a21fb70fc8873e4dfae1679044a91e2adfaf173b0f9d8306c2c360887066d8271ccf8d5bd7859f94c5ad7af202b0b8152f5e3a6e73d7849294c5aa7af0aeb0b7587bac3ea60cd30b69853cc11e60ad30f958fc8cf02d79d7ab6b8fef415d61eeb0af587d4c2da61dd3049982b4c3f660ad1366b83342adaf6e2705688334495ae3f23356bd501c10b94ad78f95832ac2da61dd305d98574cd9ad5cd7be349104ad9af08010ba4854443c227ae8b26bd435c19a144d784bd875ec1836091b040d9a16cb4ad50d78ba48d30418a267571f918e9ac9eaf20b51c6085f22aeaf68e90be459d5e100217490f95832ac2da61dd305d98574c2f92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8d0f2182b544969e84184008fbac14920c490f589aa054082758b1f9b87a03408308010ba48548439e20ad90be48f84c29e5ef81840082ce43a821538c7c0c5d4c15a61f530b69832cc1766427ed3c0c20042e92090321d587eac18d61f530b6985d4c2b6616b356c07ce06100217490b8a8fef415d61eeb0af587d4c2da61dd3065982b4c3f66ad818524afa0418918d818fa48798c2f5a70c4eac0c24d4bcb6098d063a696069616577b114461606100217497f408768c2ed61ceb1dfc87d4c3ba615b10f5885d4c2b6609b30f4085f2445123722ff40c310c60d1be818ad887ac461b19e81a4d383123dd03ce814d40aea039d03176b0e758efe43ea61dd30ba9856cc1366228906249269d7503163f0ed6878fb35031da30ad185f0cdaf2306911448eab446b1d281d1409f55cd2f1e281ba418768b4503176b0e759cee43ea61dd3047485d4c13664754d640c5d2410860ba50e7e8544c39da4b7cca40ee2043c364397048d87db5ca02407cdc40f74056602e7010b7a820bc2c8673930bb587dac11d614eb0fa98334c2da609d30ba982cac16160acb0b79b5c04100217490f18854c59401d7018fff9fe8c1219e70184179ce4c2ed61f6b0fa98334c165616ab0aefaac06df46cb01842e823f413aa60dcd980c5894d24e2c010f6382f1c1836171b0aad87b6c932ddd018fca832543d2a15950fcba040416b6091b340787db5ca030af90b7c82d3c131e15df0b7e8240c3bfab1012eca8310c153209d53a8a6c4063f061fa519fa644062b4a089914409285c85f1810185a487524196214f15100a2804105e164339c985dac3ed61f5306698582c3e160b2b0585b280413f2082322ff907042eca4096e500dbe8c2a098a0184b8859c486c60c1b0fbd85becf1c5a201860085bd4d01e779b37eb8246c14b6095b057d827ed3002082f17809265cdbb244190b6d85a843e421d1b3b7193c7c16e998018400830043ffe0bf90b219ce4c2ed61f6b0fa98334c2ea60b0b0ee5878ace1c608f10620824a42f8216a10f4082dd42d3217550e8283134174a09ecb1ffd0efce12d43ff8fca87a5490dd5dff8ba98574c3ea61dd30a79832acbf4545ff8ad2822643a0959ff8fff87e9cadfe6eff35d1878b42e1a1fbebf7fc9674ebd24316b77fd32bcc37e2e6118f255bfe3ffe153f040085d2498fe1ea1040c9fdfc12621d310e809968c982616570bb5853acb9c65abd0fa98274c2f1617cb059582bac3c9616cd14e9854d2feff7c7f265794ce4b92e176b0475853ac39d661bf0fa985b4c13a61dd30ba982cac18d61e4b04d985c0c99da7e7f04f08765c174e151f0fbb8557c2ade1f5f056f87b7c872e5386bf3fd59fcecfe1e2705f3919faecff22893f0b559fe2ebe427f0a9b519fe126e0bd70b1b85adc136e08b70e9b989fe872e7b16a13fc8a24b8157c7fb5d182784cd656c7fb557998ba98ff0867042b9d6fc9ab2206126579304cd7461e2d3359857dc2d3e0c7f0bdf859fc15de1fe93ddf87e54dfbe689f05ef5eefe80fa091b0f0d82d6c13f643bf202f988fa877f0b95160088d743a9266ad0f635d6fe3e3e0af72c9f82064e37d79bf8fa48798c15b6176d15605c6fe3ede1f3f3f5f586fe2ed6772704755fafe6f3a0b3f12c08246c3c3609fb285f9ae8c995e176b0475853ac3ea616d304e985d4c16560c6b0f2585c0cf17e2c012c5f97e9cd17d78bfaa1a82d3ab17f4c1505a75a2fe2abe0b97390c8fc4aa17f5b3f2f9f8b004e2be15deaf9fc7b1cc44e0c1b0fa78753c2f3651af3fde82c3ab67f733f16009889c169d733fb69f85c0c11fa1f973d5e9c4fccd656d3f86359738c2da6165704759b2bce27e1f36ac9fc2be4838251af0fa75c4fec12e0c250b1287db4947e086b2e7190b8c19a60a2f05f58590cbe5e75970f0a9d58a947f1703047e936ec3c7d623f84dc9356440c24caf0f169d77c17be65a337ef9825c184a162505179a76cccaa6b630476873f4174a7ed30b815bf7e843216fd194598abc2e06086b06358334c2da616ab05799e4c410020a590f408217412820c432ecd5d77e18021f49216f85654f3bf4d23236f824242c120c413d1c878a411b60cdb060d8586c2ab61e5b0e7d9c38c169146df8f31875245d3a155b0a8e8306c2fc608db236d50b7ec12e25810b4a85894123608fb04038541c3b0e0a8d246f9037c2bbd48df860082a7411ea6c5b0fba5037e9ebe7f5f8b818e50439fa6a62a7afc3004153a1fab043587d4c19a60b2b0b559967c11ba6299059e874f410ba17550b1a82f34188608fd04c087474bb360bdd2f8c87a642e1d715f8b7a87e5ca63e1f6f0fa48798c2ede689f332f85db4872d665fa82f9c17c88be645f308f857b4e12e158f06128589465161eaf06179101c18b2089930cf5917e2bda0abea22fc7d243cc6176d0af6930542e9d705f8af685cdaa0bf1e8d059b9017e153a569f26ac932bc3c5a379d34079203cef36611f384b8246c184a162504038541c151a459f0b87828bc6516709f046e9967e19ba085ca2cfc590c2d5e0c5920cf8763c11326f2f30cfce24485f1419f854e9c27c11ba0cdd042e8ca2c131d569f8fa48798c2eda611f384b830942c4a4c1505278313c161e1643044c9bcbc2b4a1fab04359d65c3ea60cd3057e90eead13f1e950aca907bae13f0c01054e98a64167a1d3d05ea9aaf410594f1f849d89ac2ee3f0ad90b2c96b0ace3f17530ae987d4c3ba614f30fd5832ac7aa5531f9bce9f47c3ede4396be8fd547c3a4a15ed0a77822b4b03d551f8af69b87c11de611f0ac79447c2e9e0af9260a5447e5696586eb08fc7d24172216f93c0f9de8adc3f08ad350f5387e3d16158b0fa985b4c2ea616b305799f85ad43f17490fa48598cb03e0b25045285b2416c608e337f785654dbde088f3fde9e07ebbde31d0ac0fdb2bcdfce5c970bb5873ac3ea61dd30ba9826ccfcdd6fef8ba48598c164a08a50b6482d8c11c66def25f75afbe15f24f2ca5f7c7d24c7d2088f05c89e89c50225def8fe48ace2dbdf49272af7919f4c765) (ReplayFast.packedGroup 6 0x2981047885abc17f24de0f108c2bac3dd61f530b69bf04629e61f2b163577046a70e557cce08db5b42ffdec118fa38306c10365387309b7d0462daa0c990b6c853cc39e60af30fa98334c2da60b2b0b55831add02385a1042e6a04787c217151fde82bac3dd61f530b69832cc29e60ad33f0b82cdbffc337bd1e536ff862e921753046987d4c19a617330a79822cc15b216d9125083164101268430464831c3f7c32d1d05186ef862d46095374d0a0f842bda93e0e5f0c221c2d0e0c1b0e8d8316db64193e18fcb82cdd0b02163ee1f0fa304166d83e1854487dbd6bc1bde1bbd3ab78412f6248129c36b786ef4e097b0ebd9719c16f5b5e1859f857b51dc2fd615cf0878fc3f2e83610b1f6e786ccae091b0f0d87e5c3e3ebee135fc8768c2c7e1643057b94e1c3e7e082f0b1287fb49265bee1e8b0bd9843dee1dbf0ba794e1c98298ee18f4a8565415f216f9627087eb4ccae091b0f0d82d6c3fb615bb0fcbabd84d7f21da305c187c7d85c216430f7b876fca70e59aee170c3004153aece10a8c85c64150a0c76f670c2a743cc653872cd782d243b060a5d0a97825c42f320a84e270c20042e92ef610f18824c43a621ec90b2b8315cb14eb5a10bb587dac3ea60cd30be5824ac16561dcb2f2d821743d6a309cf7b0e3d855ec3d1617b3085d3b1ec36bf90ad18768dd6c20cbf0ba78563c2f86085d3822ab5843ea60c991a3c7ad861002b5a10fa7821747a62ad610fa9828042daa0c4b14d0831d306c39d615ad07f587bac21fa75460775862deaed60ceb0f4584d7f1ed61d2b0b95835ac308010595832ac3ea61dd30a798574c4661e561b75682cdb4ac308010ba4ba685a4c29a61059b859b562c21e310e988315c15aa405ad8b0c58fda2c30801056a8310c3b46176b0a7587d4c13a60b2b0b798792d3e820ad91b3d831d3ecc34c070b69831ac3dd63f290ed185dac29d61f5304e982cac40d59a61e53082cdc2cda163ee530dafe56b420b370fd6878fba4c308010ba487ffc3e0216010564827242c4e166d0fd68319c2cce5ce35ad085dac3ed608eb0a7587d4c19a616d304e982cac3b561f330ee5878ac3ae6158b0b79827a42db20ad9042e8598c3ffe0ad5062187b743d3209030bd88313413da0963048991f1bef431fa74bd0875b4166d97a1ff50bee8412a609d721ee8fef3f743c5a1040085d243c6209310e9887b2413ae1de70b3687eb418ae16575ad085dac3ed61f53066985f2c12560b2b0ee59796c10ba09b5184e6d6862cc61da30ad1969cc3f065d92e2d0ea684117d85a18b31853f4bb3609030f218c3c3d34389a1233e6a686e3ba721944d0c5d4c2ba61f530ee985dac19561da33bbc82b7460b1fea1851b9259c2c3e166d0fa98254c11de0b2b3e8a969cb6d430a890bb7a1a832d4315f1062279a8610020c99054c8c1030d431cf76d507ea8615f25ab90bdb76a863a7e1fa70b31bbc842f3a0883064182a0c19ae16df5c5082ffc14da17ad0adf829fc16c2080147c0b92843d0209f1049a85b342f9690210fe5792862b6216d50426993ec65f215cadc50c20042e92095328918eb642ed61ceb1dfc87d4c3ba617530ad9826cc45120c4924d3829fc3b5abe810adf7bc87a242f3210eaf73c8618021f490f318206c11b609db0f63b2c8418821e290bf1874245d41db218618828c413221d916590c3004855a1f48f990e54842f421e610fcb85c7c10021e810ba982b4c2ba61f530b698774c2ed61eeb06558fef4117e31f158906548791821f970b8fad305b24208bf42c0bc483b243095379c0a2f04177e1dad0f3f62487b3828020f890c254ddd01b121cc608768ba24308010ba48598c14da17ad591085a043c6209310e98833243d921597062b8595c64965cdb296d832cc15660a0d0fa98334c2f96092b0ee59796c3d6a178d125c8304c1099b2218400b20842caa1e550aaa8227c123e0a9f5210823a4451215b30ed987d4c19a60c4b0fe5854ac18ea09892f2d6908616c21749063a8312c3c961f5304e9856cc3d665b16e410fc085a0418821850695f9be0430b610eaf6c0862dca0b44e810f17053b8190218fa98334c19661db3213f600862e923b311b4385b4c1766158b063588a2418920a490b789269c2f9217530ae985ca43ea61dd30f8a853cc19560ad90b6c876e4f2298bc18b8a8fef415d61eeb0af587d4c2da61dd3065982b4c44621fb34f40677075b82f3810b1f6b7063abe163f5f20823a415d236a1502096c05ee821e3ee2e0ed3043abd85c18fca8b0049f4e0830ece0fc3043c2a0ae9377d8b9ab93830c010fa482a74a5d241a93cad8f1f4188215a90fe88328416ea1f755560820f4130e2dc30b1a63b062b6616b305799d9fbad8317151fde82bac3dd61f530b69832cc29e60ad33f0b66b063aa2416706186ab0612da709ae560c79a43c518ac1843e875d3e5833c1d0aa76cb0618020a9d06018271ce3ea6226e160c56c477f2fcc1ce60969cb798336871d358f3e339830b2b0f9587d4c2da60cb305d98f3e36983e8c11fde82bad09821eead260c22fd0b028f40c260c7d4c2da614f30f95a7d0331832359042e7a3071182a8c18aefb2306141a4016c460c5bd5de81f0c1840085d246d0e0c49052485bc42e820ab12bab7fd0618620a310aa88d8a33e83209d042e7bd079e82f3410b1f73d063d1a8f418af6858fbee8308010f40af90413e208e91144856cc3b660bb30fa98334c2da60c4b0fe5854adab022230f9a0c2005d2820ae91144856cc17661f530b69832cc29e60c4b0ae5858ac15a61ecb0f95a95043d020ad90590aa90410b9a5418b3187ffc2b6216d504248a2ac191a332af4a0c20057c820a010ad88292419661eb30fa98274c2ea60b2b3ac585bccecf5be418400ba10594820cb3055987acc3ea60cd304e985d4c165617730b798792c3d0216d9056c9818c164215995520c2b5418e9ca41840085d2414920c490ed887ac4d5022d2b50209d62c3d0236a10fa987b4c10d2173305b9853cc15161e8b0ae58274c3e2a16d904e5831942b32))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b0760b8e6d44ecf58171d1409ce4c3c7dbe71864e877b460799e7184a982454162a17150e9fa89c42c3e09250512828dc165e9a710f509ec5c961653790e77669c680fa091b0f0d827ec3b0e40f32dad9237c11de55ab0e77689c67f7a0aeb0f7587d4c2da60cb30a798742c15a61f2b6b60a91c43d4209e1056c9885c2db1a471a03e8246c3c3659ad4698830942c4a086f0e97b41c510e30ad90b6c85964d085d071840083004df4608d9062c85964942e1ecf0f4082efc14829ac1062073ec616220ca8c7d8fc74411f2c73155d8baec43abde7b1859587cac3ea616d30659853cc1766767ecdd8c7cac5555ebb18b869ee2b5763b6b10b298794c182a17150bb78598c3a7e1ee3057585bac3dd609eb0fa98334c2da609d30659853cc18160ad30f95877cd0b620b4f057ca9cc30b631d5f040085c34882e52e937cd94c5c2df2091b04cd8216c15b60a870ae39a03c193ac9c1052087a055d6242f92a8b8aaab5d6308010610854841892ffe0db58c598d4e620af90b7cb6ac42dc60cdf124ebbd45a3a1dab1ec58830342ede0b4f0eaf94ba4d4ae6f9b68e88246cd01e15df0f1f8263c2dfae9316c98a2484120663b30efe85d4c15a6249f0fa985b4c2fca0ce50adc82fcc17661eeb3778762c62e9216637f9882c94114a16c905b18238c12de164f0447b4745d26238dd36f77fcc6169e1d5f0b869a95da3a21e3f15a5a24831e631fab063587d4c2da60b2b05798aaab4e6344170eaf71cc63abe170d5c9887a8413c27b170f0d94de41236795b5e988598c2cfa1e7d0b71857fc3d7e0ab704a9a9e037a63176f4698ad4c4166e71954490879fb1a6309536b60856db6a630b3705a7878fc2c7e0af93acd8bc442dca7b38dc98c5dbdc261d9318665b24c41595e9318fd5831ad92631f530b6985d4c16560af34898d8ecc5555e131e098a84c612a608bee098c22fc3a7ee9a148188200418020a9d5c18a00c4d7de1fd70ea798eccef3643972407857b4d01e174f048db0b04193609fb0f4085f0418820bd504c898a6411ba0cdd061e9afe417820cb17e606f0c6153a0c9d0fe682f34110e0c870b8482c24167a1e75060d8586c5aba08dd0efd82fec7061b831b493b20c42bbd9831bcad8246c3c3649dae418d0e5cd01e091b05ad827ec87fd9031d3e8b00c4d7de0b4ee018fff4500637195059b7ff46d24e16f904c785bf5efa2202d06218290dafa1f7d18fc18210dafa3163f0417a2744f2b5a7d18ed185dac3ed608eb0a75873acc37e1f53066985b4c13a61dd30ad982cac15d617f30b55831ac2de609b33b3fae74415f216f905a78263c2cc616fd0481877f472421ee32ecd82a643f4a09f50b9c6e746e12e0b36ece8c7fb43fea099118e89f2bc16e989d18eb89e19be3a30bc50be2b8743a3a3170d298b82cdbc3a308bf50e8ca794166e53170eaf7fb46888608ccdf68c5ad42e7edf50cf68c2c34d01deed190e89a03c13227ac2c768c77641971f6d1960082d4c3d8e15c705e382ffc1836091b0b8d87f143b8a155b0f0d87b6c3d6e092f57c89265b65a30a9d0b9192f6c10c60c63059e92d0c105a15f90f6182a3339a3176572687b346102a22890b2292dc43b65f4d18b91a964497b5d4d1858682e45f7c1e4d1862c9094349a30a65062a9e98cdffa74030f7282f95c6a25a7b0aad9aacc18361d46d868c7d2410b60adb0ebd94dec3c520b510af29b54c2fa1df518e9fb1d433ea393510b6c7bd463f560c6b0fa985b4c2ea68ec0dba8f9d4476621fe51f4779d4619322c9177c071d472aa231e4c3a8c296410bae6a11f7a82cab36a314f30b7987d4c13a614eb0ed18568c3f867044c9a8d905c15b1e3518fa48752494c6cac0c1a8c98c429e5fd518f6382f1c1836171b04bd87b6deaa20c54c6a8e73057981f5518fa482fa42bd21e28caa8c206572a20c0d058687e9cafce15dedca8f05443f4e88210aef7a5463e921d6d25319307446ba258121598246c3cd21e1b25197054618021f490b7ab3644198abc510fc082104166217310f98820a4185208d70f6b8798c2f8a0bc50b628575c17ce0b1705a9875b42a92155b0fad8306c2e360bbb0f6385b1c968617ed1381965f378a31f6f059f82a743cc6b8510bae87d742bc61ee77c2882d4d88a20bc504db711463adaec1136b67e1462f8a17fedc28ede443f2a0b530aa98754de0a217c504af7c14618021f490f31bde442fc615c7048d8786d3f2208110608a17033f238f912e76abe46a70e17c50e8763e4615ee9e90fbc8c5f143efdb7919bce902b42b8a17c50b628219c3e3e0a9d7ec8bce443cba1d5d063b8743c407a1676f9c8dbab4d01e60db048d87a5443a2099114c085abbfb231f61057082bdc18020c41375690e5b9b231fa704338215dab21b591849285523ab2308f9049f85dbd5321a591843182564b20d8591854e8547412460bcd063182cf48979a991ca488294c172a1f9505a98554c3aa6e6910f5087dbc15eede910f8fa7a43bd230b3f4b4867a463e921ec705e38e4741836171b0bcd87b6dfe8196918f9f8b003cd231f970f8fb2a443ede1f3f0f3182cfc117e0af77e4885f8b95231f6f5948a9304166db291c94882bdca70d92918f318786c123615c70f9f95db3f9231ec705e38e474f17e0c1b0b8d8f0742f36155b0f6d9619c166d9491cc8887a85b222a7110f8b875dc3cde0b61390c858dc2ea60ad30ae987d4c2da61dd3055587eac3dd60cab1fdeba6843c3e09255ef082be42df21e4f0647881842b6a085d42d0857b429dda7118f8f82cfc3f2e0af70f9f90e5cd01e091b05ad8331c16c209610fd09c8642ea60ad30ae987d4c2da61dd3055587eac3dd60cab1fdeba684117e8e11059b882d4124a15b532ad858fcc1b616f974088263bb223b6a17bd06644777c21f97540887dbcdd5a1f1f057ba4443a22364d91fde64446117e0b3f0f9f82494872e680f760894e1c12368e11052d82d6d6c218e1185a782be4b17db611f1088fef4117e092532ad82d242c7e60db0f4a85be443a2098f04c887645e822) (ReplayFast.packedGroup 6 0x1f976294694a63dd29b88e294c598d1c52167d0f3e85b8c181e1f9f0aff8780c3f560c6b0fa985b4c2ea615b30b5982bcc3ea2bed1066f9ec5d08520ab70fe2823e4ecfd8e29847cba0a42edea6295f6892bedb291a629f6148743d7da21f770b86acb043f6e20611bd093565785217c537f3b6624ecfe4caf714082f5c3dee5cad063b6f0a613c217c54e14dc65417adec29ca149ec5dbea209df29c3854dcb9dad448ca14fe0a41512bed16ce4a10a62e1a63fefc14c2cdc117e1fc56a24660a62a7a1ffcf414fdf242aee0a6f0b0fa80a4146e1ee90fe2bd1252f11a029f7e482d249a46499737d3a6d2419625562f7e4c7a84d0b6096f0be29029bef93d5c95564baf243e3ecdc959e4b5b25b792a6c90be2aed23b79315b7342d8277bd7931f1f66e4bcf242d6af9c8f9e4f6725679353274c24abd244b3a84c943a487d4c2c960b2b0b69831ac2e06c4c9045f737263dd20bc53557bbd45bd11d5c98f50a8d25fd92156150e4b6725f393508f5c2495cbbb3931f770a9b8277c9a465f7d24cb9be9c195e17cf05af82b14b3fda1c995509dd74d47a08beff64c3004153a1d5505aa82c7c12be86c90a8f8aa84d47a775ceb64c7ddc93ee1d0f5364d423ccc5dc6c9d1a4aab230d93150d3bfb7eb26100217530b19856cd0b121e80d564d81a5059217151fde82bac2bd61f530ee9824cc3f664316c164f4124d4f6259cde64c7d242ab61d5b05ad8306c2c36091b046d82c1c3af6a4d10f14793262a2a16c55c6471326d73a085cc264c24cc18968748dc64c2004b4ee7ca72993a1d241896164b04a587d4c2da61dd30fb982cac18d61ef30b81821743dba0cd90f10879635e9315b305d987ecc3ea616d30ee98312c3f561f2b0af58a74b0e9316755d24829d3769340a7363f8277b369309c50ee282cbc5e0215cec5a4c5d4c2ba61f530ee987eac19566bd6d1a4d81a4ebd1c3498fa48206c83c23a95060d825a48a45ed49969887584de9e259d20539b89ca7ae3fbccaa4c589530620b494500875230a931697342d8565b729352630ed17652618020a9d06018755416aa165d0aaea2b042a3dd149cda89dc7b22930aeb0f7587d4c2da614f30569b96237c9342e30f57a5204135dee498bb587dac11d61f53066985b4c2ea615b304d5854cc18d643172caba7123749308010568a562419a1ea498a9982ecc2b5617ab063582b4419a23121218b9b35c3dfa0bfd0a817f12610020ad133e78334338931efd0b817b127dea2d6c14f4473126f566c30905247d1263d1654af7fc475127d34253396cc49725cecfdc449f4d09d7a308934c573bcd903cb70934c830eaf76126db260800cc24c5d4c2ba61f530ee98312c3f560cab10e974126c0d280490fa9824ccd4f64316c024c56cdc811ff898f458562c3b161f530b698274c2ea616b30e99831250f120a48cbc4c5d242cc6172521f471e269c3e1f14c3c4c200415a20cd10aa08b53337131fc56cc487e2357131d7b0543832743e921e63258b8bc4410a67338d1c4c246c198e0a63063185b0c19862262cec4c5dac29d61ceb0fa98274c3ba617530b7996abb2b130b4130d3796263e56567ad2c4c254cc37e4caec2c4c5d242f921611213476626196609b30fa98774c39d61da32b0a9c113631317490524831243d621cf10be4856cc3ea63a85042e77a2794128c88cf44c5d242c1aca094644a24846d0e8d510624a4a247662ad610b698e9ac146615335944aff85d0821eb10be482a443f5208d0d944c2005bc12fff0c944c20042e9217410aa082ac42db268e90be482bcc3f5216d30a9982343191308014b84832cc156616b30f5987d4c19a616d304e985d4c2c661f730595876ac186617730a9985bccecf616d9056cad424d61608010b318fbac3d0215990f1087b7411a20903054882ff413266168cb84c200414920c49618485d4c11a60ad30fa98334c2da614f3047982ecc2db20ad9428485d042a426a810f2c70c2610027e170a7982bcc3ea616d30ad9854cd0a12de090ad8bffc36a1308010ba4854843d021d412ff3823430a1308010ba48292418928e090fa985d4cecfe1cf305798334c2da61f330a99b78242f920c710fd48550411a1de09840085d2416520ab116a6823431c1308010ba4824cc2e6614f33b3f85b6415b208d30ba08548419a60c710f1982324ded1ca09840085d24faaeb009660482924189216b104d8a81043d0236a10ba987ea410d21f5320b47302619661eb30fa98274c2ea616f33fd179026f7524316d204c5b0c19864dfac204c7eac2cd61f530ee982cccb2ade809860082a743aaa0b5505ba8547b601308990b6c9a3a429e61f531f7585d4cf74dfff1d02087a037fe31f515f6882bdddfe31f970b9f87c7d87e18ff18fa48278416ea38bd0b7d87bec13f615fb0aca85be41836161b048d8746c11b61ec70f4d8216c150e175b064e82d243d523c7ce1f8e3ec4198a15950b4a8757c2e1a9e710e9f85dbd33e18df186008798cbe5a9ac1064e831043bda1fd5158e85f8cc532151d055a667c7a6e208f958f882784166d89f1859582bccacf5b1f1a03e962d412361e1b052d82d6c13f6f37145b89b6b5d3429b51059b85894105e5f050aef87d242cc61e634c78878fd19e20b4f2f96832742a3a1d1d0bf187f8c103a1ded36c287b8c3c52163f0fe18236c2b460c1b0bb585e6c3ea64dad0595a4404131d8cf184008300413720c59217c85a6411321e8104c785f04be3259590620663c6e72608230bb587dac11d61f53066985b4c2d9617cb059585aac18d6ab010446858fdaee20b4f1ac083164120642f90f4c8e483aee30c012f96a6b04193a0c410b0e8ac743c6a08ccedb8c73f4174a4bfcf5b8c2494117dab71861b828942b6d8b71b02782cdbe6e30c016ce8bef83a6e30a89047cb15c480fa091b0f0d827ec3b0ef571045f9f055d342e7b137d1a85c3eae30a25207996d6c91be1e3f3acd858fb8ae31ea13d8b8786ca6f2091b3cadb45c43c7ea58158b882894117db171bacd87abba2e3e9a173d8a05c542e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab749887d4c3ee60b2b0f2ca336610ba0b215a6cc777410e9d4d98a7982bcc2de61ef30fa985b4c13a61dd30ad9859cc2f160b2b0ed582bac2b160c6b0f598252c2e060b031cd0820042e9216635dac82ff42dba09930f49821d43e2a1d3504908748417120a69149c71d662db20ad90b2c9310b76b314f3057987d4c2da60b2b06358927410b9f359ce6885ebb66b308010ba4a796412360abb0add8331ccbf6de5944ac85ebc3bf2092f0b2cb85643d0208d305698334c2da6088b05d988a2532b21e890b589e70b32b30b89048282bc43b4a3cc0c4acc2a743d860a6568acc9584187a5e7af0acc7c642d32092f0f619adf3fcb316590f7896cf3bcb316e5298367966104e6b2720bd6b9662d6ab859732c6396610021e250512878bcc82e1daef32cc82442e1afa58e32cc299452225db6fd2cf71642b2a08bf39eba2963d4b3767b31d997e8c139d8a59a03e8246c3c3609fb0ec3903ccb6b60b370b1f9237c125a1e3eee2cc22fce7ae6a572d2b8246cf2b60b375a2cc78fc125a163eca2ceae2412365a57045f711662cae092d062b7e16612365a56dc2cc5a8c11f21d3f0b9f87e5dcb320b950fca8b0043d8e15c705e38306c1236171b0bcd8556c3c361edb4ecc830342ede0c010fa4a7a4508520a3106189e2fc2bbe0b377498affa4165a98195c0c87d4c2ed6d41906558774c2ba663b30b6c82b655ac2099943a882904bd5a098ececcf36642e1a9e910aef736662e1a176f42149e2fc166ee9313faf796673e32170d70cc82cb4115a176f0b1f878fcf2b615ed29bc8246c2bbe0b5b057d827edc231e199e54c87a34f2b615ed048d8786c16b60afb04fd8577c2ede8e69059bac465f232e1190f1fa60c52a920823062c856542d2a082f4bb4ad46519e1ca99ddb4b0a643c365379048d93acc80fa159561a470a662bbec4990b7d827ec2bf60c1b048d8746c11b6407d0bad856542ede163f059b955f498fdc4998b318798c2ede163f059b986fc98fe623f43b482d3c2b2a162545b89889cbe5a082f064e9a76c2a3a1fc3298985f8b3e330c0d47b485bd563d21e8d3cad8246c3c360b5b057d827ec2edee119488cbe46562321585062c878fc166e2fd14aa4a60c4105e15950b4aa5da56a328cf10ba98234c3da61f5306698274c2ed6088b0a85ae4636a3314f3057987d4c2da60b2b06358d6049431f919dbb482d3b7233b119062c85d94104642f904d182914100a1ef8d88cc2cdd16e29830c88cc2cb43c7de119840085d242cc61d4d5bb482d3dabd2e9315ff4a606570321f53065982a2c3d16174b0bb5b50642e561f2b06558334c2da61dd3045982ecc3a9615d31144873d4c766ad610b6c892842d321741064c823043a820b890404823246cc20c650f098244c2fe9d419c8988234c15a60cd30b69875ac3dd69018dc0cc5d4c16569130cc0cc53cc2de61f5304e982cac2ad60aeb0a75a40666b0209031c90877f47e52162304d16ffa62cc60c590bb295dec4512d3e90a79873cc15e61f53066985b4c2ea60b2b057582fac2b1663b31ac087c5412061dfd0f71ab20410ca4690e9f4d0be415b263b30ac485d4c11a61ed30fa98334c13a61e8b04458542c3e2a6bb30bfc87be3abd31fff059b85ab50ed295490415828ac2b2a169545b8820bc3ea609d30ba985bcd19e1b1e98fa485dbdddd216fb04fd8306c123608db054383274b8aeea68f774f3ba4a6f2ea68e774e69a5d4d2163f059ba1da42b2a16950b12a2dc4105e58b50b21ba3a531d21f530ba987c2c15d6fce90e7985bcc19a609d305f5828ac29d6e0e8fe74c598c3cc68cf12b3d82d3caaaa0c9d0a8e85f8c3fc61ee30fe1823941346d8490fb58334cd08616ab6580663a61556ab00f474c2cac3e561f530b69820ac2ed61deb0f75b83a62cc61fff7534875342d5a0b3743b48589516e2082f6db899d8b1ed3c7697bb4c57b42bbdb769857c9889d1be197698f4c8290c7ba242f8e3b4eeda42bbd876986009e77c3e91bb69860082a74d01e480f21cb9de6c12360c9b052d827ec100e150779b882a343d2a1595057cb20c49d66b969046e98a643a7a0b3d05ea820b418821f210bf687fb43fea3e110fe86e5a618020a9d0f3187f74107a0c3d05ba85cd41882099105e085fb43fda3e110fb887f44bcf629bd0e8eaf0c4193a08a3180e639a62ede6068fb34c2e54c2f5b66985ca8b0043d8e15c705e38306c1236171b27f36e9a6eb7afc490b6c669a6115a163ef534d268c2c7daa69dff88294c152a0b950fca8b00416a615530f638271c2b8e0bc7060d8586c1236171b0bcd8556c2df61f870bdd8786c3b0e1edb7394830356d5214f90f06a1ea5d0121f97045f874fc15ee17c50b9fb81a42edec448f034c5dbdb312e9a147d4a7ea4befa499770d467ea62a6e1ee91e0eb4a0598918fa9c7549348cbefa6fa724cbaf92536a2771f041761ea63d42d949057b820042e92a3a90f18824c43b920b57066b8275d0a92a5290ef368ea79b520bff0aff8587db7920a890f74973b5dea29e88e6d4f16a42f8a91a90b6f9448cd0b61eb70f74a76238b53249d066f87eac18d6685b0fa985b4c156e17c50ba985acc15e61ee93f0b646a783521d5ef0d4c32bda29217cee0d4c5d242cc6685b0be2a3aa4164a1725051b87ba58f118ea9859b87ba5d891b6a9cb54afb45b29196a98fcb823e43e92c2a90abb8243c3a1ebed10fbbacb043f6ebc290518830c42f8a9c2911ae87524155241ace154ea2a43d428ca95654afb44f62eb4a904ef6b2a77da27b170b6f632a77da27b17066f6d2a77da27b1729c3825bc2a6e17c57960ba685b312e7b160b8b42a4195da8a98b9f88244877e0b370fe2b5ca3a153ff291144856ccd1d21f530bb5ae523fe530a9d4ec483124fc2e15a30a7882f0c118a09592e49a0d43ae53176f38ca9e2fbce53166372948220c19060ce305718335c121e0a5f0f4e8558c17fe1ea30bb587d4c2ea615b35a94afb45eda216df3d8ba10a42e1a54350f5b82b3c451217794ec46d4a629f2259d3af4bb923ca53) (ReplayFast.packedGroup 6 0x721904b085d4c15a61f530b6985ccc3a16082b0f3587bac3d5a1d4d6302ac9e43ca609151fde87c942d921fb154428573c3ae24f3d0f6182d2483b6175b6782820f43a361d3d0623831f3510b4adb0ea19898b110b1cf7450285a8c124aaf04c842c5d4d44f1e0858581857f4b0ae45db74fc877b4124665d92dbc7bc16929e1662d782c2ef54e09cf058aad87d6c1836171b04c387b1c2d8e7bfad382ea9a43a7e173f0bb7aac13760b4f3d0a918bc0412366716d582c7e5c3ffea6050e8a8fef4f8d20aeb0b7587bad22921f53066985b4c29e60c4b0415823cc3e5616d9056c8aaac3d5a1e59042e824d569b1c5058fa48556c3ab61f5b060d8586c2e3608db0ffd8261c3d8e17c70f4d85b1c3c52168d32ec9e98d5c0a1571633cb2c84c972eb38d702c2a743cc69cf92d26823742fc61e23044e8a78b4c0bd2796302c57142d8a7cd3318b8246c2d5e082f279e8548cce2d8a05c10282d5c2bfe09530adeaa9a5440b17c5693c7081612a6d278c102c598c177a9f79553482b8c19ae0bff0be2b7de3180b840560027d016a24e15c6da02c598c110616630b41824bcfb0e1f8ec202fa0143cc653870f0d8246c8e2de8058a8e94e1c14361e1b29bc8586c12361ed10aed8fa85d3f1c005ebfc87fdc2c1e09f757fc82d4c124acbf8d7fcc543c2b7a152d6460857b411edd7f9c3fc82e54124af9f96dfcb6be30ff3ebf96cfcaafe5b7f30bff7fbcb27e3d7f3f9f955fcc2d4d97f35387057087d8410360a1b0f0d8546c16360c1b0b0d8246c3a36171b0aad8281c3e8e15db0fe382b6c2b8e795b060382e1c3da20bd10b46a6be3f3f315ff5fbcb27e3b3f389f905a9a13e3d3f31f49056d8bc7393f315bd5534627e6a70e0ae10fb08206c14361e1b0a8d82c6c1836161b048d8746c2e36155b050387d1c2bb61fc7056d8571cf2b60c0705c387b4417a2168d4d7cb6be6177a9f78cd7cc7d24153a1e63667c8592539f208dd3121b13e43bda43fb3a2185f8c113a0c630f348ae4339f30a9d056195e8c2a99ccf98fa4ad6443ce21e290ef682274800608950bb4713e7eef21f48c27cee3e43edeb668dc7cc7a8541f21d250f8b82fbc183e0aef0f0f856f42a5a95511698998bb41f335b1553496b4c117dff79b96982ffb7ef362d30aff77de612a6e278cfbcc7d457da2b5790f509b7b56ef1f77985048bc736ef3176f059f87e5d426208bf0a9685cb415ee0b3729c38786c123693790b12a7b44995a082f5a3ca2dc326f3163f0f1f9e56c181a0bd10f688b985aaf27c697a3c8263c169e4abd0ab28c4036af30af74abc755e71692ae78cabcdb7b4167ea131593c715e615d61eeb48a487d4c2da6fc1105277a5e6195adf50d4bcc2b6c150e15c746c07c5e63e9208630fa38331c1836091b046d87b1c150e1e2946c082fb4137dee79a8de9634b5cf372197adc739e6115aa588c73cc2af43b7a17a30bff759e6e7ae1f510eafa2ee57da1c679860087d24103608db23ad769e6773a5d34cd3cc2a7418069828d53cc76942d620b8927cb8241364f31f97693ceace42edee2798b9fa09e344f30bb312ceba92304f31d5f0e9fbb1e378f30b537b34ad9a4d745ec79d79caeee42d46f079059b7d1e71e627f5eda3ce4524bbfe71fb0b8182c0d10e214f30b79aed643ea609d30595876ac29d639a12a937c1e7df720b0d21cb9a03c12360b5b7fdca2ce53f71ffb98f4a85654b35e9fb98af69ae8bdf734cad6adc9ec9c184a16250aef981a4e432082f0b57b1ee6e3f61703047eb74e37773b5b90606af6e43d2a1595059ba2ee7869208bf275d932b4d01e091b0b1f82d6c2c5a59af0f1f6f6e6166eeb714edcfa544f64dedb98532935ecc3760923313d7d6e6a80e5bc6dadce16e5ab73236b10309c8642df2586f04c7616e763722061390c82cdd1e627f5f045f8577c124a60daf8dce46e43e6db1b9845fb86e4166d91b98b1685cdbc37309253d939298cc1b6e9511730981a4169e72193f618263d9972c6b9755c8571c178e091b0b8d9df9b8d730b5b5e648246c105eb0d138fd975b3d5730c010ea482d243ae2157104179c7ec160615fd58688246c3c366fa706208336c2c361f3b37319c0e399730c010f31a1ce42c7e091b0b168786c14b60b5b04038541c198e1e3f0ea482d24151a4d232afe969f50b2208f104178236c2fc609c105609c7ec183615650b81854ecabf5af3985ca82d4dce72497b0adb875356cd263a2f39cc5cb42c7eb669059b61ce63e920adb0ebd85c1cccc61e28f59cc5e442fa1ab398b9fbc085c6718b398f31962d597c20c9d0bf68c0f3c67383390eaf832b4117d83398b5182d4c2edeed38ee9ceed6510e19d398b72bd343da7393d90606874fc3abe1f2d0e96a94e4995a43974708694e66d0ee931749c8785415d22289377d8e9abd2739439066e9301c2da615f30ac587bad8c720ad90a7987d4df7b216af054e82894995a779b1a5582a74ef36680f5d1c823741236173d06638318b8c730859062c932b574730a9d3bcd90e5cd01e08dd048d82aec3f7608070a838331c2d5e0a250591878fdf8730c01596882c242e120c4104c8bef84192a1e953b3c82fe48bd194398400b1f6418b20a5943a8aed6410ba16d956b09a10c2e82670705c4853c4995a680f5bec8246c15761fbb04038541c198e1e3f59688748c139e1f0f0f57a256418c5b7d9b4078246d4fb287d90f8769f6697b61e3ee3eceed6415b187d98b7cb5343f7b31663062c85d943e2ab3d90f719bee43bfa3e8904816cf6641021fa53bb464f663abe1f2d0e96a57648756671f1144856cc176668e90fa985b4c29e61f2b056cbcb6410b995d98e9fba763cbb308015ba88ecc4171e08c10ea085be5a9a277dcf4ecf53642db20ad944ecd9c7d45b2f2d9042e82cac2e561f530669832cc16e61e8b05c58312c3f561f8b05d585c0dadb2cad9043a75b6610021663046087a042baaad610a9085bf417fa0b890acc8264cf92dcad9840082c843a69f2d9840087b743bba09991b3d93c5b45b30801397d82c0cd63a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbe547e285c8c5ff1cbe58b7c9969d1da1f3e58fd38215c2ede1d5f0fb782ef411f21d3f0b9f85c7d54d20b0d4cf27b79614c6624346727379615d616eb0f7587d4c19a616d30a79823cc3e5616d9056c8aaad7c8a1e58ccf2c2a743cc62e6130349c865d9ca0c63043187f7519ca153d477282cdc3e5a163f046185f8c2a3a2b9105f2ba7e31dcb1e63437285abdcdcac6e50bf179b962a3a09e515c871b9616261e62c372c798c2d8a91491fdeae915e8f2d5796adc94e1c15c21dd105a78263c103667e70ab28306c3a260cc305ed87e650689ece58b9185abc2d8a94e4c672c2a74180608dd2a8a831f329cb9149621279396180209230a8e82f343f9a16a1065a763963c360b5b055d856ec3f7608070f038541c3b0e0cc7047c82a75bcca0abd32fd8318c14c61d230b9182e0c11ba16c32a7da5d95aecb0bbd0b6f65d96f5420c010fa4bf5941662173106138225c3b2e0a57058b8545d6b222f13056282f9c19561f2d0ed88774c99f69cc0feb2c2ef42ade1da704b782d7c195e17cf0562a85947e460b2b0f9587d4c2da60cb30e8582ecdd2ca153729c3bf113d2cb17490ed888a2417120af10f7885f24d0861da50e82685963d42fc450a9b8fc8c7f0263b2ef32c7e9d90ca1ea14532855bc123e16df066f825bc3b2eaa690fff82c35e3a2155f693c981a47f7a63b305758e17c13598a658b8fa9e142e7e17490b319c86416c21fa104698334c1166088b0eb5b619570ca1d250b9287c942b9208e3051ba35143fe20b2f0b628288c2c89b865b0348b983b0cb0c010fa482cc416920be6e432c30043e920a9d53d282cc42e6208b1044b87a5c3eae16d70ecbad64417ce0bc54bd28295ccbf69cf9046e8748d048997a58f96bce04814da7a5ff62a1e938f4b0bef41e261e96161a1f6f41e285c7d54d240ad060082a742cc61e6360528220c19061683057185b7c3d6e1f2d0adf997ed614a1df90bd7a7344159e3b2f6f52ad0143d86ed4512b08218c187a09232f3d87a142fc608950bb887b1c138e1dc706208306c2c361d1b04bd87cec2c8e093b4d3c9b8e3bd4b89590497a0a95f54a16d9056ca92942ea61f5306598742c3f560b030afeacd63f54b08010a79873cc2de61f5306698274c2ea615b30f8582c2c3d6622894cacbf964e9f582a5860a85c55894aa4a50a79873cc2de61f5306698274c2b661f0b058587acde149a4a5cfa882003894b1753046982b4c3ea60cd30b69832cc3a16088b05d9bc296663e9958d852d4c1c2e4608630461a829617da276ce052c200418020a9d6312856142e464bdb596885c2418c608630b9e831041482176f3e3487a05ac4a16d9056c892841642e3257992b5495264ad578f992c557c2d1e7ec34992c2a65a221e3258f3182f642df2d5250aa7a74e5604216e50546857e4160a85910661bf5442fc5d525d71287d4c16e61d0b05c58312c3d561fab5f22963a43e5608ab0eee85b4c13a615990f758542c17f23fbd3f0a9d9e4160617033fe39f3ecd4c61efcd712c2cac15d6be451fde9bc9c2bbdd6258a7987d4c15d63fbd6c1271896100217490b31a3f142d5e9149621282c942e4a1f2505b1825bc146e1f2d0477997ed12b215cf7e12d77fd10e214f30e7987d4c19a61f0b0585825ad510a09b10f4487a042cb20c44e212df1a47f7ad82568128757bb04b14f3057987d4c2da60b2b063585c0c6b0215dee812c20042db20ad92b3d859641656172b0f4087d4c19a608c1062587e2c45418fc58bb79f1a5d78a0caf0f87bd6e47f7a0aeb0f7587d4c2da614f30f958cbabd78b91491fdebcf14eb0e098ef9e2c53cc15e61f530b6982cac18d66bd704c760f163b3a0cdf055bbbc1554d20bc50f9687eac18d61ebf0fa985b4ccbf61753057985b6415b2e9c50ed7a4714eb0e0b8ef4e2c300565a217094e9c83104119e0a411d986471610021daf44ac85964d32a1e2eff62c20041512c2c50ece82fbc19beef054e22a35143f560c6b0ed787d4c2da616c50ba982bcc2db20ad93ac3831642cb241c105c794e1c119e1e812531bb6e42d321e2ee162c5c7c180253870ea482d24b1a614f10a848242419620a8d0620a16441482097105609090c161a1f6f5534b49e4b4fadd450b298794c182a0915046d85b6c18361d1b0bcd854ec12f6093b7ea2bdd142df215652e4c83154d50617d0fba2c5d242cc687450f9282cbc111e55c129f461d162cc61ee30575827ad8af291490fa98274c137209cf0f8782abc17e61df3044c85bf4e95983458b7c87ae3fa8b166304419918bba8b1e63269185f8bda8b0a9d066187995a2b18d458a84acb43ea8b1dbd0be2b551770b2aa68caa2c2d4ce7ade545840c94de4f62dc5458ed8857c4b9b5f945ad2b8246cf37dd945a9bcaa5e4f62e091b04fd8761c81e648ded8a2de56c12361e1b04fd8761cf62e5b5ac0a2eb96554d1fe458adeba5e37c8b8cd904007791616560cab0fa98774c2ba684c8c722e8e25f489f6458b109976b6c8b0801732285d232c8b840935eb799162f920a910fd485504cbb5fa45bcdf9a03b748b1f6f049f8ab05a4f1ea45b0348e6c5a091ca458ad982ecc3ea616d30fd587cacb86a6bd6d122fb5253092e4c8c122c2cf41059fc45a69194f0ceaf667face22c7a343f4eac458fb7bd113988b1d710f6191c0be88b0b3f4602ad9a5110a0bbd67c2b2114198ad8450e7ba0813b08b0b9d05ab857fd840aaa68e422dec9d7f0a173f410282004143216190f0c879dc2a1e17c57d506fe16173a0b570affaa9a412a6a204e7c2c5a8c124a4ebb3f33b1e14173a0b5753c2d3475de09c7858400a5a14143216190f0c879dc2c1e1e010eb082c3411ee40170edab46157b0a15c50b62821dd760a0a76dec2fea84c02e4a633333853cc39e60af3628287d4c19a616d305a48552c15d60c330fa5878ac18d60cb10eb88fef410ee69630b8187694a179d1858fff875349a46ee790f568556c16b6082b06158306c12361f530b698236c15d60c6b1fdeb82132d0baa690b9f87e5c2e920a9d0b3187ffc1806) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0d47227ced670f6f1b8d9dac7a35566a9eb562da82d9c16ae0ab705deaa9a43a5a087f05b0a00d4a6f2ab89048d82aec3f7608070a838331d8f49c5b58fd382cdc16c21f9705deaa9a5bd6a1d2d401aaae2412360abb0fdd8201c2a0e0cc732fda12d516720bc5631277ad7dd6aaa68cf5ac7a855d69eeb58e96878fb5d6b1fa7735a82ef554d20b376b5ac74b5512a1e3ef35aeae2412361e1b055d87eec100e15070663a5cd5016ac2b5059b62ad7e8f23fbd057587bac3ea616d30a79a6ec3856b1d2d05debd2d4cbf684b50af6b52d4155e0b970f62a5393e96b15ed05efb52d6c0d2d0350f1f87e5c4512a8b4c25ac2a742e464bdb596882c25766af178d45ac2f15ac4ac625056c85b642b0a89d91fde82bac6e3acde4c05ac2d5c156e1d2d05deb1e9410fdef358606828355712091b0f0d87e9dce6a973585deaa9a3ce6b0bb5439a94e1d3b718735fbb4b4853f66bfc2504006ecd62e7a08c30f61a8294ecf1ab358544b00d3966ba8950e7762cd63d16158b0fa985b4c2ea689f0f19ae14d415ee08bf569aa74d3fa6b08010640ac0d43b4d9d358b8fac0d43abdad358b5ab94d495f6ab89048d827ec108ed948f29ac5c34f62e243955c4614d615ee1cf7631aa58d53c6a0c6f05cf8217c3cbe091f04a9856f411f2c1353d93878db826b0cad426ab1354141ad4d10e8f678d6117e0953581a8769c11f217c51ad8bc0d3ac6bb2795534658d614aa151f581a8257b8c6b16b5791aa08d5146aaa35651a9c25c2c4daa35b84b856db946b09537aa2628d6e12e1e36f91ac2a25c46a095f0b86a5163c46b09530fd3af0d5046b0c016e1a82a73786b171f561a770d63aaa0b55257d8e2f3586b5ced0edeb5513186b16f5452a7d0d7e6aa3f23059587cac19561f530b698774c12660bb30ae99fbfb306b6f170e8f7a0d62a3e4afb47f8720d6177a162d5ff87c0d764f2bff0d81ac5ad57fa9d0358fd99a9ec3ba615eb1fde700d62cda9c44c01ac75355129ffd5cb50829db7fab16a304a9856f439ee16630fffa57543e06088306418338c15c60ce70b738335c2dae090f060f8297c16fe09ff0f4e8558c2ec61cff46ea87adc3fd2add55f68828b5fef27e237e6aa101411f28204d6eac53e43c1adcd4c6eac7f14195ab8a1040caa9a32bab1fff6f6a829f416ce1f6705ab87d5c181e0bef0fcf855fc3dfe08ff68eab3b54156dd1d58ff487d457da20a2d2711afde5080a08f9510277b579daa1fff0a9f824fd1da9ced58fa8bf9131dab1d5f285b87dbc11f20b3704338215d95a9c6d584188798c2f360c5b060d8746c3d8e16875f3872b563e7e1fa70f8fb0b5415ee0b3f5534bf3553ef1c2d58516a0b563ea29550fe6acb005e80abc78ee6af53543d46176b047593b643ea616d30530a4213a9ab0a2d06569f88d388a1eb6e26af5254151d84d586569fc5bf1abb645046482ca5ec8afac8f46ac5c8c2a12ff54e46ac2a742e4615097faa94e1c3a92fc450aad965f42e7a40daffaac2a7410360a1b3f3e8306c2c360c5d0aad87d1c2f76ede50aa487c149685a755e812aed54b1d208d55dac6ed56b1f61703047e8a68576b224c6e5aac58343dd2ea44f9aac58358d91b355f6aab4d56165a9d896cc4ba6843b4615a33f0b85f0c29e61f5338227b55645120b2d0ad987d4c2ed61da30ad185f0cdaf1e5558b6982b4cc765c5559f9182cac2e561f2b065587d4c19a616d30ee9832cc29e61e8b044582ecc3dd615d311448fef4c766d65505c487bc415e268431b60a39563eb21da50bc287c53acab08010ba4826c42d621e810be48596489d21ff90fac669561802174505a282a842ab18a55ee2aa895504aa0b536eca87655f289a2558b53859bda8a98255deca8797c13ced454ee2ac25dc3beecc555eca8543b98ab0b536ecabe9143b2af858ea2aebe543ede9855066285f1570aa0b536fca6e156b9da1fe935d7661575b2ab0550ecab76557b2a1f7f602a6c157bf2abd950fbf856dc3fd2c055a40782af554d2a131572c77e566f3a5a57048dbe9135f2b0bc50fb7aee531f2b1eb305c487bc415e21e810be485a643b4a1f150ec285813772bad9541ca87654f37e091b0f0d827ec3b0e0cc7227996a5c157a08bf04a9be653072bdd95045faf65612a6e594eecac7d243cc6176d42246b65614a6085505a9b96543efe480f055ea0513cb2b1dbd7cca69656125a5db2e2cad0b54bb6585958ede877fbf32b093f0b8f873dc2edeee950ad385a5c132e1e6f0fcf8297d7d2a09370fe2823e56d2a15ed064f6fa5615121fe90be2b8a53dd2b17c50fb782bdda52a08575d4a6da56115ad98974d082004c766e7b16160a6a543d01ba958fd382065aa899a95d8c482ba411d222895020856cc3ea62170e94ac215d252b0819313f78a56166e1f1f5e4a853dc13c2d544de4ad0e5c15ee685b6aa27b257192a156d0fd685d7b192b153705d687cdb692b156d059b7525639ee171f0fd3afb443c1aca4545a487e5c4b3a2aa16f22a5913512b16a30fcbb639412360adb0f1d82cec3cf61d7b0b838791c2b8e082779f287d1c118e16c7060d8586c2e36081b0b2d832ec177614fb0ffd8241c130e09bb0fadb2c54177a1d5ed58ac2ef412ddcb158fd387dbc11f208570eaf85dbc2e3eaa690e9f82a742cc61e63650a8220c190616836e0887adc16c21f2d05e2856fcce2e09e3049185475d3f20bed05d482f9418a69115046e830059e4209810520a0453222b79d30bfe82c25e6b20acec08ac2a7418060c5d0561b9394196a08030526830b415f214f10584831542f5e1df91b98bb3443d0a092f7d52aa9e415b216591b5072857242a1ea105b0955f4166dd215a47d82cdb242b0b0d0f31bbf942fc60c930491854741002dc1120569f1a5ac4a0ad90b6cbc055d3f20bed05f2b3c8418a60a410afe87a04d63a16595712b37943ea61fab11907c0563e920a9d050e82a343f9226a30fe6b9394116a1f3d0f848279418a5efe58f318278db82240ad0fa49ab6c3cc66717044987c4dac4a0ad90b6c821643e32) (ReplayFast.packedGroup 6 0xb3f7ec67a0b6145a9eccd416c294c12a61d150b8a8fef415d61eeb04f587d4c2da609d30a7985d2c3e560b4b73e68575c2bce09df6ce6828b4ecaee30d219a79f363e92adcd06148235c3dae1d9704b6a33343d42081904f082f9df71a8ab548a485b6415b25fa30f0b82c5c45d665170a8b85b958cb20a16d6e6f5734174ed9cd0516b5b044785d5cd8fa4825b5b39a1629047387b9d199a6e1768ba76737399abccd69867a7362d6a0b6d64e6f45d5199989cdf766b2d544512bed14f66822fc12da0a6d0bd682d7c2ebe0bc5536667b363f8a86ccf766edb35ad9a15b73b2b855b50619b6cdabf388f0bad9bb0356d3c85f14995da6cdf7a8976cc452186cde73c8568c8ef25abd351a66b36127ed2cd581a87dbc117e1f3f05a9b59d3a59bfd8d466687b7bc59b1fff0a7f82bfc12fef4cd046f6f3363afe177f7ec6673363ffe09ef0bf78287d97198ccd8f9fbd337071a176f0b3187ffdda9a179d0fce8220c19060a830b418339c2dce0cd70b6b8307c39fe0819651a82ffc16a6b6750f5b82f15b28ab145053f97acc2b7eaa69055ebcd342b2a0a250f12896042f5e092f048d857c43b6209fb766887dd43f121e3506598c9042d99f34da9749695c3eea08f5048d878d42eaa0a87064e87db42c3afed105c67b5363a7e1fff4bc68294c2ca61e5304a983054122a1d15058a85c547f7a0aeb0b7587bac3ea60cd30b69832cc29e60bf30e85820ac3cd6088b056987cad5c9a16a704d38325d971a09eed726c200463caa44d042baa9342c3209190e938543d6cea1dd7040c9049db28a0a257fea827db549b08190b8f87e9c117e08010ba4b91343c6209310a988289dacea73d70512878943bce1d17048b9a18c17120c45256d957ac3a85e44d8433a6433489b17950aca873dde09a1631061387a5d671a3f23489882be43c2df04d8b8f8fc8c10ce8c350b7cabe357b1abff104eb9cf5cd4ae9f8dd8a2b11643bcdaf8d840085d243bc217e10bd396ba4164d978d847c8219c3f4e31e543c6c215db719fb8dfa0698ecd4419db8de5c6873dc2e3e1f9756c672e363e2e09770b37bf633671b1f490fff820a43aaed86534f48575b071b170d18f27f636127ebd8d8fb7a7633bb1b1dbd5b4a67637a61a29e556c6edc35cb1a1d5ec6c6c2e2415e21ef10be49a10d1ca9e58d85e2b8a341032f54540a2822fc157a3f2305a9b31543e560cab0b698774c176615d3114498ecde51a0c010fa4ac515b28aca8d6b3a94ba4df360af90b7c823d41236099b05cd8216c15b60a870ae383275938209810f60b88343fa1ca8d8512878955119f28dd8a2b65143bbe9c7505ef78a363d420819578685a8c16a6d175051287895252ab48d5534b9515628ab458da46cfc8c3e5616d305d988a24f62ee54558a2aa23490ae0bdf1cfd8777b511bb08d4e3a826bda81a0a2ed846c7abda81a0c2ec846c20042e928b354438977fc39e616f306698274c16168f94d786c22fc3b7ab35572a2878fb6e1b08190eafa9c35ea8aab0cd386dec5c3c365379048d8571c5802795b4586aac36117e9545059b62c363b7aaa6904f093acba61b0953768664c363b7a08bef186cfef59f6ae5550f7560c377a1a35b16fa86f4363c1a35b10eb0a8913da1b0a53048a874547f7a0aeb0f7587d4c2da614f30e85820ac15a61f2b045fb6436167e990d8f9f8fc8d021a63b348989d9ecbf4616d92d8388bad421b41c1040cac9d3021bb60d040c9c864c0c6567b0b6c8aaacb60eb2751175907036c1b1fff040caa9a42b5aaa0d04928789556e2083748a49285cdf4608d8d506e874418020a9d0eaa82d543b02e835049b788363ad21750d106c28943c4a0b170a8bb50347e46ea5948a482bcc7f7a16d323937d0362ba6254b3034750361656172b0f95832ac3ea60cd30b698774c196608730a79820ac11160bb30ae9b0dd3601b17490b31a8fd4164a17250f9282a9c3d4e1717044b879dc18de15ef0ff782d8c12de081965fa83314124a0a250f12828dc165e15cf558a82d857da21f2d7d9a72fd7966aab15641aafb4411de1d2d559a828db47eb1cf70fd3a27d4198a171f62fa8219c178a081966fae00d56bea1d9778e86d7d6177adf51042b9a70d566a0b36e2fac5b9c2dae16df040ca00d414fec83505e2b5bd42b7d89f58b31af3d42f3a0883064185a0c2dce0cd70b6b85b7c103296f5401a829fdaecac8355f68856fc3a5ad6f5d59a87adb2deb17490492828943c4a1eb70bd7824bdaeca0b617d52afb45494a1753056987d4c2da60cb30e8582ecc45129959773ab129379eb171f0b31bfdd42cfa097d0abe87d9c16ae1f570b4e8337c10320bbd778287eac10d60c6b0fa98334c2da617530bf987d2c15e672190b6c82b651cb2b275111782f45cbb1ff758eaf82ef43f2ed77517307bdd7566a803530e173dd63a5ad6b50512a5394155dd7758b7a95f9cc0d27219455a8219c10aebb75840cacdd5ac4a0b376b5a828943c4ac7590b576cdd6124aab354bdaa00d415f271c2e1bac20042e921fff3eabb595417120af10f78857c42f921e810556853b43b4acfb0f2bac30043e921575053187d1c2d8e0c1b0b8d8206c3eb6685b059885cc56b21b175b36d8206ba2eb08670fffb05d416a6153ee0bacc7943edefe758b86a79d37ceb8ab53f61907033ceb08193dc57b9d62d626ddcd73ac28943c4aea58c73adb89cc9aeec74db3ac2494e62dd675f19a85a8c2e7eb274d33ac798cd0b65f5b040d8786c88fa0c1b048d8548c3e8e15c72cc185f8b64eb1cf70b8f823e5c4eb176f0f8f82bddb8e98275860187e1c3e8e5702ee3ae3ed54e619c75d2ca8fc8bd8eb17497a1a85584dc4e0ad106689e75d10ea3f23059587cac3ea616d30419832cc1766b6451c6082ca4ef2d8875840085d24de9e7c695d34853cc39e616f30fa98334c13a60c330f59be353df6b0a9d52048798b9f6b1d1579c063ed62d6aef3559da87e9d2f6bcbb56ddaa00d4a6f2ebb529c382af5f889dbb585de9a70d54d1ebb5d5c49449dd2a1cbb5e90aa5cd3176b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f230f0d82c6c13ae0b2b0b958246c2e360b530492ad9d54cea1f5306698571c170ee575223e8745c3a16088b05e1bbed42d8a5b3d0b228245c2eb217e535c266176178a1dbd1f918275c16560b5304b687d4d199a0cb30f5082e24b9b61f690b86a29b576599f9d8f8faae75373a091f5ec6828b5b73a35b11f9185eb414da0bc50f9585d7d8b2a0b5eedcec8f0c4b619b9d8b8fb8cb52619ab9d8b8fb2e7610ced39cc5cef8eb412a6d89cd9cec254d2ad9d39d8fa8b127414a60953048a874547f7a0aeb0f7587d4c2da614f30e85820ac15a61f2b042baa67439eebed105168c794117e1fa70fcb87dbc127ed90cd4cec7ffddd3a14ff057f8759c2aae17f70ecf825fc11be16ff59d6a7a74145acbaccf4eeb9d59399ee9d840c9805de53a16a70ad38259c2ece0ae704f3887943b4ee36d4536825b42c4e16674666ac51418ce092d48367ca76153ac29d05ae85d5c15bed5cd0eff70a77393abc9d4b56ab6b3793bd9cd0b2fbb6b3393b1f170b4b8795c15ae09d70acb825b42e1ae36d4536a7e35dfe1c49d8fcb8215c167e093f544e762763ebeb56d4ab6b8eb3513bcc1d46f68331439ee31e5040c87e9d383aadad581abc1b4145a1f1f0fa48798d063a0ca5055285a94143e1e1f05a982f142d8a15c50b1b85cbc3b9ef31d29c3b311429de162d057785c8c8ef9f31df46a82bbc2c5a14ef5622857b4141a0b6ec18ec22fc16a61f3f0fa4a3ed4178a16c50ae2832543d2aee1d0ae8b04753da221d1048d820dc186e0abb0fdd8201c2a0e0cc70af6bced4151ab2d142c885c8c16124fbb1c9c704779c3a538729bc932b513f28aed30e17b8778c3af61d670efdfb4141a1d36fb0ed3aedacf28aed0fe782abd91aa61c2e30ee7b44872e091b05ad82aec3f7608070a838331c2bda921d2cd7bbb44cb85921d854e820dc186ef3b545da92f6c2e46173d7e1c670762d6a17c505e2b31b3983b0c0d0fd3af7b4198a1cf718f2820642e1a0b0d61f6ac0d5e0da0a2d0f8fa2074143e8aed05b762076117e0b53054e8798d9fda0bd1593a8260c14ba095d413a8306c178a081b29c3826db9fdbd7ed05e2bdfb6136e8aed0e9b75fb61512a7ed061fbbdd34fdb0a9d0f31981a5359adf2d064a82be413061d83052e8257504ea16c5060d87ebc10760bbb4d2a70fb62abed0353034a1cb37bdb1fff78f6ac0d5d6da17f70b8685ddb1bdbb5ed0e7baa7b36bdb08010fff87c042d4e15a70eb385d9dc3dab0354ab6bf4d5c6da1626d4f6c7e5dd6da0b3f78f6e33b43f2e0af70fb7b87b663ca08190f8f87cfc3f4e171f5e76873dd8d5acaad5676822fc16a6e2ed7976a2bb5a4f2d5790f5087a3c2df2dc750492828943a6e0aaf0e96a539315db606961567cbb6872efced054494e1d6b71e2edeb1a932b4872e53877e76c57b5a429bced8b5aab3b42a1e096d43c66b3b7db5a0a2d6c36633b610021fff060687e9d71da0a810ff387c5c2aae170d73b66e3b615ee1f6f18f2820642e1a0b0d0e7ba43b5b0da9835048f643b6145a171f045f82d4c3e3ecf6d0f9f8a7956b720bd12cd6b59d39edb1f3f14f282d84f8d2cf757a3caedd3cedb08010b4085a5c15ae09d7455682d4c145ab00cf5b6c5c7d606a1f1f49b68255c3afe956d5ab664db610aec36cf1b6c55b413c28ccce1b6c757dbadab355059fb35b3badb31e5059fa55b5d92aca6ce6b6cc795692aba2d76d66d5b62efeb26d0faf655b63ffe1fc578b68259c3bee099f04bf855fc2efe1f5f7ec6831b5bb1a0abef8b6c7ffdf4da0b9d05b382fbc3f3e1eff0b4e823fc19be1dbd124e90ead76b21fab063587d4c2da617530b599f85c165a170d4536821fbf4db1cf718f2876f43f4ee5ad0516b29b63e7eedacc536c2eb5ca8a8cccd936c259c3cae16ef4e36789b63ffe1e250512858bd8aaa15aede36c59bdc65a1e1ece36c7ffc12aed62d04bf731b6153a08bf05a9825b570da175d4e08826dd199a1f4712409a16b70db1f1f7196761b7a0da16b5042b87ffde0da82d50aab7c1b663ca1f3f6356741b63f4edfacc836c2065fceae54558a2828942cce759b063377eb63f2e0af756d68215c3e3e0b3f045f8798c3ffecbad0af182bfc16a6096d4666b96b4136e0925342dac5d53821cbadf1d6b8cb5cb5ab3ad8fffa0eb4124a0cb6f1d6c7ffc12fee32d0fbf60eb6117e1fff64e6ba73412da0cb6f6d6c7c7dfb19adad8fff8237c2a3e0adf0faf8765c3dbeaaacf2d6ecab5ad8289ad18f287cfd8d5a16b564d6b9ab43e3ebd8ce4d6c787d3d5989ad8fff85a8dfd5a1e6f04f78287d8d5abed104b6a7333fd5b1fff775682bfd3d5b081947567bab79d5ab6ad18f273ab6103231e4c756c22fc3e7eb6add534825b58d5996ad84b6822fbcd5bdd8d59aa930d38d5b82d50a8f82b7c3ebe1f770ed3823e5555bbd8d6556c28b5e5598aaddf688565be55ba2ad0eaf6cab63dd2156105e2bb1251ce9a2ad8fa8afb43855b1f6f045fbb43416a66f275256897c43a5a08196a56b89d4178abe74ea56c3314144aa7550b57692b61032df2d390caa2b4198a1e2555b8b1ee4106da8adf13aa3cb4794e5e410ae28ca2c106ed2150f61b37d4f2b6091b32cf89583be5b09254e22b89d4192ad72d4796dc865156a7ec3508675cb62d8a15c50b579a70d91aa082ec396c7c7c3f2edb2cdd96ec51588b1db2dd416986fc10aee12d05a982cfc10cea32d0bbf87d7dc65b096d7ec668cb6153a1e634896a73353b1ad2cd0f418260c2b061edf0f50be8b445127b17040d82f1418360a070fa39b5b42f460a250f12825d43f5e152f4846832c43b62154d0edf644b6145a89ccf096fb8b4174e0adf0f6f87d7c13befd8d7416a3b53dc5b08bf6916a68b5cc5a1d7f0bbfb58b6116e156d7ec6798b78c5a0a2d7766718b7399a0b3f7d16e7635745b8ccd04f0826db345b1f490b148239c3dce1e270ab682785e999d22d860087d2445121fc53657ba0b5b05a08110608828a42c5208e70f738299c2e1af4cd040c87a850b82d355455a9fb0c3cce41c1636a760b63e7e) (ReplayFast.packedGroup 4 0x1d96dbeec7ffd57ba08ff0e7f8567c3b3efddd065bb53743ffee2cd04f08237b57bb08670f9fa0f7317bb0c5f41ee7cf763ffe15e106138549c3ace17670573a0f7611f2975cfeeec30043e92c4dd066282e5415ee96dd0420830a43eae08d70ba4823e5973a0bbd0ede8fc8c3b2e15d7059585cac3e560cab4666828943c4a1f53066985b4c3ba61ea1058b8545c196614f30f458222c17661eeb0ae9b595445123fbd46c665b7610ce1fff726ea6b7411fe08f965ceb89b526199add859fb2b742cbe94dce56eeb374153a1e630b5aa3334f62e081b060d87d1d29ba1e8304c187bfd1cf208f965ce6b37769ba0cdf0f6f823e53f39b4dd8e9fb537611f2ee5cca6ec23e596b9e4dd8ebf823e55eb9c4dd847c82bdc3a7ecb9d49868215c167eaf5d0e9f83005973aa0dd0bc087b9c177ad75cd06ec7ffd7eba0aff0ecfb7d737ebb1f3f4bae77d76177a1fff64e68237b5ebb1fff0ab38255c12fe177f4bae75d77939a0ba6cbaef2d7412ce1e570efb87a7c133e157f05bfb2e74177a8b9d0faf72d7639ee173f0400ac574190216a70ad382d9d973a0bbd0ed3bc57416a6096d466687a847e460b2b0fa9832cc2e1a081971b6baec514dab1450b13828943c4a166706338229c3e4e092d62a27c5763b7a09e6d8aec74fdbcba1f170b37879bd973a0bbd0ab7876f578d9de5dd72e85c7ddcbb0bbd65ce6b976100217494fce85a043c6209310a9885a5c2b2ecb9d4c2e8779c2ada1fe946669a16c3b7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad3d0b1887724144e1fe70aab85d5c15ae83dcd69ec5dbde07a0a2d057b8219c18021f490fffaf8f410820c29061387a5c3aae1f570b6ba04f42d6a096d0ab68575c17ce09530fe2823e43b7a936cc09ec765c177a82d4df1ec7ffd887ace3d0f81a0f7439fdce3d8fffa88f411fe1d670acf823e5a9bacb9d046f876f47e4616ff0f95821b43cda0b6d0b6987efc2d7e0cb705d982f144512a594d11ee2f75987ab4dd047ca5d743dbe09b704b6ace742ffdcc3d8eb6855b5c87a0cdf0f6f8d6c58d59e43dd81a85ffd07b9c43d8fff829f42f3e09ff0a7f823e5973ad4dd056f825b50b29f03df9ee82cfdc07a0bf7726e780f615ee0c010fffadf7410821e970eab87d5c2daefddd05f3b5375c6da) (ReplayFast.packedGroup 0 0x3ffe933d060c8749c102e1e770bfb8203c3c1e83dcc99ec5d243ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b51 : f 51 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 99, 102, 113, 145, 168, 193, 206, 221] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 102 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 221).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h102 : (2 ^ 102 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h78, h90, h99, h102, h113, h145, h168, h193, h206, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 102/2=51 by decide, show 102%2=0 by decide] at ek; simp [b51] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b51 : CertH5.Sinz.extAssign p w 51 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (50, true, false) (by decide)).mp ⟨i, (coord (q i) 50 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b49 b51 b56 b72 b84 b96 b103 b110
