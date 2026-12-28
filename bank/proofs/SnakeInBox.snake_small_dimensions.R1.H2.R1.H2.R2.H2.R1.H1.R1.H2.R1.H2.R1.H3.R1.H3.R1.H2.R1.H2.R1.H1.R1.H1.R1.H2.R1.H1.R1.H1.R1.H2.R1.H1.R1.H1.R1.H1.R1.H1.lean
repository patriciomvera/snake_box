import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559501) (leaf 114910844559497)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458745999)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 1679437) (leaf 51132458639373))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327403610133) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 134705007206611)) (.fork (leaf 134705007239381) (.fork (leaf 134705007206597) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212113) (leaf 141302345490653)) (.fork (leaf 141302345474257) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084186217) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4260143) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f25044a497262b5a39c98bc488784470131c986008212410b608bb1b64c7d0415221fc89d64c216c18b615fa9964c300414b61dfb0fa08288418420d049c64c5bb42ba528c98424825442f4a1fc90b92822526e930ae90ef249d261aa215d09da4c7e2412ca08e90bb487d227a93093b062d85fea6a93099d04418214a72931e0d0f2a4a5261b3217d898a4c57cc19952149867687f227c933ae106114b92611160a889b24c7ab416aa0cb49d24c2d6c3b8d2a498fa582f626493169d1124c20743f913c4984248314c3f4a08651c24c7f242ba630498f5d87d6c1acd3f89862d8599a5f13084305a94de2664820bca93c4c2bcc2d362b898fc182d4a67130853054985c6c3e360af30f7985a6c3f360a3305a9486262bf61dfb062d8596c1176166706838fd0442e122898b998574a79131f8904b285a6c17360af30bf982cac2f162b089f84c2004133a08530f408220c73212b098fa4826943bc9230998b8877927a1308530b4d88a426a130801129087a02721309f906c24a42610b61e5b062d8256c3d8e096716a0498262be60ccb0bec4a82610a60b530af187a6c3de60b1a9a04c5a2c48131df3056585f625013171b057985a6c60a13ff18549822f43e361ef30bf54efc63ffe0d9705fa8295a47e316f505c18b7c63e6a35f195708308a4be31ef30bd54e7c612e21fc894f8c214c15863fc11f78ccc8416a52ef1857987faa6de3171b054d82bcc2fe6098b0f458f3c64f220a889678c2674167a093d1c78c2a4c51e333e106114c3c614b620f18b2d858ea7ee31e5b0fa04bdc61526173d0bec49dc615e6088a9db8c7f24112a2061045d48dc619160b1b0f8d87c24192608f10af14a5c612b61e5a98b8c5ee417b121719400822527ce31dab0bf985b2c2fb12671867982bcc5b612a7184ce8214c2c460d7705498b6442e3638718579833ca50e3099d063e8324c2e360a9b057985fcc13161e8b19d8c9e44191123b18f4087dc43e912db184ce85c6c4b630c7d06494e6c619260b530b8d886c615e6169a9f58c7a0411e208b10fa449ac61002099d042982a8c3c7a0b3d0b9e8268c7a622d91171888f443d020aa1059a85aac2b560af30ef985a6c193621309e98c214c19e609f30579857cc2e36099b1098c324c7c6308b305a94b8c610a6283105798262c2d36279105a98322458631e8b0bf982a6c706308b306494a0c610a6088b0b8d8322419262791045985e2c57a30b530bf982e6a47a32f511d688e74415e616ab1ec84e7463f12096504c589e443e920ba90ef28fe443e553ad184b28214c3ed208b105448222c15160af30af985a6c3e560b530f59877925ea31f8904b2823944aa21e29069482a243f820c8b0f7987fca4aa32951057a8308a52a308010ff58206c18360af30f79857cc3d960bcb0f1582a2c10720d250544827041a7138518549878f41ab9305193888214a40a309910fe44fe462be609ab1ec84de4617821e8093c8c7e2412ca1f6905b487d2247230bd305a94f64615ea1f3496c8c200412c21f610f404e646133a08530679827cc17e60af30af985fcc2e36099b0ef58bc4245230ac305a94f246133a0853044587a2c15e617f30b7585a6c15362f1186ae82a4c4e230ac31d88c2a8c16a52b118fc48259463821f490fb48322411160a8b0579857cc2dd6169b060d8e8826c230d9d0ade88842742316030501856fa64233de1060d48846177a17329e08c2bcc19e61e809a08c296418b216a49c08c200413e60ccb111087a027fc30cd90bc24bf863ef209649bf0c5bac1ab927e1856a85cd277c30d5d15f0c2bcc2dd533e192708226a47c31ee306ae4f7862be60a8a96f0c2bcc2e3535e18f2185cca4bc31dc70f4e4e78612b60abb0fe44c78610d215d090f0c256c16753ee186ce85df416fa0c729370c7a842fa13ae18b9a8ab86183615f304d548b865c820d5c9e70c5f6418460ccb1270c57cc183538e18f638a38668821fc89870c212418a60abb05838571c12ce37a10fe485a743cd20c1d044a82ccc2ba5256184ad8e586160e089494b0c212418a60bdb041d8316c16b608bb0b338771c3f9215d3060e85a7258c3173505ec876ac2fe616ca9430c256c3fb5306184398574a40c30c5b04834fe8612b615c697d0c30742ba537a18ae38259c50021e9c95d0c3674104e0867061e8b6861b26177d0fc94968618020d9d0f4e87b1c138e15c7062d8596c12b617c704a38219c3f260d930bbe830f4132a0b9506464a2863f1209650ef282ea416112f21842a87ed26e430965042982b0c40420c229990c27ac2be6099a9e90c28942ff12d21862d87b1a6a430d630b1b49486133a0853044189f026243099d04298220c63812e2186ce832f4137a1f929d10c2b0c68412a218f788c8862cca09689110c356417b13c218b2d8271a5843165b0efd4d086133a085304418ff0462820b529010c79cc16a53fc184ce8214c110638c093e0c267410a60cf304f982fcc15e615f30bf987fac13361deb16604c706133a085304c582e2c2f160af30af985fcc3fd609eb05cd8b30615860b5318a08e30611860d5c9460c7e243ffe085f0fa44fd06109209e905f487f224e83093b059d8316c12b616670ae38b5065002169c9aa0c798c187925418fc48214c16920b5298a0c25943ce60d8306114b90617060c229b20c2e242f1215f11520c31c43e8132418f798206a44831fd10fe48b10617b63441862d822ea48830d5d0f40877ac2fe60bf29020c2e0c17693f81855487a725f030c5b04ad8216c16761f410af882e224703096714008c6025b030c010f2d82cec3e8209f105c44c6063fb60abb0ae38ba063fa217d1042485a743d3a16690f5487f2279031fa50fe44b20618b6085a9a40c25943c8a0a030bec4a20618021e5b059d82e242f1209f11380c21c43e813b0184b282de43f71330184b28210c3c4a17389680c7f242ca21f409280c259416ca1ef90bfc4c40610920c53055d876ec160e096714008225418ca0a650fe48574c3d2217b10b76856a250030c5305b987dcc2ba5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x895048387c1c18b61f5b06638599c178e22358ae985bb462292c35921a8d65410cd24358bc982f0c2df2089505838256c1a4e2f949beac5ec42f12093b069d82cec3e760c5b0b2d8256c3eb616670473856ec3e4e176705838299c112a16f9062982f0c41aa17e30ae98598c2dda17330ad4859d41a8520d586298364c2cc615d315aa85b442b512b55848e8ed6266ab211506768b5527aab3ee10bc94b55618020d9d06298de541a320b190f8c827747b4a1e091a728256c12ce22e5062d857ec3c4e17a705828598c2ba617e30bc982f0c5f2b0bf505814de56180222950bd387e9c18b6165b042d856ec7929359584ad82c1c2df2089494cac367417860813104a830f42cc617c70fc98aa5618b61e27058148a561ac623149e4aca2543e812c9585ec82d4c492b21b10fa54e2565de2098a944ac59c4612b0a910ad4482561b3a0c530bf18204c4e2b15d3061e8259c12b60826918acae841b26095b0bf18304c2d8e15c7188ac78741939211586ce82d7419ba0963110a8364c2fc629651ff248856180217a70fd38316c2cb6085b0efd87d042ce225649ff2c30041b3a0c530fc98b8843d7a3ee50fa0859c4110a15fb05fd8316c12b616670fb388a227dcb0c53042d8796c18b6095b05b38259c451122e58bfd8c89459cb0c1304c24d3963c7608070f428261418260a089072c300410920d9d1dd282c643e3230251ed2836343c122e2496b2c200c1ab935658fa08959614b208849cb2ce8141845296586ce8314c2dda15d30b338259c18b6095b0afd85e9c104e0c3d04b18bc9268cb095b04b34919618a637a10f4e8256c3d8e2ba1062d8598c2cce15d29dd2c3004638a0ced10d28de827b4b16f70bd885e24584a39a59610834ea534b086d0bd68303a434b095b0f2d87d042ce20a910ad4826ec2b760c5b0b2d8276c117617db06838574477320d509052c5f8c2ba53f2584f987a025e4b0c0104248367418a616ed05548221414b21ebd0fa08264c3cb617e304ad8259c2ba53e259c64856a25c4b3225062d857ec3d8e3f8116124c896147617fb1e12c28243d092c258600836741a321f1906824a0962d7a09209812c300410920d9d068c82c643e320b4f0609826142ff60807062d8256c2bf637a1055483412638b0c010424825941b3a1fff064a826541b2a083d0b4b82adc149e0a9f0f4f85f7c187e0a3f049f834fc2f020a41046e87b747552080f16ac823cc600a0d790b7c82be41a5e1faf0b228a6142dbe17ad065a8261c1b0e0b87062d8596c12b609db045d8599c2db61fdb0ae38de842d3a2b85046487aa44e912b8584248314c3f921669060e857442ba60aed06c84a61610921e3505708580c440a3a05138285b34179a22a904ef8358c4b420c1306768364c3f9217a70ff88207418b60b47056649c161002084906b1826b44b4222a9067687f243b5216f506218f9245be22521158882a8418aa1e809d02c259410a616731010488162d36099b0579857cc3e963811054c85f62600b33590b6f8bf8475f209650b018591467f12bf99fc48574a67f309650429899e42ce61e730af282d4c2d36099b0579857cc111609f316c88e3e275f316cd05e688e0413be095b06b18304c10ce0d929c7cc2a243e6209ad11c08f9a412b60bfb04338b5e417ca0d6311bcc364c190a170496bcc22542e4a1f2514b085f447cf232a890bcceae410913e7984a88b1e477313679847887d224cf326d9181c8bae42f4a2c791eac8a32258f30c5305e1822ec19761ebb062d8596c3eb609070f1385e9c2c761ffb06b3822543e4a15d30bf18fae414120d850b0282c0c13253eb986568fea25d7308490fd78b2e475731fc9065d8596c2bb60d509e5cc77cc2d152cb98fc48259410a608290b928b8e43fa21e9106978310c2dea0c23189087fac143627910fa482bcc3be609a50b4d822ac42731de51f1cc789445212e39862982f6c10760c5b05ad8599c2e0e1dc7044a821942ba616ed141cc26b43d39303984248314c2fa20bdb041d8316c16b608bb06638599c2e0e1dc70fe485c94112a08650ae985bb43d3a0a9d0656878724db30849062987e947ab208950f928ad642fa20bdb062d82eec2cce08e71be48574c14d217e31dacc2d0c18e52b5984a88caa266b317ad1b2c48d663daa1e809eacc26b47cd12d5984b285cfc12e60945152c4a5661386167898acc7f2412a217d09f2cce92410752e5986c887f426cb32381065a8256c170d2a5984b287de414062e990b6f8a66418b608bb0b338a0046b32095b0fed82c1c65523b99857c8a3242fa133998bb0879847e1226710f404d66617860b8706938fa6253330bc304c38789c7d330d03055a4ba6610920a2d05708caa415f217a5118c858545002166706b38316c3eb60bdb0f5d85f443fa209510fe4822a43d223b29069748c66109227691ef4825442fa20bdb0bed820ec18b6165b05ad82eec3cf608fb0b33831ec3bf617070ee38df24112a1771053482c9450e239a9054e830e42cb21f310586829e4150a1f049ef4c212469d2089510c48241c1a0e1707062d8596c16b608bb063d820ec3f921fd1045487a4466520d2e9a74c21242e4a0b250fe4822ec18b60adb05ed884a43fa1276984248b1a47cd208950b9282c943e4a1fc914b0822ec3fa20c5b056d884a27cd309070b8387c1c18b60b5b0fad822ec10760bc717404b1a6109208c904a885f441076296105ad8b7227f530c53045d87aec18b61f5b048387b1c1ace08950b4e87c944b531fed0ae94e6a6133a36f1044482a4c11163c91057989ac46fc13aa9901482be4655316c30fd748aa6178608bb0f5d8316c3eb61ec70f1385e9c1ace169d0f4e82c0c6851272986218308a7653087b0afd8cca62cb20885065182a4c113615f30b7a8a4a618860c1b0611484a62b6a0d909f14ca8a4112a3c490b428598c1b252a29862987c94120a15d30bf18364a68530c530fc985e4c2c66302985d98574a40530a7112e44ff26112a0a050f424df2618a617d104b4820ec183a0b5b0ae98b7262e0e) (ReplayFast.packedGroup 6 0xc5b0fad8599c178e15d31c21c23b43d39284386218810a60872a3d0b4d4810e18463789049c4be0e15e61ef30595834ac174a1de499c1c30042fa2285d0f2887d026b070c6504a8822545aba17d098c1c31cc2ba5218384b28214c653a15d90fa58232c15e61ef30b4d82f2c15860b530f128efb271070c53049d82cec18b6095b05dd8599c160e0969044a8307446070ca50ae94f40e527a15ad10fe4d40e5fc221029281c7fac2e360c2305e982a4a42070cf51a014f80e12ce2e039c648de826c070849042d8796c18b6095b04838de84580709a9044a4d00e2bb22403842987d2c19960acb1001c2bcc2be61df30b4d8306c19360c2305498324c1166239096fec7d2c2bb135fd84248314c13520aa518fec96a4193921fd84248fb7464fa1e8f125e8d5f41712093b062d822ec177616fb0bfd8569c3f9209f9063289df41a9e081d1d5e49df610a60d8d06c78361445ba0ce30f998e6c26afb0c0104248d2f46fba1fc9045d82aec18b6095b049d8796c54fb2a410bc44c9f61802084913de8d2f46fba1fc9045d82aec18b6095b049d8796c4e02178893dec212418a60b89049d82cec18b6095b045d82eec2cce0b070fe483194112a1f250ae983074757b095104b44aaf610921fdb055d8c562797b09510fe44b2f6164a08949a5ec27c41b1d24bd8b518c8f45e7a0a92985ec330c16a520bd8549830145e7b1f1b1b9ec7bcc2c55273d860085e842b420978999ec7e0c1845233d8600821242fa21fd10f28825446d91293d8b6182a3a627b0b890bc48f8f6180217d10fe88568418421f40951ec2bcc1455323d84b2829142d460a250ffc4d0f612da0a32921ec20ec74921e9c941ec300417121789057889c025fbb1e6913ee4df762de20d8e93eec212418a60c690b3282e2412760b3b062d8256c2cce15c718eec574c11da0c9c9f6ec791412c92edd863e835726dbb0b53136eccc841ab93add8592830e255bb0b2f196ec2c9415dd22dd86ce85bc41b0a1e850f7e8244a71bb0cb5146ecf9742c6930dd84248c38412b60b3b05c4829a418d2169d044a88d76178e1f5b0f834b5762e0e0b5b041d49576168a089e9caec791412ca08450bf74857614d2169c9f2ec3674196a1f7d04da499761092085b0f2d8316c12b6093b0f6382aec2f1233ad0f4e4a1762d221fd0982ec5e2443c237a09fcec212410b61e5b062d8256c17b60abb0fe887a443f912d9d84248314c3cb6290904ad87fb4157609671bd08e3243f91269d99cc82002753b080104708aeb2653b16f9044748a762df208169e4ec5be43fad2c9d8b7c858ba693b1f8904b28214c2d8a08df04b9877927e3b08010b3082d843d01271d9e868ea32763b093b059d87cec18b6095b0fad85f1c2cce15c705338f932623b33f50f404847612da0c749f0ec310c16712e1d8b3e835726c3b098705c385e1c18b6095b05ad85f1c2cce15c706338f932703b1603069a4a07613160b8b0579857cc3e9609eb1d4685f6277db0843049c4afb613363a0499f6c5bcc3de6174a9ef6c33e443120d630582497b6133a0cf304f982fcc15e615f30bf987d2c3fd6099b0ef585f64740a3ced86ae834f4184534ed8679827cc17e60af30af985fcc3fd6099b0ef58e81445c13b6d848382c1c3e0e0c5b04ad87d6c2f8e1667043382f1c7c99316d8ed882c2242db099d04858f7d415e60b831bf04e9b61b3a175b1ed687d6c12061e031a36c309c1879246d85dc8e1b62d3209389436c267410a60b530421824e46f5b169913d6c7d0c1ab93bad867a8308a575b0d610f404ceb615521fc891d6cd0a42d393dad842d8796c52120c5b04ad85e9c12ce34291bd04fab615f216f906174dab615f209f69356c33cc13e60af30af98222c171633b09656c5a647f8134ad8fe487fb4719138ad8579835aa515b09650429833cc13e60af30af982cac1716099b13c88e81442713d2d85f987a025a5b0af90f374d4b615f217ae9296c5be43ded392d8600821244f1a1fc9045d832ec15761ebb062d8596c12b61f5b049d857ec120e1ec7051385e9c2c76167b0ffd82b1c3cb6082706b382254689a1f411e2688734507135cd9e5c82a224b9b16eb194682bcc15622e4890e6c314c469a17530b31824cc15f222cd10a685a72459b0d9d065682824619a09930bc2823f43db130cd86008367410261693061e82964110a1e210fde4cd362d421e8091a6c314c2ba617e306b1826b41b25394d85448f2e41595314d84098ff82429b2d3506c94f9361b3a17ad0f4e85a7468522a4d8f018240c1879224d84b1830f2789b086d043885e22689b0c0106ce8314c1a320b190f8c82c14130a1663105249e36135a31f49dc6c316c13752b8d84c582e2c15e615f30fa5827cc4b1b0bd91cc6c2004133a0b5911108357452921e809b46c204c1879268d8bc183572751b099d0bfe8b592651b1f890b75827ac15e615f3044582e2c4819288d8400826743cc217610f408d42417e617fd040185fcc3bd60d5c9e86c5fcc3bd52d0d857087b5a6a1b08530b75827ac15e615f30ff58266c15862f891b904983615321e809d06c2254120e1707062d82d6c6392083b0fe8490363e922791047883222601b164504b24803615963cb906444bfd63f2227f49bfac78f4184527f5858887a0277eb093d053e8357267eb17910fa448fd62d861dae9efac242c16160af30bf985a6c2c36396498fac839411ea2fe106ce8cd54192a083d0b4b82adc149e0a9f061f824fc11ba1edd1bea8203c6a6a0d2f135a8225419da3a7506098277c12ca164505fa85b7c179a0ae10b0182be43f5e2205062182b54740a3e489d3ac91d42f261fa70b2d856ec2da209710ad4491d618a60bc305fa82c0c3c4e0d2705938316c12b60b5b0b338571c18ce0c9d06c98598c2ba61fed051d829ec2ff60a090bc282be43db126b585e18241c160e1f07062d8256c3eb60cc70b338239c1a4e086705e38ecd4193a3d3517ca85e4a766b0c530b768574c2fc62b549e9ac5f8c5a6b0c130f0e4d4d618a62c350bf18304c2df2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a90ff68a5842fa21fd10f2887d042c4228dd1b2c4f66e3ba6399b1ec54d66e3bfa09b51d084e66e1802096506ce834643e32084f0b2787b3c179e0c8f041785de412e60a03067a8310c7f960c23054987fac19460af315798263c3e4a0b04958dc212415da1e9d0f638771c18b60b5b045d820ec2fa21fd104a8881425c370c0106ce858e478362a1b90f5834642e32346a9e0dc314c2ba60a65044a82c944696084f1d758263a7fd70c0106ce82f0c102a0b7314008799c5d163deb8b2d82c642e3209dd067d82a9c52b131eb962587f2243d7270b19c187a7417b634411f054ebae1802096506ce8b72c1a320b190b8c87c642c9e1ecf05e78310419ba09dd04a78323c3d5a238104ad8201c3d0e0ba7043387de47cd6082f04b98b62a42d7346b11d54f9ae18a608f31f348eaac68d615d311d5829945e56098512554d1ae10920ca504768d60c3d3a1ec704e38316c2cb608bb0bbd87f243d220ab891d5c212418a615d3053287fb4112a169d045287b1c52c20c5b0be8822ec79793aab8b338359c18b61f5b05ed87b1c3d762e809255c58d46cb2095512958364c1a262f2b8629829943b660bb30b3c85a7446572d21047d4f4ae18a617a50bf18f30a4a57084905e18298c2e1a1e9d0f638271c3b8e0c5b0b2d82d6c1176177b0f93820ec128617d10fe885ae412a216a90fe44ff2e133a171b044d89f2e15e615f30b758306c47970c2305c189eb25b972e8b140088d2c2e5a278b1dc58e12c65963acb0f56826b42b7d3acb84b2825cc459532cb8f5687afa45970965106585c6c15e616eb1bc587de4691530cb8f568303a419708531425827ac2be6099b185e85a8c14060a9291a5c212418a623811f348ae2c12b615d30f2d829944e1608950f4e85a7413520c1d14b087f2467062c4b845d85a9418b60c069c25c7ab415bd284b84ce8de2c15260c9304d188f826f17318b04ce49e2e3d5a0abe9dc5c7ab43e7d2b8b91c08256c3cb63d8b93858e10a5b170a031a454d62e15be092f0f56823b46c45318b8ffe82ff41ab93e8b9c4987b5a5d17166704b38359c18b6095b0fad82f6c3cb61ebb119e4d22e641616a305498226c2be60c1b0fc18eeb25e1715f305c589e424e171ec70ee38316c16b608bb041d88cf25a1709550fb6835d24a171ec70f4e4e42e3f12096506b2876946de53e0b84248314c2dda0b331ac187f2254170aa51d614c82e10a6280b04d182a4c2e36240b857985a6c6179280b84ce8214c7be60b530b4d8266c15e615f30b8d827ac47e72edd06494f7ce133a08530ba1822cc1aba3e7306494c7ce753a09990bec4fbce3d321e809779c35b4146536f38f7c87d24196208049579c214c2dd6169b1e514f3ce10021f890618858c4100938f3841d85f4251e708490ad68e72447021fb104ad82cec171216f112b987f246092280096b9c2aa4487a1fd092b9c7ec4624621790be84c5ce2f8e0c5b0f134f9ce5bc216ea9739c7e2410a61fff0f628592412920ae91a4e4f1ce3f12085304e287be248e71f89042987ffc12521f490f628d27412120ae893d9c26743d1617f3063e82a6c19253db384ce8214c16a6169b057987fac2e360a9306498d84c12fa2dfc9359c22cc10a53ab396188214a5567080104ce88a8c60a60c95054b832dc2c9e1fdf0580821745666279106c587bcc2e962f629599c259410a63f230fbc8b94c2d4620d31be9890cc16a6169b0f4d8266c15e61ef30af9828ac2e96082b0fac8940419623c889219c259410a615a5055987d6419262de105a54df4e3f1209650429877941656172b0f9582bcc3de615f304c58212c16961fcb0b4d858ac1996089b0fac87be416a617f91a408324c1a120cb1065987d2418a21fa89069c7e2412ca085306128209417f2092f1ea98b54c52853d539ca685f625aa70a61057082b7c3d5a0bf5056185ebc664639229729c214c1526171b0f8d82bcc3de60b4b0fe585a6c2c561f590f7c8c8f445213053918982a4c2e361f1b054d82bcc3de617f304c582d2c3f96169b0b1587a2c6a92080104298fc4c71261ef917f08924c12022563191e82d4c1586099d0b3e87d62492737631b714e24e10021f890618828c43e113f1384b282394762637a31f094ec4e3df227910ffc8958a462708010fc48bf8467c60c310518858c414ee3c131f09c58dc1a8a09369b09c2674133615f304f5835743c7a3bac9e09c259410a616a319d185fe411ca1f09044587a2c15e617f30b7585a6c15363ca299f1cd5241002296312b18dd8c6dc6279105c58a0742be61f210bb08fc926dc70801117187c841942200d0bec48b8e10023f63057987d2c69021761134e87a0441c733ed0fac4fd8e16962f638b6187d626ec7080104ce825f44ce21759064987a041936176112044958e1a2e0d450f0b4a58e1002099d0b518268c634634810f90859f4133a0d5d0f7587bcc2e96346394f887d6248c7169d0f4e8a18e103a34ac9831c267410a616eb0b4d8bf0a6f4708010fc4830c42c6217f899d1c214c1456162b057987bcc2dd6169b0f8d8f28a634708530fa582b2c15e61df30b7585a6c19363ca29951c268c417922a39aa48d40a794725c305a94b28e3f92169d1690822ea714709650fbc857626147099d05518bb727e470c1f06a2823ba6e470c530b338239c63052b2399c18cc8e1076312305ad833b44bc1352396ce820745211392398c08a5c467053123841d8a58416b608ed12f04d88e63021e9d04ad8771c3cb60b5b041d8ce0a5847099d042982e2c2f1615f30bf9827ac17362fc39d88835726f87099d0b8d87c6c15e61ef30b75858ac1aba09a30ffc4970e133a0a9306498268c15c60d5c9f61c2004133a161905678d40a758716ed0b994ab0e18a60b0704b38f30e460608949661c7bec100e09f904c24e30e2ba61665044a4c30e51c209069061c214c1316178b057985fcc2e360b9b10984cd0e4a06085291a1c214c10661fd31c784d50e3cf20a79057e8270a52870b530f4d82e6c3de617f311b885e2c3e913a4386298241c3e0e) (ReplayFast.packedGroup 6 0x2d8f8eea821326b1f15f10fa04963e10920c53055d87eec160e15c704b38574c14ca1fed1510822546bfa1fc89e47c7b8c2f1a08f70af68c23c7f42169c9847c3674104e08671787c30f42f260abd06c94ec3e187a2b0f862d85f1a661f099b0af9827ac4f592d0f95c48214a6a1f1fa10fa04943e1aba16eb04f582bcc2be61feb04cd8d83e4fae0c229307c7e14198a1ed7168682222441f1745049b4f03e1ac60a7106c985e2414ce1f5b0f9d4c03e1712200f85a38ffde18b6093a97fbc219c6fef3fa1064e49fde69ee3edd0fc18a02a67ef08530fc28900c73ee35f7919b8294c501539f784ce8214c50162343042182f4c15261f1b0f798252c2c5608050bcc859f42bb134f784ce8308c3fd60af30b758357412ca1e4519bb4ddde66ee23371e9389acc1925337784ce82e7450161f8304ce8308c183615f3044d896c242ef1e3d155b4f9de133a0c23060d857cc11360c930f3e8a25c7c913c77840087e2412ca099d171b830442c221e57056b825cc656e0b9d175b8308c10360c1b0f79857cc2f56089b0f228214c50160a930be9821d25d6f08531f6e8a02c17a62ab79e9382a4a656f0965105b8308c183615f3044d8e2de3c8a08531c1888cda416f0b8304b2826741aba16eb0579879146686280a919bca85c4a2d3d3784cd82d4a5a6f0cc3109b826747c92173518ab8ff9a426f0ad51bf38835a5c6f099d04298220c57ad3a378b9087b043d0132378b4d8266c15e615f30b55827ac564d38378679827cc606f0af30af987fac57da0c229bebcea742e6927d784298ef5e3f0630bc95ebc26746f2e29571e6b8875c740a0c231f2487fac2daa3be090ebc26742d36099b0579857cc2d5609eb0b9a85b541ab93cd7986b8e8142d360af30b55821543e6930d7842a8b7c241af080104b28267412e60c231f248b7c43fd60af3067985bac2daa0d5d1cabc295446b12957922b8995a62af099d06c1824f43c7a2ee70f9a4995e3f060b8304ce8214c44af0d5d04f58b15e2be6099b185e4915e133a08530ba1829f42e6a27890b554be5e2daa17349bcbc267449ce3a050b4d8266c15e615f30b5582eac13e609eb13d68200417060855049a82dd411421fb5066087a02652f31811ce48256c3f621e5b059d8c48c7a0d289784b2825cc4e2e26711d4e4bc5e3f120c29064849c5e10a62a17128b8294c7a623a9c9e8bc7e243ffe17290bb64945e133a085305a98cd0c15e616eb183183574152633e118a04a85e133a169b04cd82bcc2be61feb0b8d827ac70a20c22980bcc60443c20b889ff3c357457c216aa9bf3c267410a629e706ae87bac13d61ef30af982c6c133615e31a734a79e133a0d830f1e8a8242e252ee7842985aac2b560af30ef985a6c19360b53045985c4a69cf23910b894939e10023667066087b043e860cc312b38308c10360c1b0f79857cc2f5609ab049a82dd43f69256784ce8c59c17060d5c98b3c214c13d615f304cd8ae226ccf2a671333c5aac6a4e09aa9533c20044f4e0935045087a0468cf0cf304f982fcc15e615f30bf987fac13361deb126349e9e10aa3ba796d38ae9e10a61f8311d3c7d0c19863f2696d3c267418461feb05798a69e2dd627ac98d3c30041b3a1789049d834ec16760c5b0b2d8256c10b617c7046d8281c160e1f41061e82254682209209f93c849c16a52f2784b28591412ca1e450f874ac9e133a1f351dfa85cd27a4f171b044d8d49e15e615f30b7585a6c183624c69093c26742d36099b0579857cc3fd609eb11704c89e10920d9d05e1830742cd22ac3061c8d50a504f0d9d062982c8c3e46168c97e3c30041b3a0bc30fa0830f413f2170312e3879942db20b8492e3c2b6418c20c790afe4c71e18020d9d0b4682a34177a22c70ad48588414ea0cd49163c314c3c66172504714d31e2e860d5c9263c267410a60cc30fa182d4c62820d5c97a3c2124748e1fc9045d87aec18b61f5b0f638359c3d3a169d1d838314a528f37a104768574a428f0d9d1a238314a5c8f08490bd38e11c51c13a4786008796c16760b890bc482bc454813447859185c8c1b25384784248219c14ce095b0fad8571c3e76169d053482e22570f333d05a94ce1e1a260d9291c3cfe042f113d879ac38b61e4aba1f0e9ac3c5d14198a1df69cc3c256c10cd29878424836743bba0bdd0eff8343c11e6086d18c08256c3cb60b3b05c485e247c7a280705ed820ec18b60b5b045d8771c42ba1fc89d83c23b4111a15d305d98364a7a0f3e3d05c44b41e10920d9d066e82774105e16f70479856b4470239c904ad87ec416763123115482e242fa23407843487f22480f0cad060983332500f084904548b5ca400f0c5b05ed8f8f25ff708491ce482e2419523e3d0629820ec52c20b5b0599897824bf7085b045d8b40253f70a950b4a824d243f7099d06218810c1846173d1df087faa55f7096504ce8214c2c461e2305ff8224c12e628f0947dce57412c930fb840087e242e7209390608820e24ef73583044a8e8342e0e1e5105ad8e3ca5af716ab1c388ea724af71ec7164089c2a52f70c0106ce88e047cd23aab04ad8796c17f608070f4382e1c148e0d47041382e9c10ce283b135d8a86c18020d9d06298574c14ca089504528a5842fa21fd119c18794411721f39058c87c6419ba09dd1f358253a4d770849062989cec767615d305328225458d217250fe4822ec18b61ec70b4e82ecc6e770d6306c949cee78763b3b958d8acee18020d9d05e1823b414c61e9d04e38771c4e16165b05ad82e0419ba16db0f9385d9c10760d4315058b9627877084906298574c14ca3ddb044a4a0ee10920c53170d8f66c2ba61f330532822543f8a3c5b196d8f76e5db609c70ee38596c16b60a07041d85a942d521fd0976dc21243d3a169d04d48307463d532db84248b1a42e4a1fc914b0822ec7f521fd1062d8303415b61ec70f4e825b41802096506ce87db41b220b810610858843d1a0ca30fb1830f47cba15bf0f5f8267c157e3a1104b98310c67113c5b860082124191e0b2f138587a742d3a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59c1171085ccc7dca0b670bb387d9c18b6165b04ad822ec2b4e0d3b1cf7917042f115e2184248314c2ea6229f0bd982ecc112a0b070f838256c3eb60b3b05e385e2415520c9cbe10ca2fc112a327f106f530863ffe1f7f067f8295c10ee08cf042f82f7c5fc257c1044a8241c160e0c5b04ad822ec167639ef068f55f063f6254c0b3e0c5f1c184e0c5b0fad824ec2eb66dc0b9e0c5e9c14ce0c5b0fad8216c3e766dc18fa082e2413e20d1eaae0c214c58ae09f2a2e0c2e24695e0d12ace0c30042f4e0a67062d87d6c10b615a70f9d87d04171215f104f88344aad830c0106298574c2cce1e6704b38316c2cb6095b049d8769c3cb62d81184782e246b1e0d12aa60c367418a61fff0bc4824ec1a76173b0f9d8316c2cb60b5b0fad85f1c2cce15bb0bc38299cba8208f50b7a832fc4a5e17b30ae99a904187a16fd0bbe87ad2ba830c5333408574c3ffe5a410bd2829bc4f821eed0ad494504fc820cbea8a0c36744a5e6a411b465f9063ffe3a9d0f488c724115e0d2106218d42418aa2df0ad20c7ffc1a3d6a4186318240c3f257241862987ffcb88216633e20d1a042ba55c418b8288de42bf14c418fd885e2412760d3b059d8316c2cb6095b0f3d85f1c2cce15bb0bbd877ec128e176705838225497023edd0fe792802f7030c4306118de2416714b81840082674eb020a190b0c85e3c159e15cf1a8187f3aeb031fff25009ea043efe0cff042f82f7c5fc20cf5062999a042ba61dd314058b3c43dda15a906889f802cd031fff2340c21941a3d7a8184b28c9fc11ea1f79040082674b9020a950f4a9a002b9036481157d8260c188627ff055759206f1026300a240cac9c184578818fc48214c2d8a15c5052f9ac042b52206f1fe582a4c194639ff0b9985dbc110a0899065c8a10c2c5d6b01862985bb42ba608650ff758c06da020a771e3b8df3c157d6d0184ce8314cd20216ed0ae987cccf203233705ce8fdfad20315a91037834443ba6280b16789f8063ffe0b8306118206c3de63d270bd5823ac15260c750f5185db294031fff047b8237c17fe16ff059f8c9fc11ea2e9f04b28314c16f2177906b78b3fc3d5d68018676856a41a223fff062187a44125d3fff861187ed44be2081a93ffcaffc3d2215a895ffc212418a616ed0f548574c3d720a65051c4e7fe133a0d9d06518268c2e66098304c68308c6c221feb061e82bcc10fa37e0967fc29943d223e24927fc5a8c1346280a947fc2a4c192609a31ca74fdfe729e378e97bfc7bcc3f35377f91d38214a4eff08490654822942f120c39049d8316c3cf5357f86298571c12ce2fa1064e4c5fe12761ec70bd385e24193a088d06c94e9fe16061792953fc33b41939327f995f8314a44ff17891cd285c1258ff0d9d06298befc3fba1f5310a38b91c708e2f1e97dfc300410920d9d10df8232461c230dd04ad82f94767e0b3b058c827747ebe0b8890dfc314c6a7e3b3f1cef8a2fc112a20df195fc24ec16762741062d8256c10e6166717014a2fe10920b070f838256c3eb60b3b05e388e1a767f3ddf18708b91c12b60b3b17a385e226a7f0c0104248367418a60b190f8c831044bbe0be51eef87f2461c22e47045d87aec12b60d93062d87d6c3c760b3b0403878cc3d8e0d6705c4826142ba6169d0ff6858227bbf08490654826a460b925df9e6f8e77e10921fc918708b91c1176095b06c98316c16761ec70bc4822343d393cdf926f85bb4500e305c926fcc37c12b628df8676881ba61bf0b3b106fc7ec42f113f5f84248314c10d20a691eaf878cc16662ff706c94f57e1786225f04ad82cec10ce178906c982234193a1ec7062d823ec194e3723053c8570a44bf0c5305e182bec2d4e09670573829e42ba6205f8ae1831ca7f3f0c010f2d82cec54f9279f84248e67c12b60b3b05c4831a414d2089511ae83272733f084905838571c112a1e69064e4ba7e17ea226e9b4fcea7c12b63a469d4fc314c160e09671c6148a7e1092308f12d78256c2f120aa910374a27e18a615d3104fc599c743e1e66978fc21242f4e086705338316c12b61f5b042d822ec198e15c70f9d85e2417120aa91f0fcd2bc62292e1f85d18bbca6c3f0c010bd085822743f0c5b0b2d87b1c158e31149e0fc30041092090705838316c12b6085b045d82cec5fdf178905c489fbe18e23bef8fa082bc467df1fb10fe448fbe1712093b062d85bec2ff639089cf7c5e246dde0b8898f7c2e24401e08cc9f77ca0f42f621fc89b77ca9bc109126ef86008367410a60c530fff821f43dc60ae305df82d4c3be21dd305c4824ec1a760c5b0b2d8216c2df617fb05a385f1c2cce1dfb06c285e14187a15d304fc856cc159a08610fb1829c46ac92a6f96578b60264df17251ed2489be78ee15be9e37c5bc413e228ae9a37c2f543d01246f85128201270df0d85044a8281413f1206f862982c1c2b8e0967044a8c18419392baf8400823843e6a17c10bec4b6be2f1234af05c4496be1b3a093b0f9d8316c3eb617c705338bc3a6d5f0d9d042d85d6c18b61f5b0bd38309c5e1d2caf8b788ab3a695f0c010424857c44d9d28af956787d02615f0c0104248314c7c5e1f410578857c43f92332f8554832a4193a08951a97c21cc3c39252f8f9d8b8bc3eb61e03053385e4a7c5f0c710bc44b8be1b3a093b0f9d8316c3eb617c70533830f4120617929a17c367410b6175b062d87d6c2f4e0c27152685e4a6f9f0bf511c049f3e10ce308f0f0185e4a679f0c0104248599c12ce0d67062d8256c3eb6093b0f2d87aec2f120b891367c7d043de22acf85d887f22659f0849062982fd473923aab180b8a01c2ba61ef10ff68b28a7e9f1ed50b9a4bd3e1092085b0f2d8316c12b6093b055d8f53e2f120b890fd887bc43f91394f84ce8214c789e0d5d0b75827ac15e615f30ff58266c184608b316874f13e18fa099c9627c2d14126d344f84ce8c13c18fa278f10274c13e7f1e204f9107823da7f1f33f714788324a6f1f3d27064949e3e6bee08529dc7c7b8c2dc6233699c7cb63c3b6d238f85fa8256c6301) (ReplayFast.packedGroup 6 0x17d90bac8fbcad11308490629894bcde120895055285aa4aee215d2b784c367418a617b30ae99a904187a0a63343056c262f6217250bc4824ec1a760b3b0f9d8316c2cb6095b0fad85bec2cce1dfb05838299ce4820894b484c212412ca0c530fff926c43f8a0be50654826a42e4a08a5055285aa44efe1789049d834ec1676173b0f9d8316c2cb6095b05ad87d6c10b609db047d8311c198e17c70b338239c11b615bb06438251c134e1fdb04238571c2f0e0a670ae987cccbae21e3539f885de4dde208aeb9f8d8fc411ea1fd0b1f8c314c3ffe59f12f788217ccbe20c9d05d9894bacbe31fff042f8d7f4bee159f1862987ffc19fe35fd064e830341766252f37b857bc6ede26ef185fa8f77a9de33d27147f5dbc63ffe1f7f046782f7c115e09ef04b287ffc7a4e57710b7f8291451fe5f7106c6903c43c5a085306218308c3fd6081b057987bcc2d361f9b170f82d4a81e30d6b1a9382daabee30c0d37b8c2a342d1a0d55047155dc618020d9d12978778c187a09030fc982ef42f7a09210b5a926443e815d71b2b88d7f417861fd10ada85fd2cae309650fff83034c0e21f7f067f8295c10ee08cf042f82f7c177e08af04f7832fc2ef216f506ce87ffce4e21dcd3e3885bfae4e31fff223885bfc1b3a7c71850e85a343cc60c3d1f708778c2f2564718b5e87e4a88e3096504ce82914466e0b9d1f3b8210c5015607186298f77c193a0bb30fd994ec29f630a77047b825942c6e0a451bbb5eec61a9e1f3f05cf821fc3b6e3c76a9d8c3674151a168d37a882ef42f2625af3ad8c23f42cf20c010efa8274419aa098106a8526c6d1c2791121189b2c4c5621fb1067685e2460ba76b1849d834ec18b6165b0623856ec190e094704d383034638d62b185fa8a2fc112a6791106f5b2c618020c530fff87dfc19fe08cf042f82f7c2dfe0bbf0ee6832fc3f621789049d834ec16760c5b0b2d8256c10b60c470be38599c128e17670fed82c1c181a0895067a914c43e820b55054687bb4f881653196f087c4a8a6309650fff9f8c416f217790537822bc3ca21e9104e85f8c61b3a0853062987ffcb48208650bd28574c14de1dd30f7699a44187a087d109388a4284631fff06c692444f2a241d10af8877c4f7a20895068f93f4417621789069d8596c2b760c5329e89f3842f6615d2a7e8c314cb1224e510ae985bb4c2a17bd185839224412b60bb1059d85e22a7a359d105329624417621789049d82cec18b6095b04ed87f6c9aa179d18b51828cab3a34e5105d885e241a76165b0add9d54283a30c5305c4824ec1a760b3b062d8596c12b609db0add8321c128e09a70bb387f6c160e15c7044a93d4464fe68d13c688574c9ca216ed3fa85e34618a61753146f5a34618a617b30ae985bb4193a1e4d2fa85fd4617623094afa8d4544dea31fb118e353d461b3a0c530fff87ec4c6a217b30ae987bb4cd220c3d0f098347ac6a30c013aa882994b122098126a8c2a44eac1755186298574c9ca21eed184a5e5462cce33cf062d857c4e2a3093b05c4545462dda5e50b0a8c30042be20b4d2430579463f620bf5182e5394618020c53228882e2412760d3b059d85cec18b6165b04ad82d6c10b60cdb0b7d85fec3c0e0b4706638589c2cce15bb06438251c134e17670ae382c9c3e8215d30ee98d524d7221fff067f91e42cf230bf5193f51e463ffe7391042f9ae4664fe0bf532c85ce461b3a7a9132c887ec43dda6691061e830d42c3a0accaac8c5e942bf165918b768c9fc193a719134c8c7ec42b51499185d082742e323084904548c71c2c9a669117e385d8c131a173304ba83352cd23361105b182632f5231fff0f1a828343c5a0d6b057998a462d3630bd04295f2461aaa0c3cae48c267410a616230f1187c4aa9230853064f87f7c2c7e30bcac48c314c2f666090a448c3004120e2f8105835824618020c53228882e2412760b3b062d8256c10b60b470fed82c1c108e15c70fa08225410e60acd05d087f5454fe0bc304e885f44132217f4a288d5e8418017911b87094f8490227610a488c5f1c104e0c27062d8256c3eb6093b055d85d6c5b5d7611860087ffcb022606135089cf04c9c16a118600836743ffe6c113e0899f0418797c1186319b4841b256c11ace0896bc41bd7411862982cec4b5e095b0bd98e582b0233c1f33408225290230849055485e2412760b3b062d8256c2cce0b07044a99a0483c167e186ce8314c2f66087312d785e4c3efa0acca9f0c2ec42f12093b069d82cec3e760c5b0b2d8256c3eb617c70b338236c2b76176705838299cbdc20894a0f0c314c3dda15d2af70c21241b3a0c5333408574ca5c20c3d0631965843f261ea90f5e8a092a5c30c533430858cc61297ce18b768c252b9c30d9d05c495a84e9c33b0f049d5538669da099cb270d9984d0c144e18409824daf1c3085b1d0f8296ad1c34c4126109c38618027e6104c082ec42f12093b069d82cec18b6165b04ad8276c2cce15bb0fed82c1c112a556131b0c212418a617530532881bc3d52756186a882742aac30c530ae985bb4639215a8acb0c318c5c421732a4b0c367410261793047e82e1282c3166304425f98618a66b213b3085d4c49bd7661a2509b184ad4166618531981828cc36a61043f877c42e3d6a61856a821343cd6096b057987bcc2d5616f31beb5b18618a64fa116c0877c412b616c70ae38259c4469686196d08367290c31f41064e8b48410b5606186298574c3f6216671ffb85e229f430c0123d095e862be22f4f0fa051e86180265a10ad082124b34217890554822a413a20bdb041d8316c16b60cc70ee38c452cb430c010fa08c3c42c1159a18629824ec16760c5b04ad8331c2cce15c7111a57a861002099d04cc87a64488156a1862982e2412760b3b0f9d8316c12b61f5b06638599c2b8e0a670ae985bb4193a1e1d0ff18298c1b2544a186ce830f4ad8217c70fe38209c184e16ed062d8596c12b61f5b049d87b1c158e0abb0bad85e247c3e0b88b590c367416ba5e212b608318c2dda6d21178f8364ada43)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc8a4dcc33d44f1d71b9867a8ee9aa3730cf51a27586e62faa1fd5061e85d543e816eb984b285794cd723a04ab5cc9dc42d3566b98b4d89dc47d157ab98600857842fc21f40a55cc256ce57308270433922e2c5732fa10fe450ae63baa2d8f06718f23ad9730843059c532e618023a6d2a5cc278417c21f40a25cc7a64133258b98f4085d641ab948b986ce93ce44f9e60b98fc987ad4136a16fd05de830f29e732a4d06ce5dce610021e610bb087a028e7355c10fc18e0dab67308010ef5897342fe61e610bb08f4b286730d9d06298204c2fc64d39861e8318c2ba5553985fa8f9a2ca730a0305ff514e614060b3ebc9cc580c2c3d593984248ecfc8c714939a934948e411ea30e104ad8796c1676178905c4968e410922ffb231cc225461ba30c2ad1cc212418d24a398fe48801c11755239a56c9dd64f871423997ee82122f8730c0104249c764fbb21fc9045d832ec157616bb062d8596c12b60b5b05ed824ec120e163b067d8796c1af6178905c48225418e22d810fa08d87c2b426ad9053c830e43e7209d0beecce91c12b61fbb04bd82bec2d4e45d8b2ecc2d0c3cf145d9b56c8c89c12a209690b788227ae3b3084917ee821243f9208bb065d87aec18b6165b0fad87b1c158e0d672bd49ab662d860d6ea56cc259412e60a0d3bac933642f1e099f27ac82e7a99b3080104ce943641432091905678573c3c9e0d4f0ee68f40aa1b30965390c97d643ef25158afacc2b7c3b9a1edea7acc7734e431775986008212418a649113ca88bd3c9432093b059d8316c12b608bb05dd82d1c11ce15c7187087f243de2081d13ee8327412d208ed23cc8574aa2b30849392c87f2411760abb062d8256c12761e5b0bc49286418e22d810b0f877343c3d725986008314c3b523a4704ad87eec2c0e15c704b382b9c61c253a90fe282f949b32491117a787bc4103a4a1904b483274127608ed062d8574c168e4799b9cc8594411a21f4106389f662e7330d9d0509831cc19fa0accbeccc3674187a08d518d353666fc326119254c8ab0c164a0ca50f998d5fc12da61993f4c82bbac3331dcd0b779fa66dd325e9995d38308add3308530ff58206c15e61ef30b4d87e6c16a61f833ce852a663f1260990ee685cbc2f2e1db706218308c3fd6081b057987bcc13161ecb05e587d2411220b390b61820e2c13308010fc482674136e0d9705978310c18461feb040d82bcc3de6098b0f6582f2c155617ab0fa48224416721739041c9a464e1d2096d063a85f043e7a1e54b48cc5a9415de1dd305cc8a7c2c2331ebf0ee6821fafc330abf0ee685efadc3308bb055d8316c12b6093b0bc4829c418e22d8105b7528666c820c00b90cc7e2412ca085330748fb743ef273e9220c85b142b8a0a5f3cf451066d0320a771e3b82afad033084906299afa414e21789049d82cec18b6095b045d8599c3f9270e904768574c3e6678e8b5f4da3a49de20aeeb9f4c2004133a0853054a85a54193e1fdf056f824d42d5609ab1001856aaf3d342e904249dba43f9208bb055d8316c12b6093b0bc4831c45b021feebb74ce91ca752095b05f282c9455863fcb34d49eec43de273a90ff750ba62c5e0b5106218308c14361df32a74c592c11562e72a274d2ea4112978e9bc8082672b1d30b9d1dd35a3a69f623c76a474c7ce4112970e99abf87c944f3d60e984b28267410a6165d0b118788c2eae0d770f5f85c4c2e360c9b0579877cc19e60acb0ad587914100209650fbc8aebc753a0bd90f4085a842e697969856087a02b2d3085305498324c509616a30b718fbc282d33b8f1bc75f9a610920bf51be78e724602e095b0f2d82cec7c7a2ffb05ed8c37451c172699dc78324aa4d30bf518708256c3cb60b3b05c385e241712546986008212418e23a470fa087f243f4208bb065a8316c3e1a250abfd4c21242de217a51db853ea62ff277a99b9e8232aaf530c53053292ea463b97ba98424829a46fee3a46a5d4cd4bc18a573a98b0988fbaa753369f047689e7a87530d9d043e87b8c187a1f1306aa8328c3d1965a98629878cc1666168cacd4c7c44f70169a9864982a4c19c61ee30ff7887ec2de2162f059288fba9d53084904b28214c119208293484859cc3ce609730f7282794cf125a29047b8237c17fe15ff0fe782b5c167e0b530b4d8266c15e615f30fa5827cc13d66b290adf9eca41676095b058382fd47bbe327f044a5eca62f120bf514035aca63c6a578933149e544f7a26e29044a9a6242fde17b10bc4824ec1a760c5b0b2d85bec3bf63a9d0bec82f641132398d0682956441add6e298424832a4135216a92da4598a63f620ced3b5885e22b45357892f2497524ad921fb10bc4824ec1a760b3b0f9d8316c2cb6095b0fad8276c11f60c470b338321c128e17670fed8571c14ce0c0d38e4821241b3a0c53067682a3414c61e63064e881bc2ba60c3d05f285aa44efe7f890fd99d6c42f2575c98402828ac2c560af30f79833cc2dd608cb34c45c7261b3a0c5334308364c187a7f8917109d044541615d2ab64de544f7a21fb1062985e2412760d3b059d87cec18b6165b04ad87d6c10b609db05a3856ec2ece1fdb0ae38299c6bfa08952fa485bb42ba667e10af898d82be930c0106298327440de08732cb09f3846b1e5ce0ada4c5e241a760b3b0b2d8256c2b7615c71afe856a2ba930849062985f1c3f8e4911062d8596c127609070f6382b1c665e1788a8a4c29dc2c6e3cf3182189502bc936c490be387f1c104e0c27062d8596c12b61f5b049d8241c3d8e0ac7055d85d6c2f1230af05c45b12641be093b059d87cec4a5e0c5b04ad87d6c2cce0b070ae38299cff126f09044a5fe2610920c5304d482a9460520c9cabc4cf77cf84167898fff87dfc19fe0a57043b8233c10be0bdf0b7f8e8142d36099b0579857cc3e9609f304f596c2413de1fb138c45a6261002748904ce5c6261002099d0fff85e2412760d3b059d85cec3e760c5b0b2d8256c16b61f5b042d85f1c2cce08db0fed82c1c2f0e0a673444832fce91331f31d4e8357417b2) (ReplayFast.packedGroup 6 0x2daea3cad3c5418ca2ac2adcac7bec17f615f905825ce563e821ed5046087a02872b087904e85f6561316749505799e3929b2b08f3140085fbc2cce096706b38316c12b61f5b049d8796c3d764195af4a85e22fd2b0af904d757a567dde0848b74ac2124748e33eebb4ac5d0c42d956958bd29fea4112a0b8910f082c1ad52b727904ad82cec10ce5a78b14ac28642c3215d8be4ac7ffc1a6a17350fca824b2e92b099d05c5857cc13d634c6bc4acf2041129589586098c23ad12b0c533ca88bd3c943215d3059d823b46fed5f15859d82e1cacf14f1584248314c157615c704b387f2471920c9cb58ac24ec1a760c5b0b2d8311c128e0c0d0f465745618b617a6b68ac2594133a0b9d051e87de4dfca08f704b9910542c6e093714408256c19865a15172087fac15e60d1b0af187734136e0bf5393c56856133a08532e0a8c50418460b530f1e994c42d355c158ff58306c15e615f318318226c3e25441584cc94794134661c5060282bcc2c560b4b0b4d87bccd3ca2540b7f2c2c4cedca57250b1b82664c38a0af305a585a6ca3ca25412ef2830142c561ef334f257796133a1fff0f1e85e8c18460c1b0af991f1416d60b2cb4f2c232c71460ac30fac5479612ca314105128206c6e7a6ce4b772c206c5efe0a32bb72c259419ca3a050b4d82bcc14566ce53b9252b96109216f104f887f249d5217250bf28c7d2d9cb099d247285fe2e9cb09650bc182e64104a2042bc72c7fac5c8158e584b287de4e1c948e58b9e82012e1cb0c0104b283674b4ca1ed727329d994102a08f314008ee9c11ee16670f338259c147a0945062d8596c12b609870ffd8796c104e0c3d3c529e994136e3d271f2e8324c16aa0ce31dc787d043b6e0937040485b642f094e65b9d282592eccb300d2f4282fd4136e7a6596869ee92b4cb726532329cc94774d726594008599c12ce0d67062d8256c3eb6093b0f5d8e7bc126d6465851e9669288cb0849062987ffc17860c9d040e87fb43f9215d305528774c14c6176d0b99831d41a861639178b5ee9612ca1ed729d29f694e74b1ee5375c54e9612ca17090b7282222fb4b088b054585a2c15e615f30ef985bac183615ab22405669612ca56a5047a97a142c8a1e450f6b824dc11ee0af504db9b494c77156a584b29cc94b94a5e850b22821143c8a1ed70b1b824dc11ee4b2533925729612ca78a53f92823dc3c8a3776b252c316c2ff61784bc52c25943dae164530528b43417ea09b6b052c222464222e40bf92c2594964a792504229dc962c6e5725849b99c961b3a0a711e0785e24102674e0a592c2984c649732584b287b94a6896325849b9b494136e5d25842a88fc2da4b0d9d3d5c85d6c685e1f5b04098d1b2f24b5f453062828f4141a478504b28367410a66025109382e0c18461feb040d82bcc3de61e6b0b159609419c644e1061e85f1c92220c5b0edb824ec3f1a17890ef6829c416a63d210b1b5609618020849129789f3c685e4744b012c26dc9d8a6ec51e07858dcc38a0af30b4d9c7148f8b096504ce8206c18361ef30af98582c2c5617ab04758332c180a17f90bec878f4167a1da304128f45c19c20c91063a5c716628251c5866189502c38b099d051587fac6fea0c04b762c338cb5894ec58f35825ac15e61ef30ff587a6c6c1d5ac5a96287f8c3b6e0ad5042654b161b3a0bc3061e85f1c92220c5b0edb824ec3d8e1e270bd387e342f120b030af687e4ca18b088d064e583164a1e099ca062c2bcc3fd65e98afa2d63a413396f459b57830041092308f12d791d1612b60b890bc482aec4fdd4b458fe482bc43e81534584b2826742ce61e7304b983394740a6eb9047b85a6c3d36099b057987bcc2be61f4b051585aac3c36096b04f5991141aba4a45050687e8ca2923c0f067194ee4671d4a4584ce8298417b20d7d04be85cd4109a09b70edb9eae4a772342eb222c28f4bb0a47850bfc858dc14e23c0f0bc4824ec3e760c5b0fad824dc2f8e0a67104a9450453294785844c826642d3216370feb829c41ac60b250bc48e69411095d8584ce829842fb208990f9e826642d321f350b1b87f5c136e0a7106b182c94f5723ac9044257a1612ca099d3f3c82064e4f2095b0f2d82cec170e082704339e21412e63a05375c823dc13360cc50af9969e413d60a6133bc83572f10b51050f0a90214a371488586ce93ce4fa0a7c9104da502161b3a0a3d061e9941411ee08c50662858dc3dae09993182826dcfa0a0a611a0482222c60b2d0d1a048983afa0b0c011f2e93ce416aa1eb52a82c20d43e816505b48287d142c6e590584cc8ca8ad20b1ed71559826647c25510584ce933e411ee7ef90f6b988141112088b0b4587a2c15e61df30bf985bac15960a9b17b883572c40b0a611686826dc93720d9d0429828f4187a3e5d0bca82e0cf3f20af305a593fe4f7f20acb0ef98326c192645f9054953fe613b275f91ff88324c50121f58bdfcce28c133216990b1b87f5c793a0b252a9c822542d8609370bd2830daebf3085304ec8ffc48bf308b318315e7e6133a08530b8d8324c152608b30b9e82a8c7b657ef984b2959e4136e42f9053085e2494320a710edb8ca5c2c6e3c9d2cb483264104a37c2a17cc2bd44f1e2cf118ab8b7c299f3099d31bc991e4136e5a79053082bd4cef20d5d0b7587bac15e61ef30fa587fac2e960bd9061187e0c68c56779851e8ae8419460d630b1b82664180a77a90bec58de6133a1ed728bc822241116168b0579877cc2dd60acb06ae85f64147a09991a908ae82a2f30a6116869cae4136d7e7984ce821f4173a0819223c9c6e2acf37ab90bc482e243f625468ad3cc5e243f622f46a53cd3ce43f25727984248314c157615c704b38de842d3a08ed067698ae2a8f30c1d0fe4591e6f57263b8a23cc259412e63a05375c823dc3d360cc50f79825acdf7242b90edb5bee6109257b906295dee62cfa0bd8abdcd4ee4611e095b055d8571c12ce37a1143185a72a7730c13049b58ee610923b1d1b0e9cae42f120b8904ad82aec2b8e37a10b4e82aa414d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54e10af985d0c7a6d726d84ce87cd4126a3a9d053e95382b8db099d042985aac1356546d8579857cc2dd6169b060d8308c170649acb836c7b54c0d9506da754924e2c0db16d51220501b66afe1fc8bfd6c20043f1209650fff87c04110208110608828442c2217490b7382f9c3e2e1697042b8295c12ae1f570fbc906b2eb5b4ea9256c556b6670617d104a88fe72f35b1fed053282f8c18e549ad86ae85d0c571151ad8fc19da5416a541adb21682984cd5a099d1dd39dab6661e3a04ab56cef5c184566ad84ce82e74147a72acad56dba542f116aad866298ee2955b4ea929345cab612ca099d040c902b42d9a68ad056b825cc3c8a217706118306c2be6089b30565a2b62f5a086d06cb82b8413cd60ad9c5b82592815b0b83329694cb41846081b0f7982f2ce65a229d28968a0045d164b2d8b618285ae65b1699069c54cb612ca0a7306728e814a25a169b114e82bcc3b960b38b296cefc45e42085505d58fffc925b0af30b4d8e812a25b096506ce88e0412b60b870413830f4c45a09731d0282b5c2d360af305d59bb345e4256cd06cb588b61846081b0f7985eac5e420d971f2e85e543f69642d84b2977343f0a1ee50fb2879142c8a0ad704f3823cc3fd23ba729e688a7417060c23040d87bcc2f564bcd17908efc2979b61cd17908365aa79b17830b4c8810a879b095b0f2d94132bb9b099d2f668e8142d36099b0579857cc3e960bab04f582f642fb241cd170e587362f5a56cca0e6c26741a7a48ccaf66d7334f5996ecd8ba28345a9d9b099d0b3e89e3aad9b4cb91b0e92ae463017acd95d382674f49a0c22a566c300412ce2e8b04ad82f8413c23f70ae66c2674e19a0c23040d8306c3de615f30bd58332c2fb248cd8f9e87ed2e19b099d069e85f64819b1f4b1a938332abe9b099d23a68308c5be20c1b0f9e898228e9b099d049e834f47ce21f34a5a6c267414fa167d163058d36133a0c231f2487fac18360af30af985bac19960d5d06be82f62b29b0c232c068210c2d6636dca8a6c7e24133a0853212685d242eae464d06119603410862256a326c2674f49b1feb060d82bcc2be616eb06659dee41ab9424d84ce8214cd11a4a8d0b118788c12460d2306a999a349d1a0bd90bec82a648099504d860087b84ad19404d840087e2412ca0c43061187fac10360c1b057987bcc2be60cf304c587b2c3cd61f0b05e582a2c13560b6b044d8e0443d025c91041c832842d420a4d0b9a9f2544f220b090416876c42c521625059c53a36199615f3149455a363bc21f40b346c2594193208250bec9dea43ff14a8d93949ca36133a1feb24fa8ef82851b0a2d05e68237c173e58953a46c256ce4f1548dbc468227c1a8a17eebc46c5d14118a0b6eb446c20043f120b4906bb8340414921e49398685bac3dd6350d057987bcc3e961feb0ba582f64b01a1f58b986c2594133a08531fe083574b01a1feb040d8306c14360af30f79857cc3be61ecb049585a6c1796091b0fcd8332c1356164b0455820e417b217d906be832642e6a0d3528e28294c10861e25365c82e943bca1fff2cd487e543b6a0ae90519828b410c5580d84ce8214c184608430b3e85d0c5929400d86ce828b4179a0bff043f96254d6ea0c133430823f4b7eb0d6316615afd63f12096504ce8214c1aba17430b3e82f643e960ccb0579857cc2d361f2b05a985b143d8a1de4a4fac20043fd60c1b0579857cc19e60ccb05ec85f642eb2260cab7ac332c52923810a37ac5e0c2d323ce0ad7ac20042dd61deb057985fcc3e9616ab05f982f642e6a2baf19a65d3d62f2658f50fc9593d62f2644f5a87a87e4af1eb0c4305da563d61b3a0c5305f187f8c9a7150f586ce8314c3cc60a632fbac30f43bc615d2a7bac3274103a1fed0fe48574c6bfa0a631af05add61b3a0827043385e4c3f261fe31aa05f5d617c65d7585318574adaeb1feb060d82bcc2be616eb06659a622f2eb1f8904b285bac13d60af30af982cac171627911584579d612ca0c533c9a85d4c9e6a099f055f8793c136e0d97056f87afc3ef258b5047a912d4b56a47392eda82254120e0b07062d8256c11f617fb3b9c9031410a616eb0b4d82d4c3f060c23060d857cc19960bd904ac8e6342c3e086f0bf18c23c2f0a2cc30f6189cf466a95db58fc482594133a1fc5045285c94165e0aef06218308c3fd60a1b0579877cc13161ecb0b75822ac4f221f490ef282694107274e513d656ad63bfa6cb5044a87f14114a1725059782bbc18867734b65ac2c1c12b608670bc985f8c2c3d44b585329e2d62d86086eac5acf9a4a16a089504328587aa16b0849045285c942d522edb379acf9643fa14f3585fa94cd2ee6b3a8d064c85bac13d60af30af98772c139673358b618c3eaa66b08491b0e9cae412b60b070b638571c6f42169d04d487fb489d17935b96a823d477e20bf50efa8267c157e1e4f04db82b7c3d7e73d50efe85b0c2f86086f1d468214c18a616eb04f582bcc2be6179b04cd82d4c3ba615d30b338316c17b60b7b048385c9c2f4e17930fc98328c9faa0a3304b68587c1826289ea7eac259417861fc50f1282894112a0aef22aa8258c128573d584b287de48e7277392f4c8214c18a61feb060d82bcc2be616eb0b4d8332c16a60bd90bec8774c2c3e398d0ae9821bc2cce17a5062d8241c112a08a50b9282cbc19320aeea56ac2fd42dbd72d5aa2a8256c3cb61efb04038209c10ce58d53a6ac30041b3a099506ca8cd642dbd58d586008367418a628071d55969542ba616ed055287a743d8e09c70ee38316c2cb60b5b0add85d9c107615a92cb085f4463922465061e856842db209f9040982e12caab1e910f5c5155617ea0b2f0f4890e543d7149558b0182b7ae2ab0c53067687a743d8e09c7062d8596c2cce17670ae982a9414c6596115d05695618a63e691d558574c2dda0aa50f4e822543d8e270b062d8781c3cc954559f018314ac8ab28071ce4511562ba678558531823b419196855842482aec15f61fc90632825443cf17f958bd38299c18b61f5b042d822ec3e76) (ReplayFast.packedGroup 6 0x361d14309cae2dc877739262182f62ec871745058b5590eff061737045b8313c3d3e095f0faf8337c2f5a0bf5040c9b10cb8871745040f5b10ee886641ca621dabf42fb17443848382c1c18b6095b042d82e1ce5720a613d5c82f642fb26afd0bfb5fe0e10021f893b8182984be0655830418830c4146216310f188775c156e167705bb858041a020a491f4587fa43f5a58e4aac1c300410927739344187fa43f5a4e8306a082d0412620d3104bb87ddce2060cf6a741d720cc5066c833a418300417ea54832b66856e4188228f305c758a0e2ffe214711c78219ab9070bf514c35b20e2e7e082f25565d20e95aa74d4aa41c2fd4b10564838fdc8ff042d321fd8ac41ca5ecdff9688384078343c2e1e1f0f0b7b8275c10326602af81d6c0c9cca773939815dc0e17b217d9040c98c0cd6065b03866289572d6074e65357e9cc0e3e1e17450efb58c0e18020849308183504168208310498834c412ee1f77067b9abf42f5a09d73881c262417ea3b1cb081d180c9cca6afd04078343c2e1e1f0f0b7b9980e17ea61cca301c78243f5a5203260182fd43fc22986a901c5ffc428e086704ad82fd43fc23180a601c20043f1270030618828c42c621e310eeb82adce64970039cc697ff42e7e4ad50ff09d352bffb57fd37fec5a3c1ade77fd85fa95b32affb0bf50ff08a5ea8ffb085b0f2d85d6c18b6095b0fad85e9c12ce0c272efe5f7f63fc24aacaefed3ce489ea342ea6fec56fc117e16bf04db82b7c2b6e094f04df82e5c1b3e16df35be82f642fb2398d043782be4f6fa0b2f357e8303c3fd20cc5217e5abf610020c890544832843b821e80a17ec2004133a1e090436983f4b1fa1e810bac83574133268fcac7ec7a64d1fb0aef05929413452e23100b07ec2004133a4ea923be835742eb21e810b0f87a64f779477d84cc9a9f2f6fb099d0b4c8b872d6fb0a613b9c8fc74181e29a50ff48331492fa16f9057c82cbc10de0c431fe085a6470da1db90aec525f61002099d2754989f413b216c10f4082c84a4fa1fd905978ec0410de6a7d04cc89eb2d4fb0aef059295a542c3d527d9bd682672c4fb080104ce857643e4216e10f60833045c3a0849051e82e0c117a0c750651825b42d862ba104378256c1576097b057d8571c2d4e1fc935f683272f77b32dd2b4a56ef61002096504ce944f414c269bd0f7282794740a169b057987d2c2d5679bd14fd9fb72f37b0801314a82672d37b0801042482594133a773d3f6e83064143216190f0c85f9c17ae1f8f052785d3c2d9e1dcf0fbc82b8415ee0819379e87e143eca1e4504228a10c3f9e0d8f0f478223c653a08f304368a204164a4ea904ad82aec160e7894b79ec214cbfba15d8bb9ec200412ca099d042982a542d2a09350fbc85aac9fba09aab19ec200412ca099d050c858643f9e38a30fbc91f72ca7b09650fff821dc119e0bdf1d4e87de4acd9513d840082594133a423d054a85a54193e1f350b5582bcc2d363a050fbc948f2d47b08530fc185f4c1769523d84298ef5c7c91423d840082674b7ba0a190b0c85e3cc879543d8ba28363ac87b0965281e82794740a169b057987d2c3bb1503d84b28214c3ef21dd92feec7d2c19964fdd8579857cc2d360c1b2b5651f7612ca1e45120156f7612ca1fff3f6e821dc10be65dd042a87cd42d560af30b4d8e8143ef25d24b2eeda77412ca1f792e36905b2d3bb09650b39879cc13ca4c5cb0eec24ec3d765c1cbf6ecbf849db95edd86b68568c14654edd840087e2412ca7d5d0418830c4146216310f1882d243dce1dd70b9b82adc2f6e167705bb858041a020a493d32878243fd2475d05309bd7414e609730f72823dc198a65ecb7aed7494b8da17352baec26742daa250ea3aec2594ca3a1f85066287d1411ee163704b9964144fed7d5d8fc48214c94ba2d7b2b2e82e0c10aa09351d4e8338411c2726d067985b142b8a0af305058772c1756386d05ba92bb2acbb099d1d4e82fcc2fe61deb13d65a97615f223f4a52ed747412ca16730f39825cc3dca15e53dce9fe7298bb080104ce8214c16a6566d0b4d8266c15e615f30b55827ac3e6a4ded0b9a5fe76133a5af506ae8be5c133a1dab0bf985b2cef717b9d840087e24133a1fff05ce82e0c10aa509d0f9a85aac3d5615ab0ed582bcc3de61df30bf9833cc16960c6b0f3585bac1a36169b0b0587c2c2f56166b047585a2c2d963a050b249a62417b217d914a48e63413c61f590b4c85cf495da0ca10b50832442eea0c890626831d41362080d048685db2a13b080104b2974943e6a15e50b55826ac15e615f306798342c3ea22ff50ba85ac76133a16ab0ad582bcc3be616eb064d88fcaba3b099d20b685aac4f9609aaaa8ecd1945001651d8ad6963928a3b0ced18915e47617b61fdb062d8256c1176511d859d96ab2c23b1e4704a38316c2cb6085b045d834ec8039561d8ad6822748c3b1ec70ae38771cd43b0c5b04ad82d6c10b60b3b041d8c4f2f83b21e10bc4570762b5a5aacb60ecfe2417b54c1d84ad82cec9431541db40e832bac83b0849062987714178a0894b40ec7decd0aa08a532aa5407619124fed05445007618022fef042457fb62f123e2f1df753fb610021f89065885ac4476147ed84768298c13195bed8fe49afb618ca3226a5f6c2124119208a5227458fb617c61fed0ba65f7b610021f8906788fac29bdb0c5506ae857543d0165ed840087e2418620a310b18878c41a020a492e7687b5a83db085306298260c3f060b530f998ab0c8f2a15d305f28247414c61732a576c7e2417062041179082ca419217ced8ae0822f2b9db58ed047b821b4c8ca732531a68c8dc3f0651c4ac76c259412e65f4d25a689e3aa1db5d150bfd583b610920c530fb693dd2bedb080104ce915b4c2da0af30fa585b0c3e860d5d0f75877ac3de617f30ba582fcc753a1f350b9a87b543d021f590be0877628adb596d1d4e925b2b2db55c106c18e0da92db08010f9a8e55c2e69616d94d38267282db080104ce87cd42e6a0855062a9c1b2acdb38370fc18214c13e6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf304c587a2c4f220c893ef685cb410fd6fb384b2826b4b3660adf0adf825cc2e5a7e330f9f5aece1802084906298216c11760bbb0b33996cc3e821fc90ae985fc4644165b38600897ec109179b3851e83572b36709652a19825843ec25eb32d5982004e5661e80af59c2004150208f7273291acc2e5a1db6a359c2bd4bfa67268ad59c2cfc12e60af538715cace19e609f305f982bcc2be617f30ff58266c3bd668b2aa59c25942bca27911c4a904cab16716f53f6e5a2ce15ea24c6a459c5e94130970b38f6c82612a167171514009b07417a17f33867a98a8ce6656f33b299825929e67096532999cccaae670bdb0fed8316c12b6085b0be382e1c91097333867a959b4bd321feb060d82bcc2be64d3384c582a2c19967bd2b299c5794740a169b04cd82bcc2be6088b0fa5827ccdc854133867a97a62fc670cf520b4578ce4af61e510f4e914742fa15633b9198b42acc670d03045a518ce18020d9d05e18799c7bd64accb919c7e1c78421e9cb119c5bac13d60af30af98222c17163cf0ba19c358c2e0954338b7a944f2c8670b030f49510ce15ea3f4ebc19c2004167215c1049c520ce164a0ab8b819c212418a60cad1231500ce12a272a2bfe9df7b419115fd3857a8f49adfa70af53fd653f4e49fe0a92bbe9c5bd4136d57d3ade993a4acfa73b491f8e9888af7a72791372156f4e1a2a28011ce482e24400e1666b1e9c212418a60abb0ae38fd0414da166d0f8e5574e133a08530b8d951b4113559d3860083674136a61b90f5a5474e133a0cf305f982bcc2fe61f4b0ff5877ac79da17d8b369ca234f5a546d3857c8a5eaf5a7350d356956b4e3d166e42b569c8814740a46f51fe054b4e17421f40b169c21242d3a0a69132e5734e2c6a0cb4b669c214c91a62f88ba69c3674104e086713e793ce41026224d0fc95234e133a0c230ba189a32c1a70cc52c915034e2d3a232b053c57d4e2dd609eb0ef582bcc2be617f3044582e2c17e6501cb5a9c2004c2a6099cb9a9c7c3c3f5a15beb1a9c367418a61e63053189c52daa70b87395c5354e18a61f930bc98298c6051455384248314c3fda081d0ae987f2414c62a0ab0a9c2a542d2a1e950f0082c04e4a54e538ae99994cd4820c3cb329c314c2ee60d730ae95694e3e8a4194b529c326412714a53aa82830f2e4a7545330c98ed2413160af305d591a8c125e0cf933c95514e80a65852b229c262c41860af319a15614e12ca7e930af29e64c76915053842482aec80d9405384b29864c19d21ff724aa9eae48ffa4538b3c9c5b0c2f5d479385a89064cdd26279104c585e2c15e617f30ff582e6c6c1e75933bfe914e2eb277f63056f5564e83266e9313c89e64e1316178b057985fcc3fd60b9b1b075864efd2641938b618d4b2fd270b5132719ba4ead261ff6a749c2fd4c8aa7e68ab49c2594d9260b3f229c825cc3c8a42932e4987f84dbc60adea149c5b343f5a73e8ae49d2ab4eb596c9384369dff415be16032cf19b78c9d52492304299dc4c19864b1305d585eac15e61ef30b4d8206c570d7713842987eac10d60af30f7987fac3d3656aca589c330c3f120849042987ffcb02615ed064e825b4176a78f50bda87e0c125e0d1105a985a6c3d360af30f798282c15d60c910b61831242f5e17ed06c69e47413a21e5104a887f2411760cbb0f5d8316c2cb61f5b049d8241c62fe163b06b382e247a561608ac09c7dd42d860b913ff187ed41a22791d04e85ff8e3f1208530fff8310c3f060b530b4d87a6c15e61ef3050587dac3c160a510624832442f6a0a0d0bb65b78e14c2381d04d5857cc18360c230fc195d8ab3c73a050b4d87a6c15e61ef30b5582eac3c16086b1c0e829842c064ea92571857b4d5c6096d34915ab8e3f860bb4a571c21243eea16c30fe182e4414a21fb50ed4834443f922c4104e85938ebac60adf3fb18e8142d360af331b15c38e12ca094506019cfa281c716032dde5fd8ef6c65f638fc19bd8e15c216031af88e072aec708531c0e8902c2d557b63b1b182bcc2d365490a5b1c314c2b8e096718ee58d8e2d5616030570834d2bac709650f1a82fd4c39a0b3f04b98251498c616cd0be687b7c6a464ba31f348eaac8a724a63314882bcc3fd60c23062185b0c125e17af1ac588eaa94c70c530ee987e0c2ba63fff0ff683444de6a169ca631d818c3f06453906118206c18361ef30af985eac11366a3d05495818efb461edf04568d48c9746238104ad82fec3d0e0b8705238351c104e73a2a5d1d52e4180173a39f348eaac2d86283b0bd75f68ea922169b05cd82bcc2fe6088b052582cac1756178b20d1829842d8617af1c258a5ea83471f8905448322411e224730fa4858a42f6966a385b6828ca8d470c430f8887ed2b547095b35ba5aa8e685e252f20ca5ca8e114a1fc8a951d515461c162a3840082594133a0a7304b985d9419ca1ee504f285794740a169b0f4d8266c1b360af30f79857cc3be6080b044587d2c3b960bab05f585f2c13e609eb0ae5937f4e8460c95054a87a543d2e16b70b2785a7c2bbe083f0f1f82cfc2f5a5e22ac91ce9b4c8f16923864e9248e3d8e15c7062d8256c11767e23859d97072bc47081905fa9488c6c3a61cd265c85be4e572092f04ad9e3d412da37a0a911c5d14183d6223840087e242ea21f51058885c446239742384009f30ce6860b150f0a93f0ca78617373b618e28c17b216c1057c87a04e7860baea7e1c20043dce76c31c5182f642d820af90f408585ce7870b21324154f0e10021f8924e1820c418620a310b18878c43bae0ab70b3b82ddc7d161fad39925270e100276c31c5182f642d821e8105909920ca4fa3eacbb61c2004a58617d90f9087a04198216c3041c878e47d5952c384ec9edf4731a3eacbe61c212418a60a6d0b368315c2f6e1fb70fa78777c12fe0b7f0bbf9b90c2f5a160f0ff483314193a1ec70ae38316c12b6085b0be382e1c10ce7ab905fa922e2e6870c0104249590c3c8209410f088244417921ee705ab8335c2dae17ad3b219b90c2bce1fe905fa87f8417a2) (ReplayFast.packedGroup 6 0x725bac8d92e8aa4b7585b3e2d91b4c3b5d7c5b8adc88fd2b8b71feb060d9316e15e615f3067985bac1996785bbb9c89632b0b709652ecd825cc2eca0ce50aff9bccc740a1f0f0b4d87a6c13360d9b255682bcc3de615f30ef987d2c3b9617cb04f9827ac2b9649c2aecdd566c2bfe659b399987c3aab3735492ccd5966ee4f2095b0f2d97c52b3374e9b0b619fa6c3c124aad127f9ba6cfd297e9ba36997a6ee66609f6b74dd5a6ce4f14e9b8549833d4aba5569b85389f072cd370965057287b94b53709650b2287914108a7c9aa94dc2fd4b2464cb9248d5f26ef1361f0f0adf85fbc113e0bf50ff09d2345101789baa8d82fd4181e099f055f8587c15de41330ff582bcc2d365b1b28268a20412b609673e8d8f03ab637085b0f2d8316c12b617a704b38dcecfa370853062985f8c2ba60cc32af95546ed2364cb9060794134b237748d0f2d5a46ed52a491b86079c46e6c3a748d395c5846e133a08530b118788c1aa6093f0f5f82fd4e03609650fc287de412ca62cb05ff825cc2e26171b064d82a6c15e61df30bf9833cc13160acb0f459ef4c161e481b85a285c7ae03709650fbc96bac12ca61cd05ff825cc2e261e450b8d8326c15360af30ef985fcc19e6098b056587a2cf7a67dfd0587577ae133a08530fff9082c144616230f118248c1a46095306a985d5c11ae0d770bbb82f3c2ebe093f06bf827fc3f3a0cff040c9abacb5d716c316965abae12ca7dab0fc282b943dca436b053094dacc1d60ae10587821142e3e1def14408256c1576097b057d82c1c94d560eb84b297daccad60b0eafb5c2ab410da087f05ff85c4c2e360c9b0579877cc19e61e6b0ad59acaaa6d7096504799d5aa86d7456b2ab582594161e086d3ab5c791417fd556b84b2995ae128a5c72a2b5c2594c0d6164504b282c3cd8d6504d042d8296c3cb60c5b0b2d8256c108a0907067d82aec12f6171f0ef7929ae2d860b430f378a3242f4a08951d6e879e2d8d709652754924e42dea08450b8f877bcf416288106218256ccb160aaeb035c2594500208f30b338259c1ace0bff062d8256c3eb609450522824ec3cb61ebb0587877bcb5e65a52bed5c20045fc250ab053983454500208f30b338259c1ace0bff062d8256c3eb60a93049d8796c3d76171b064d82bcc3be60cf30f35856ac895674ab215582c3c6de20af5330550aaea09a5bd33ca8823d44fc2087eba55db1cc161e504d2e0e512ae14c22a7105879acac10fe0aad3ca8542ae12ca5d2b05ff825cc1526171b064d82bcc3be60cf30565856ac753a432ab595c200415ea0ad5049a8e8dc1099432b840082bd4ff155d2ba0c5826b4a59662cb27e582c3ca09a085b052d8796c1ab60c5b0b2d8256c16b6093b048385e9c2f760cfb0ffd82b1c154e0abb04bd827ec15ea622b0bb891982c457084931799e0ac112a0ca9187087f2419a2096919139b22af057171f042487e9410ca1fc9278a878742f620c1304fc925846d5d4fcb857a9e12c4f22634b0bb89db2c10fe49cb04ad82aec3f760b070ae38259ce0660cd10b8f9972c2f4a6c8ab2e5c2124112a35fd0fe48207412d149cb8f7d8201c10ce171f20e5c304cb12a0d9324b08358c13f176cb856a85cd42d5615ab0579877cc19e6168b3ef682a22a59742cb3165c5d142e3d42cb8b61879bc2dea4b4b058793aa4899664cb8bd285c7a899708492ba58256c15761fbb04bd82bec2d4e1fc904a88c89c12d217710f789562aae971e5b059d82e242ee26a61250c821fa9697784b13c89552c2e3d634b8400832244d5a168b0ef982b2c2b567f8aaaa5c5e948896095b0fed82aec3f76097b057d82c1c12ce0895232582abc1872668d0ef782d0c51921e78a325c300410920c5315618f4ac114a6b0b0fe487ecc3d8609511b578274412d216913225c2fc43e81444b84339be2af097080104c582e2c15e615f30fa585aac13e67f8b95d7910cc3d016f8bbec582bcc19e6098b0f3598e2c10fe0ad50b9a821342b567ded1ae658e2e18267cf32c4a5f62e3e9616ab370582f64886620e2aac5da98410fd658b842482aec3f92618b0fd285bc4558617e311f75862e164a53a8a0c5c298415c23a9d0587833cc13e60cc5043693aa415e615f338f98772c14561feb05c58272c11ea4c8b3645c5b0c3cdd4c8b84248314c2b720839268582abcde16095b055d9ac2c3f920c65156187b0c3b666f44b785c2cec2f121f310b8f8a204ad2a1def0fe282012d61708490fed82aec160e68550fe48254418ca48e904e85342e3f12084904b28310c18460ce5049c82ce4193208910ef787d242e3e1da91cf08a202dc170801044585aac1512660b8f9a910cc6f217a0b84008308c5be23e490ff5831543daa3c10a105cd524a8157c0b8ff58306c15e615f30679934caa8171fff3eb98295c10ee085f17f09802a90170a9306498c28c7c61600b857a927ca80171ef104b45ffce2cce0d67062d87d6c120e1ebb36f9822528fe715a91dc68599ab7e70bdb041d8316c16b616670b8390fcecca60894bef9c7ffcbbe71745068f5b7ce10921de90f7487f22abe71dd305a9597ce10921e5b1fce8256c11922abca4f9c999cbed971f384248782410da4ea9180b8e7244702593904ad831a43cb64a38a379c851c730e3180ad79c2594a09a1e4504175cbce180215a1137058bce198a0988a179d75cca6e57cf386c983364b7e96cf3936e8e81299e7504d16d75d3ce428e17feaa79c2f642fb2222105ac905cab1e70d710faa8263291e708010fc4830c4146216310f18859dc16ee1601068097a12aee7641d2db98241c5902504cadb9d9074120e0b07350e85c1aa6e70af52fe9925cc5a6d7d73b7e9962cabae70af5144b5b5ce19e60bf3057985fcc2e361deb064982a4c61463d30a4b9c2674173a16d5358e85cd282e7080104ce82a642d322440a739c2be443060a8eab39cd52494e617573fd6969ce15ea0d96b539c7c9482c14a7384ce9becc2cba0d770f5f9b1ccb8e709ad05ff5b1ce12ca09732e488a9c42e360a9b1b7882bcc2fe6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8705c39159c2d8609f732cd82d142b5d4567857c92b3490f55967840087e241862163105a48580414920bf5067a9574c894e1ed70be6830b43b6e35233e33820542e2a280105b9918cc2d860c36be33c2594e4f2095b0f4382e1c104e413334d387fac10360c1b057987bcc2be616eb0b1585fac199663a70f0a8eaac90f60c37049b835142c6e3d090b51891bae74f099d05ce91052c74f0d9d2cd3828f417067bf9061e827647cba1795045e9e69e1546377eacd3c9eb4133969a784ce904cc3fd6081b060d82bcc3de615f30b758346c2c1617ab04758332c2fb227ad04ce8214c3ffe0b9d05c191bd42e7a1f3d064887c4c18ea176d05298578a894f2c4f35935e29e19e60bf3057985fcc3fd61deb38235829e1a2a28010b338259c1ace0c5b04ad87d6cc3b9672785848222c15160cf51a935ac9eba4e4327049d8316c2cce7526a193d966caa3a5c1cae93c7aec3eb60d673a93ca004cb355527ba43829cc102a0d150b8a8a00411e60b730b338259c1ace0c5b04ad87d6c127609870f138796c3d760cf535135689e11523406b513c2594133a08533be38588c3c460d5306bb82f3c127e0bff0b8985c6c15e6098b2ef5981ac3d7e4ba3316382fd45d160b0f0f3789e4416f25186bbe3c20043f1255c70618828c42c621e3105a48775c156e0a770b0083404149258e52ef592e8c136d55c784ce8214c11062fe122639471cbbd64ad52b235471e9d8e5deb04a782fd48c666ec78b6185a3a9d8f6ac725d19082c2b7e504d06078bc9c888d6ac7a16387824bbd670c73163c2fd4afa542c7aa63977ac181e0bf5231985b0c13ed54c7aef58bc9cfe6544c7854f977ac133e0bf5231988fd2e18f094f06078e7bc2c3d40c7a4239fd1e12ca566d25a385794740a169b05cd82bcc2fe6090b0bc59888a968f085328238ed24c68f098b0bc59f65415e617f30ff582e6c570d554798a08360cddc945478579857cc2dd60c1b38235251e19e609f305f98e0dc15e615f30bf987fac13361deb36695591e18020d9d05e1826541b2a08dd0f6e998cc2dbd52478b7887e943d0942478b928b092f88f099b0af995bd2d88f0c010fa08b60413e209a10f425111edae6240323439914cf7a54847ab368fc72e08f23cb04ce5411e10a6566d3dc382bcc12161feb31118308c2f167d950fc18af42f70f098b0b4d90a1ad70f084905928225418ca17a50fe4857e412e21704b6c3c209c10ce4a78bac3c2c1c2b8e37a10b4e8212418a652a31870821cc580551878b8d8326c15360af30ef985fcc19e60acb2d6955a1e76926222b343c33d4acd94687844587a2c4f660af30bf982a6c15263ab3183150a1e10a6622328d68f7d2d90f09630b3197dd2e90f0c0104b283674bbd67cfb0ba082c643e321dd7042787b3c179e0c4104a782fd4b20e1f852383859142ded470784b2878243fc21e450422820bc171e098f19378b91caa0e17e5060a9efecbdf55507aa9c8eaac73923e29180b5641e12ca1f79279985bdc3fc274073d0385a3c8da60965066287d14105e098f04b98d22af40f15b9250382d14171d4a079ce48c05c500e62078424895cc624608690be85b01e15e61feb20995d01e2fca0c150f0a82be42df2168f06479dbecb7f641331d0285a6c133622050579857cc3e960a2b04f9820acabf57bfb8b789bbeab7f71feb040d8306c15e61ef30af9833cc3f9616eb0b158332c4b1a55fb840082594171e3c73377d85bc4bdf60c9904128e28c2ff20d593cb457bee725a098eb77dc2e247a921e84bb7dc2594105e097320998306c2be6089b06498338c171e09853a468201af9f71f8937bd82d24156e0a7706bb826dc17ea60fb0f6b87f84d55a08f71f6e9fdeac1f709650b229fdee12ca1f7924795bdee1802096506ce9846c94f6099506ca82a7c187e1781256a85b7c9af6080f0b22825943ef24f32a6bdc21243fc20cb51b2c8261c1b0e0b870bc3878542df20c5b0b2d8256c16b608bb0b3385b6c3fb615c71bd085cec2d3a178905548ae1294f74cbb0fc287854ed760bf538dd8d524f776725b1be78eaac12b61e5b0f4382e1c47ea487b86008314c4af65e330f4e85a743e8208ed05aa8d9242ba63e5d0ff6858d2f77745bb04b287de4c7754bbb84b287e0c144a2e1eb1ddc33d4aba66dbb27e98f61adb7755bb0efb835142bed55bb85a287d1416dd45bb84b287de4e66559bb8f4e9a6ee2d3a08ed12d45c6ee12ca099d0429825cc11066a3b046f93aee2e8a1feebb5dc2594133e0abf295d825cc13ca15bf06629bccc181d52bb84b287de4f97542bb8ba28587af977733306079b2ee168a161ea65dc2594cd361f7933ad958ec14c2763b04cf82afcf276086f057c9a8ecfe660c0f28269996c11ea41332b3687fac18360af30af985bac19960bd90bec97d6c85fa0b2eae9dc5bac13d60af30af98222c3e960b8b3de95e4eee2760cf5349dd04cc4a427fdab89dce8142d36099b0579857cc3e9609f3271dc27ac4b19763b85fa932e2ac774a3b2d1d8267cd4ba77fcad1dcd524d4770cf53151528eef7b60af91aa4940eac477773905619f0ee12ca0cf304f982fcc515a0af30af985fcc1aca0bb90ee58266c3bd6286ca81dc8fd4cfb616c32f4d5ff6e3fd60c1b0579857cc2dd60ccb12c659f6e3c12529b3c5a5ef6eeffa099f055f9cccc181e4ea938f9823d482661feb057987b2c2dd616c304ce821bc107264db05a187d0c1aba76db29d48e91c3f8a095b29e69ac2c165d76db842487f2411760cbb055d87aec18b6165b04ad87d6c12761ec7067d82b1c1ace0b892bd489cf47f3d64db84248bd3c9432093b062d822ec17761fc9063282544103a400aafadd1bd4e5196f5b842487f2410520cc32f3a59d6e12ca565b04cf82afc2b7e097321ad5cd6e10021ec10660831d286b7615b047a8900cfe6655d3060782a4cd2b60a612e499656e15f278b4b4adc26742fb20bd90b9e93b32c2b7733306079f8cc3e7e3523393c941349839565b85fa9296accb71e5b04ad94a8c61c20a651b015296ea4b6) (ReplayFast.packedGroup 6 0xc3cac67c7ffc141a1e2ca467d829cb92570cf8fff8783c13ee160f060782fd47fd65c9723695dd3e2d9a7e33217996d3cf69f15ad186556d3e3ffe0cbf0f9682efae69f1fff05e182efc14de791d17a79286412760b3b062d8256c117608470bfa88cf2d29f0849062987ffc14da166d0b3f822fc17ea089cb727c2bd4136d4e4f840087e24c91e0c310b1882d2414ee0d770b0083404149209b7322782bd4a89e2d0d05709413ce371544f85a89a13ac89f08f33053823dc145a1ed6b427dbe3c3dae7e8f2827db454198a1f45047b9ce9c2c6d6f8f84b287ffc145a082d047b9fa3c8dea3c9d0feb9a95c82660b83042a8239410361ef30b05858ac2f5608eb06489b39418ea163704b685db4118a0b250ee99ea5ccef17e8f8fa193a3abd1f088b1a9382a2a9d1f099d042983574d86e16eb04f585f6415e615f30f25828ac3fd6099b06119471417a6083304219523e79e61798b247c7e2410a67177390785b143d8a0a5f06af859241292099f05a89443ade1f0c5334c482f642fb2258d0bb787fbc12b208990ed785e945102095b055d8259c95ca0b89049d834ec18b6165b0bfd877ec2f0a17e30ae9829c4d4e5510fbd0782bcc2dd6760f0ef99b83e14360af538235d83e12ca1fff0b25822ac6e917a0f84b287ffc14960b2b1ba45c83ecbee0b0f30539903a841f3a9d067982bcc2e365c9105ff96bac8315640fa40d9103eb5d64ea924079936cd915480f85a185b0c3cde4ff704ad825ecbfef6b0b061c9a1529fef0c010f2d82cecb83a3a4705c485e2411760cbb0f5d831c418b6165b0fad87d043d8e0cfb05638359c89ed65f7adbb8d52493ed79f7bfed92c5ab3ef6cf70b618fab293ef0af538fbc999c68ce3a9d20fbc5b0cfdef099d209987fac18360af30af982d2c2dd60ccb05ec9abdea46e1f5906ae87b5410aa0d34a17bc29c41ac66b150bc45b3de133a08532fad91bd4b29a514ca27bd5ea44e7978f7b11b82672b1ef0af5347bcd19c91ef3a9d387bc214c82661feb060d82bcc2be60d1b066582f64a46e377f05298578cb8295b77855f8303cc14e7377bebb82c4cd976595b28365f5de3ffe15bf066285b0c10de0af938f9823d481e20a0d05965a5de1b2209d0a4bbc23d4d2757177a21b9b9dcee720ae1055f8267ccd0d6e77a83b959da9cef08df05168267aacef5877055f8267c2b7e0cf5353bd59b4aba641330ff58206c18360af30f79857cc169616eb068d8252c2f560ccb2b0b561de145a15ff046f9c1de15ea5136a83bc2c4c11e64eb7052f8267c179a0b9f24db823d447ea78a7057c97adc2c5e4ebb3cdb8256c160e55b736ba85dbc164a08950bd287fbaab6f0c2304c182d0cd5ad79b7843387fbcd36f17a531c5526de6a4616f52f5b858bc593a2b2311fa57ade18865f5b061153ade19ea7137055f98cdca3a65337237a82cbc856e0ccb0af98306c826542b78400826742fb20bd914a4822641a7a09990b0f87a041846548d05778356419421feb060d82c9410de0af30af9833e42f4a098b0545886244f220b090f988358c11095337bb1b82672c66f099d05ce826742cfa0bd90fa58332c15e615f304c585bac18362791199e9afd2e26f3549289bd03342fb20bd904ce948dca3a666373b1bc3574d80e16eab31bc2004133a0d3d0f9e83664669a6f62b91bc7cf41a6952378b3e82672c46f0cf312f682bcc2cfa2a48b61bc26743e960af30b758d5241ab9443784ce8214c2c460d2304a98354c2f3a1f9d0f2987afc145a082d057082f3417fe087f047982bd4b5d66f5705579575c15e61feb061185b0c13060b430f3798b2c83ad55d785a598b2cd91615b93e6b857cc18360c2304c182d0c83af6ad704ad8219cb5ae171ea76bc5ac4180976d786ce8358c164a2ba10f5e96e52b5af17a520065ab5e157609670fb382b9c8aa679ad23ca5f35e1a960ccb0bec82f6412b27f570bcc877e42e3e17a506098b30c12b60b4305739e6b455857f578400828043eb16f578fc487ffca29a0c4333468308c3fd6081b060d82bcc3de615f304c5833ac3e160a8b066589e442fda17d9062485ea41532316cacabd3a5c82ae0bff047982fd4e91a4b96a0abc267410a60883312b8237c11e64656ab2bc35ac8a8e0b6aa32bc2fd447ea0af92c4b5a95e10021f890618828c4ce4d6257ba2b85c54500208f305fa92b34d5b1745784b287de417ea5856a22bc2c94f0af25613a695615edb2e1e152dcb823dc19ea3467209987fac18360af30af985bac1996679796c39dce4fb2e548cadcbcdf3c12b64b978f2d82e1c104e4884b1cbddce416de7d978bec92d9c17b16d97867a959b4e23608f732cd87c3cee72499724f38df3a932f0af90b7c835bccda61eaea0cbd04cc2d865f5b1f565ba5e3b823948a74bcbf84b92d769798318d0f2ad2f6347042959a5e1aaa0b5525295ea5e12b6206ead4bc7e2412ca085306b2826942b4a1f49335182d4ab92f354905a89025c17ea16c30f378b4b47fd65897a5668df3c12b61e5b0f4382e1c90f54097acb39005c1a2a171514008599c12ce0c5b04ad824ec3cb60cf5318b52c5e18460b830fc18a7c2c62f3fcb3c539345c17ea4acd11fa5345e82661feb040d8306c15e61ef30af982d2c2dd60d1b04a585eac199656170b6182fd4959a62c704fb5585e100208530be69dce42d865f5b05ec85f6496ce377f052987e0cc82e0a010bac85e642bc65a14b20bc200410a61e810fac85f042b823c4f063a85f4c3e254017867a82fd4a7cd5fe78400826741aba16991c5187c843eb147e78424823b42ec60c9d04428207473e153e7a9b385f342d8679e70ed782e7ce4f235232af3c256c3d0e0b8722b35e79e68ce7739393c9279e12b61e5b2099952cc3fd6081b060d8286cb8b65f5b057987bcc2be61df31f5685bac3c560ccb04558df3c75563e6905ec85f6412b61e8705c392d9c109209650629921ec185e15af04d783514164a08950f52821943f4a1de50ae98774c11da0d250f4e820a471c14b678400912e413395367b93c8256c3cb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x867062d8256c117615c7276f87f22bfff096506ce8314c14460b230b9187c8c11461f5705bb8773c16be1e3f0f7f87d742dba1f53233f826fcbefe4aff3cff835e4aafd79ff84b29cdfc630217ff04ad825cc18060b3b2ef5828b42e1e0b890fc287d1417de1f79057a8d19cdaea5e98a57fc30041a2a1715047985ffc18065deb0516877342e1e0c7f05c48c7bcf23a093b040e85f443fa20c5b05a38c72417420cccafbfdb5fce6fe17ff0601977ac145a1dcd0b87831fc3be21f1ea5bfcbd3c9431737f85e1823cc6302095b06938219cc8656d7f84b2835e42e2a557f8f0a82be42df2096f0b578580c82fe170f0b2282bd4cda5417f84b299dbce9e609730f2295dbc4a42667f9d4e9b3da8cff08490f1a9887c2e1e51df33df8261c170e0c5b04ad8276c11761fdb0ae3961fcaabe1fc90b8a88572b0ff0c01042482324df7e15a13979857442e2a1ea90f4e5befe639215d10fe882be41aa167bf8424974fced7e08c932df926fc2fca1e15057c9b6fcfb7f0c5b0f6393b7adb7f0a3b053d85fece1660c08b2dfc30043f427edf0f5a906fc937f318114038256c1a8e649ea0dfc2f0c3c2a0d93068197b7c1a4d76bf842482f0ccfbe54bf0434829a42d3a15c70ee38256c16b60d270433820ec2fa21e1506c98340aa97f0c01042487f2411760cbb055d8316c2cb6095b056d82f6c3d8e163b0f2d85a743d3a533f04c087e842b4272f3065a857442df241dea99fc300414121f4106a68d922ba7f084905e185c5411e6763f062d82f6c3c8e1e270be887f4410d26e3f0fe482aec12b61e5b2cf75b8fe109208a9324f5d8fe18020849042d822ecb07e1fc92e1f87d0463921fd10bed8596c128e525eae1fc300417861fa1397987ad43fb6095b06938340ab07f0849043485f443fb6095b069397f7c17e21f1eafefc300417861f41068182d54136967df860082124136a1eb50fd09d77c18b61ec70b4e829a41a9a1fc90504883c4197575df86008212410b608bb054387d043f924f9f0b108c782a3bf76df057c9697a83bf1e7506c85fb7e10ce5edf84ad8571c9dbf0ced0f4e5db7ea5be0a5b0f2d8596c12b61ffb18c0820541a2a46eea96fd097c102a0d1504799397caabe70df392f82f0c2fa21fd132d99a7bc18b61e2706815c37e1802098125af82f6c2fb60c5b0b2d82a1c168e094705aa87a34191a4a1f068e8233296bf0c010fe88588418421e8d0f238316c150e0b47398f8c722aabf0c0104c38361c170e0c5b0b2d8256c128e1fdb0be887f44cb661621061087a329cbf0c01352f87d04e4be17d10f289697e2d86096eb52fc2a443fa2725fab7782f6aa4bf0b5506768323284bf096518c08256c18761e8705c38351c3e8e0d2704339ea7cc50646f304b982514ce3e499f29cf8a01cc93d6f9f8fea878729f3f084905ed820ec18b60b5b045d8771c3f92169d040e96c7aa73f0bc322f78212417b6083b062d82d6c11761dc70fe485a74103a0c7f17f09f8ca933f0c01042485f3418fe08cd066687f54103a1f4105aa87a34500e0c2111205ea7e3f0a0bc3364f822ec18b60bdb0be887f44d3de571f06815b27ef23e0c5b2a8f9127cc93f0ced14135127e10921fc9398f820ec16b61dc70b4e8207418fe2fe1338f9fccc2f9a17ff2b8fc5d143e3d671f8efe8280c3d2617fead8fc3004130216351b245cc7e180208490be887f44cb6616690b2885884119a5cd2aa8fc2124500e691f0fe45e47e17b61ec717405a47e18026e1f0ee382d6c107617d10fe883084cb656e1f85e185a743d3a081d250f82dc4118a1f0d0681826d2943f0c0104c087884b9a5621fbe0f82d143e3d7c1fb0f785c5411e64bef2ff785e24f03e791d1f1e5e07e1092085b0f2d8316c12b60bdb055d85f44b44e1fd0aff7c212412760b3b062d8256c3fb617d10fe89cbcc10d231c8a5f7c2f0c1712093b059d85cec18b6095b05ad8216c3fb617870593917be2fa21fd12cf7c340cd3df0c0104da87ad42c4252d2b0f7d9dbc1b267aef05c48c05c127617e52b77c316c2ff646ef86c287c7af5df7f6f2577923bcb1dd4aef85e1824ec1676173b062d8256c16b60cc70ae385e1c164e169d06819bdbc3d6958ef860097fb4109148ef845d82aec18b6095b04c3959e2fedf085b169098b4adedf08490534835343c39576f857a826facedf084904338299c5c8e095b0fad8571c3e762386b1b7c30041092085b045d92d12dadf0d9d05e1831c416aa1789358a85cec16b617870593826d47cba0abd0681505be82660cf51fe59e29c3fd6081b050d95a5c81e20af30f79877cc10961fcb0b758346c2d361f0b0b1585eac2fd61f9b04559bebcb75e091531dd85b3480de4d2f0b07981be168a091ea037c7ffc3c1e5faf85a28347adf5f0b1523d799ebcee9e6d2eb3d7c2be418dd47af8fff82be414dd5baf84b287ffcea5e1de50fe297abcee9e4daf0bf4820643c1d4daf84248314cf15e166d0f368583c3b7e377f042987f4c3e260ce318f7877c4123d5eaf840087e2412ca099d04299f8cc19860b530fc1824943fa60c330fa487c4c17da1ee305c687ea41aba08510f4085954f9da0c74bc57c7ffcfa5e48cf053782efcf2a20d1f0bd2877c417120b3b04ad82c1c112a377f04298314c14a61dd30fe98574c3e26161313778578afa5f1fff0f079b4beaa4e4d2facab9393aea5f096506b482394ee9e492f21799a4be3b9a48f6a497c7ffce19e6e2f0b3f822fcd29e0bf5230e5b8be3ffe48cf065f829bcd45e0c9305499e69c729d6a2f84008214c3ffe58cf06c68273478e60d1f0bd28330c16a61dd30fc19473c13e216f12fe79ba642d46323d05b6820143b8215b0afe7c21243ffe6e1904f787f2451020a710b928256c2f121dbb049d834ec18b6165b062385f1c639209470606856a487527696a2e7dba642d46323d0f4c82db42b620804a8e7c314c1712093b069d82cec18b6165b04ad879ec2ff60c470be38599c128e0c0d0ae99733c3b6609b3275497fdab99f099d06ce88fbc2f0a0a71066c90ea4f366) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176b2b2b82bcc3be61ee5067985bac15966f0ec730c2594173e0ad55530821142ede1fef6330c29c4781e17e3144085e25f842095b25b16a98738c20af30b85828ac2d561e1b069a85e5418aa08550ad887e8c100a42f70bb767186133a0cf30b759bc3c2d9617f30ed5b6003a8c3080104b2a1e85b74216010edb82b544cce0d350bca821559f424e4f0f3983394740a169b04cd82bcc2be61e4b0fa5828ac3c3609eb0bec87e8ca4fa548ee7d0c2594108a6e190b1b824dc95ca0a7106b19ac54171187a18fff83635774340f1049676e8612ca099d0fffb1a843dca3a053c7b85a6c3d36099b057987bcc2be61f4b0b55835ac2e9609eb0bec82f644b1a092d291b87d641aba09d5391b796861092093b069d82cec3e760c5b0b2d8256c3eb608bb062385f1c2cce08e70b6d8299c3f920c0d211c94ea55d420c7131b7996cc71066976d750c367418a6f5c132d4830f4a0a615d30ef1824747aa9c6a18fff903c44cce092d056a89e9c1a69eaa184b2b0a8414ee15ff04b98300caa4e92a184b287914c91da2a184b99923b8543096504298580d1702552706a9835dc17fe1e456bc0632861002099d050c858642f1e0acf0ae7b128610a616030eec87d2c19960af30af985a6c18363a052b567c28614c293217790be1045001e0a184ce8214c2c46099d04298348c3bde668d05577bc8776420c5328268216c3cb63523062d8256c15a209bb055d8259dc70215d2dd90c7fb4a09a0a5b0f2d8d48c2cb6095b066885eec5442a220c990eb484159e15cf06a7b748411e60cc55c90774863f9e0c030ee6950cb5a43d521068a833159442a52155e0754870a42f2217c90a948617feaf814210614879442f9218479ae4862b6ad921a826877843dc2085b052d8796c1ab6175b062d8596c12b60b5b0fad824ec110e1e470f638789c2f4e17bb0b3d833ec3ff60aa70ed38339c1576097b04b39c9e413f616470613833443da20c0d65e0728862bfecf8142107c887c44208f305b987dcd9881e2218adabe08344430849055d8571d2701fc218629824ec1a760b3b062d8596c12b60c470b338251ce4f20c0d0ae98247414c6168cc210c300caa4df821a826877843dc2085b052d8796c1ab6175b062d8596c12b60b5b0fad824ec110e1e470f638789c2f4e17bb0b3d833ec3ff60aa70ed38339c1576097b04b39c9e413f616470613833443da20c0d65e0aaf062c068b80e5e0c21241b3a0c534ae085a25eb820c3d066a9a185de8247ed0546943d4cb4215d3048e85e4c18d23ee0fae0c36743cc664710f466570610920d9d05e198bcc3f621fc960e083274a0a64d530f348c89c183a0a63051c8770cd0c20c8d0b5ea9303838308ed048e8ea7c17ca0968ef60c367418a61f03054187a0c2cee16cf0b2f827fc2eba0add0469a8904162608f30662ae9043f7e15b567a09413410b60a5b0f2d8356c18b6165b04ad82d6c127608870f2387b1c3c4e17a70b3d833ec3ff61da7055d827ec2c8e0c0d5260c212417861de10f7082c0c19aa17930fc98344c1ac609f977a098bcc3f62088d0fe4832743d3a1fa52923859a43da21e790f6c7bd0610921689774073d06924616032b36b650419dadd414da08316c11767e2304adad905b6830af9764066d0618020849049d85e9c171217890638822343e820d9304f882bc41a261fc95bc08769bba830849042d8296c3cb60c5b0b2d8256c127617a70ed382aec171217890fe4822342de23386eca0c3275e282085b3c708316cf7527150f8a0c999c15aad6416f208316c12760b89200e9eea520820cbaef20c212411760cc73f118787412b608c95b20da155d901d64184ce82be42df2166f06578ea746a1ad800dd20c36342c061fff3f6e824b41ad60b6b0579857cc2d360c1b7120ce814bd31a24184b2877fd048309730601af106fdba566d0ee6825943c8a48f6e620fd105688260a6fa20f110568831e5f0baf85e7c19be0c0377c07110618a615d37c20d0f3412cdb841864a85a5c149e1e9f0eef828fc13be173f060187734aa4d90418b2d82b1c3c39a0418b0185b7b80830d9d06298320c2d0616bf04fa958cbdf031dcd3eb96be06c2320bfee7c0df8642bfd8f818f2b85d5cff59b7818b2d832ebaf030973390765e061002099d054a85a54193e1fdf2bb182b7bb70308490b4487ec444921f4ce5c0cf53c10918b8185a8977ad1a020a6176c064e0642920c9cf1c0c212418a61753047692d8c103a1fc905529a643db03084904b2ada043f0a1e4517938227c51f6082f046f9413410b61e5b06ad8316c12b60b5b049d8791c15761647057a8999c81e2ce81053f8303415aa0a71069a826242f2aee818b78885241519ce818fff83635ed030a0d04966da0612cafa81046f953a412e61df30af59b83bf503096506ce8314d59020bdd064182a0c3d0616770687877fca09a09735140c796c12b616f55480832bc2df2681d7640c5b0c2cddac81840087e2412caeb010618858c43bae0d01047b87b5c12e61dcd2826876dc10b61e5b1a918316c12b608f50f6882b4419a20b7b04bd904cc3fd60c1b0579857cc2dd6169b066585f6411322c4f5d80856e47f820a390b4c9ce9c3fae48330b1b6ec06186e258f0ee994713d603099d56808e8142d361e9b04cd82bcc3de615f30fa585aac2e9609f304f582f644b1a0af5357b6b40615eacd019333907db1a03096564808775c109e082f04b9877343c8a58f6c280ce724602e3aab1f3487ec442d66206d480d251cccfdc90184b2a5005bc0281010b3b8597c3bfe09730ee6963db020309652727825cc5b0dde01d500ab80415eaa200d700c25942cee165f0687877fc12e61dcd0fdf8bd3c94320b3b0b7a959b412b63a9d2cfb8c60354030965047aa88042cee165f0eff825cc3b9a68f6d100c25949c9e0973047b87c3c11be506d1d028d19c15f216f91d4e835bc440a1eaeca00c25943f0a1e451793877fca0dab801857c9ab63b0030d354c00c21544f59e80185169082b50030abb0ae38259ce065f00184248364c2f4e) (ReplayFast.packedGroup 6 0x1e950fef858fc3c020b0154e870cc6aa4e354904b28367418a6cc31267982c3c15c216455918b84c42ea60be30ff68327544420ced0b32b24c4187a0c0135d9826051261c931c8989ce6312630d9d05ae828d4159a91318ff885c7bc263084906ce8314c2ba64b630476820748aa61fc90699b58c43b7a164323f3b8283ac630bc306a185be43d2208950ad4879c412e21e59055c9932c1471aa318600832342d1a361176686c8c618a6e4310fb6983b4193ae0a10ff69154cb1e615d306998290c2cb247e6e618fd0c5186334671d4e7d0c618a684312c7aa60c4bae9e431862987db414c631fcc218c314d906215d305f1a60c63fdaa2210b328ed6390630965062987ffc2ea6a0310b22903c5ed01a031bc7b820041092099d43e887f2454160983206682f642fb2523753e8835745292fd910f4069f462dd6303704f561f46103a4b62fde8c3004109209650498834c43e6e16b70f3b85ddc2b6e62f304eb82b8547a316453c7ba0f46819a2667289bb774617b23a0576e8d48ddb5a1add18424ae7442b9295d106c98304c1a6d95d185318314c2ba6b6d10b61828dbf3a3d31106cb6e74713a2d9d1b20ea674615f216c305d76a746c32615e560c8627461b3a0c537f688574c96c60a6322a99354c197afad0ff68c367417c61fed0bc98364d44420abd0b328fb8505a1b6d186ce82f8cf35a179306c982df4157a82d0fd68c7e4cd0c282d0ed68c5a6c3d36099b057987bcc2be61f4b0ba5827ac2fb20bd91cc6a0a443eb182d186ce82f0c187a31730581673463e86bb90f668c788419a9acd1860082f8c3fda174d046687e84146994d18f2d82cec3df6080706a387d1c104e086717f0a2343d1a3084904dc900cc13a188d1f068877f42f260c133c9c643462c061ebef068e3e0572a20a6143a88367c15be1ebf055f8267c2b6e55270fff99a6cc91e566d1d029dce42d3638ad069661d461002096504cebf544152a16950f4a85adc193e169f0fef858fc3c020b0106709864c2bca5592fea8cd5259aa217770baf82b85fd220b0ee6a8cea7415c2a5511a3382b1417eeee910ff76954618020849049885e2413adb9518600821241b3ae1510498834c42e62f151b5babd704187a1fe37588785470322084904b28314d4ca20ac505e285f142d3e1e5f0baf85fdc2c8a40cd05ec8256459ca081ed328c200412ca099d1aa4b8944152a16950f4a8327c2c7e1e010580a5e04c3261e7323c97894610020c0104b29549d48a21ee50b228303c3bee0bf705878d19c839608092e36903c4e72a7c94d228e7e443d7e0b0f7c28c5c7c18020c5320068304c8396080905f2821941b261f4105318358c789215d37050833b43d221e7123f967e4610020c016ec89072c10121f410460af644f1ee1e81206685f6417b2222155c86ee46133a0b2f2f5b85a64d9e5ab91c5c89a6dc10dd8b91c1c882bcc2d561feb4148827ac2be6099b712060e462dd6fd919333a0a437b2369b711fa776477322161f0ff7877dcf1ee51371d029add4edae169b04cd82bcc2be61f4b04f598e5b73231fef0b0f828bcd9ee3a050b4d8266c15e615f30fa5827ac2fb27b7d05ec706468f266192c0c8d41349431fe91f74885c7b7d230d9d0ff187df42e99ee918ef89072b5d2308490b338359c18b61f5b0f6387aec6491e6918501879158d234e972a9361a4611e660d2fd48c5a64153258b8ed48c20646a464ba2f548dc9e412b61e5b05c38209c97464884e948d655caa4d929184b285bac5f061eeae148c300dd00182918400826742d421759069a87cf41ab9ac91842487f24d7da0c651dac91e53a923c491047a85bd4c43e09bee248c25943ef20849604885ffc11e60d930bd38299c18b61f5b0f9d82e247c5e636f04648bc7b8123096504b98280c3c8a566d2fff82fd4137e692f276e63c46109216e90af487f23ae230c0104da87ad43c42350ee388c21242de209f10fe482aec12b63f9ef588c7df41999ab11bca892444ff2a74f4f988c28352622d3118b01a3e032623084904b28314d64220ac50ee282f142f8a17370fc78797c12be175f4a88a090419bdd5118f229a3db2a2308f30662bf84414c2160304b29413410b60c5b0afd8241c112a0af90b7c82ebc3c5e350d3569821143ede0a713a197f84612ca1603470887dbc108a566d1d4ead8431c230a7106b1889fb6c23099d66808e8142d36099b0579857cc103e1f4b04f582f64d31252370fb783574147a6724d908f7b05e14260a779b08580c1002099d0429b4f8520221f850fa2aa04585420a19048c85e3c2b9e1fcf3cde87a3c3e9608cb057987bcc2d36162b191e8c2f35023096504ce8297414ee15ff51509549b2023506d4df082594133a08535bf0879742c460d2306a9835dc17fe09730f229083b6fc3c2a1040082594133a0a190b0c878642f1e1fcf0f22939cb37c3096504ce8297414ee15ff2a93825cd2541d3e18589833149246354904b2bbb842f1e15cf2ddebe785ebc208450f47b19841b1df5e1bcde87d2c19960af30af985a6c18363a051b077e7863ffe0d8d3ca892dfc125a093b069d82cec1ad60b6b062d8596c12b60af30af9822ec2ece169b060d8e815c6c1eee1aa93b1d8410021f8904ceb0b841862163105a4858041a020a4943d0bab84da2a76ad27277ab8612ca0d9d0422b3e842c6e0937053899c942f1216bd46b070b863f12096506ce8214c3ffe0bc31d4e8238419e609f305f982bcc2be617f30b85828ac1ad61feb0f0d8266c3bd6092d06c6b9d849c9e1e7306728e814138a16490ad8b5d842ede0a711e078358c2f126b150b9da35842d7a0b5b0bbe82c9c1605d761b67287e8ceb91e76184b287b94e08dc7618fff835dc753a0cf30579835ac125a0d8d2d7593aa4901df361c650baa8416260cc566b078d8618460b4304c19154c193a68955110823b417c642391b91735862c06c560c6b0c24ec3e760c5b0fad85f1c2cce0a67327a71586aa4e3549220787e2412ca08530fffb51842d8a09c5059b859242ca68e6106c6824b41ad6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf492fff623261b3a08f57dc4abd242fba1fdd05bb82d7cfae616cd6048b7d2614c209650f22b34035e93a5497ca4834545002171d058e8599c3cce096706b39549c18b6165b04ad87d6c3b9a1fcd049d8791c2e8e1e5b0f5dbf5250692b5490427ac84306931dd779387f52618020d9d04ca83654172a08dd5c2082a35b702d2f0daa4ec844169ecb812d799a3db4a930d9d0eee82f753291f949d4a48213c153e9949f988ba5262d9a7d72d4a4c3005a29217413eb985b351701d14984b2b3924156e5deb0ee6b544302931ebb65c07f9263d8e15c7062d8256c11760b3b65c0739262b5af310c724c26dc1b2e0c0f0b5f856dc129e16df04df8367c172e099f0ff4825943ef2e2490b8abde242d9a7377282687b44b235e249867aa51241a2a28010b338259c1ace0c5b04ad87d6c12761e5b0f5d941342b5a70c6ca24db2ec7dbaf7890b669724d6f120a612826925dcf1ee085b04378316cbd6e4133048382cbc3fd60c1b0579857cc2dd60ccb1a4082f642c3e4b6767c4c5e94597a0aeefbc4ded3caa4db789a83690f34eb0d97899400be104c14da7898b6687f352621878985169c38bf713c8f106cb6ee2610021f890fff87ac4196216b127f6858b43e921e8105f6821443f51a389855d82c1c12ce8f1121f96f626bbd616cd5644676262cce096706b38316c12b61f5b049d8796c3d76e088f2c4c304c3be2f188e2c4c367418261df178c4941341712ab11049d896bc11fa64a4f8c4c367410b60a5b1b578316c2cb60b5d049d85e9c3ff6fad104c48781492c1ae8984b28214c3bca15a505a98210c48da3fc0f344cc4844f22c68984b28214cffb6a6f1061182b0c1186b28918a0820ccd86e2308d944c214c16a67c4714f878a262cce096706b38316c12b61f5b049d8796c3d76f088d644c5bd4b8da566d62849f7cdfe121f1533298599c12ce0d67062d8256c3eb6093b0f2d87aedc112b0897844d4134b559b0898fff8783d21132d9120fb7822612ca1fff50f89413583e1ff0984b287ffd4612a90905df82f343c1e9d0904228347c13de0d630538bcc24a09a085b06ad8316c16b61e470bd38591df5a20c0d7ae07cc261b3a17893392a35842d7a6b14d184c36348266081b0f7987e6dda129d09b29e907dbda1309650fb28c0343ffe092d329e9f2552a13575d05c197b746efdc50984ce8214c1ad6546d05b5764263ffe16f95480822bb52131fff065f82efc2fd25deb05e68783b22132b0f279c784263ffe96090b7f704263ffeedf10b7faf8263e2a6d5304ad82aecdbe5ae098f7a9031b9c13e9f15af8638261b3a4f393329982e4685d96098fffa37c43c1eba094304c2be5f41316c305376e82777e2099d06ce833d4826634670ff58206c18360af30f79857cc2dd617ab047585fac80de49113c8e85f443fa294095c0485f54187a0a3d13d665026130e1787062d82d6c1176173b26796e02610020c0104ce8367410a61fff2ce9832d42f2a16bd0b10830f43e82087d06909cbcc3ca20d5d0f4082e2414de0b832b7a83664e6b6093b0506822f42fa6176d062d820a4cb65bbf1842d8316c1276406f05c49e07c2f118bf18ff58206c18360af30f79857cc169616eb41f8c346c129617ab0665a77c6ac2e7332f6f8c7ffc2fd21e0f46f8c33d4d4ee7332daf8c5f34a30e468736b982a4c19266e430b7187b8c3e960af318317a7c64f2217cd04c582bcc2e360a93064985b8c3dc62c22d0f8c59143c1dc1f18600821243ffe8f1105c4bdbc42f11eef18af9827ccee71cef18bf18204cc6a5f6f19e378347b6de30c0106c2826142f421ed8d378c2cac98b61f2ac378c5734b671faf18fb6b010375e30a030eff76bc610b63ff705c485e24fede17153c0f7cbc6113a1f150f8e74bc63ee62801058e8599c18b6093b0f2387a9c2f120c8d05388238b59e30cf530c9733c6168a0c1ec678f53c43f5a0aad0f9f753c6181e08ad0507793c63c8a3502d278c259415ee09451f617e3c6109217a5044a8d7f43f9209516878723c71f020c03056b7c3c63c123a115078743c6103a1ff160e08327341e38f812a93828b49cee08f70aff82ffddee3566d13338b6451ee32f277bb8d0335bba241f6ebb8c20043f1209650589ac9c4150208310618858c41a920b490b9b829dc1aee16010524826dc3ef216032a93b35c43d8e15c7062d8256c10b608bb059dae5c39ae3096554b88599c12ce0d67062d8256c3eb6093b0f2d87aed72e34cf30f6b8b435d2e3164548b86a5c612cac17104adbc9c42c8a0ae148b8d9de4d4ae15e53f47705c612ca0abb045387d9de4e216450570820b412ca0b510efa9a95c2bca4133040d9fa3c3de60a3d237a82e0c10aa160b0bd5823ac5e2e211d22327c9c7e6221ed6d938e534412b60abb0edd87eec12f61f7b05838571c114e09670fb382b9d5ba217a70fd38299c18b6165b0fad8216c2df617fb054382d1c2f8e0c7b0efd8321c128e1f3b6ad8a41c42c0615b6c838c2595f3a2b5b14868bd6c43bea4cf30b0182b7c157e0c0f1d46859142dd609eb0ef582bcc2be617f30445835ac17160bf313c89dce4b2b60c010fff828342c5a0c892fa985dc415dee5b105f187fb4193aa22105668599583820ba139cc828d31b630d6335c37d6c62c06099edad8c580c1b3dd5b1c7c0b6745a361e5b184248314c2ba64b63047687c94103a1fc904b8830048fda15a933488588419a9d1b184b287ffc3ef2fbd1675882b7c3d7e0abf04cf9549c141a40f10b1673ac63f1208534d9885b14138a0c9f052f8357d75620ae1267982fdb756315b506008212412ca0c53267982fdc2c8ac0b10ae992d8c14c608ed040e9154c3f920d33551887934129ac4b1334887fbc3ce209710fa0827e4170a08d911fa712c618020d9d05e1830f41a86087d0f48856a43e621e7104b887d042ede0d212f5093ea42fb1c0b186008367418a6175305f187fb4193aa221067685994d7660c7304c0b1cc4187a1ec311fa71cc61b3a0b5d051a82b343fe21feecd98c200412ca099d619882a542d2a) (ReplayFast.packedGroup 6 0xd96dc4ce62647422f098cc4cc259411f29318d44cc20041502e1a904db7c26612cadf1970d4a3924128a1f79067a9e3dcaba68bf1209977c661002096504ce82a542d2a1e950f0082c0415be16f5289e87de4145a6e92c38cc2995c151fb198597830e517d21ea532ec7ac663c6ae519256a9d61c12b6b31985c38349cac8d93198f7a9ad4cfe8e378b0b75827ac3bd60af30af985fcc12160b8b05f995a1bea3317cd3fe982a23aa3309650b12bfaa3ca330bf525d18a5c4eb0d851984b28306417ce1dd704278593c3d9e0bcf0417b86a412e6094f17f08791414061fe1408ce37c42dedfe198600825941b3a98190ba08306417ce1dd704278593c3d9e0bcf06208337413ba082f70d4825cc129e1f7904b28791414065527790cc7ffc17860bf51be78256c3d0e0b8706938340c3d6a16350506836348266a8a9067a91ce47f961feb040d8306c81e20af30f79857cc3c5a0b4b41f8660661002dfe90b408293c3f9ee1a90f2782fd46f9e3aab04ad8796c3d0e0b87243d8a4f3bfd309657cf4a97a50fd2163f059f82b7c12e60c030fbcb1fa4a0da1ff6e3f4c5bd50f1187e984b2af7a412e6e1a906cb8bf847dba3a1148d462fa612ca08530b75827ac15e615f305958266c3bca1e25185e6f7a612ca0ad7047b857fc17fe08df0adf82bd43ef2abc10f048e845dee1a5e9864a85b7dc352173efcf4c78d5f9d2a1e96174a47a5e3d2b1e927498279be3d34e930f876c7a612ca097370f4647a69d261ff6f0f4f9a4412c9a1e98f04abba4d5b181e9a06682f63fdd30c0106ce877f46b3666970f5a6bba612ca09736b74bdba61406b6e9867aa3e03add30b516174b1ba4193e8ce8e374c200412ca099d467482a542d2a1e95065b87f7c2c7e1e01058085ebc16f24539067abd3a385d30c014e7483673f9d30c0106ceb53a539d3099506ca92b546cb1cce9d2748203b19d32f275a747d3a6ab266192da74c280d8d21d4e985fa8df3cccb655e6d274c26752ed20c5d0f67830fc3dfe0965274982afc15ea1f7967247c3a63deaae091d4685bac13d61deb0579857cc2fe6090b05c582fcccfa5ef69840085a05aed1cf698fd8abea31ed30d67287a7dda61276910946b075da71e521e4ecbb4c200416a2ab690b4083064149e1dcf27498793dd6d3e1a947946ada61002096504cea56a55ad20c95054a85a543d2a0a970b278780416024e93056f85bd5e351ad69867aba5a39ad30c0106ce82c4d32d20d19058c85c643e320c41066e827745a0e3e6b135d665a6b4725938f4b4f25a417ceb1a8e4b4c30041b3ae0690ba083464163217190eeb8310419ba09dd4a3482c4d3cd309650fbc8314c141a15b55e3482d3db4d20bf5332d8eaac58fe2f2b0ae98d1ac5675da6984a78580cacda3a9d1333aa2a415aa381d0bcaa89a485ee098ed134c2594108a698956d49fbdb78d31fff06c68bd3de8d2094f0b01aee84e90df46985fa8cb3d0a022b3aca34c2f0c105ee1a904a782fd46f9e39c904ad87a1c170e0d27068187ad4136a1f0d0f4ebf9242c69e0698ada8bf85b7524e9343d4b3ea49d521fb10efeabea71ac21788e7d4c28356422791d354a98474c9b6e5a105c4b1c442c3d87a99d08941b3f7531f41061082743b7530c0106ce826541b2a0b95055b85e05eb52e1a90b9fafaa413be0ad504ce8580cacda26675454bb6a6753ad800d6d4c92547409cda98ef88c03dab51f5a98b6f92b549af5d5a98ef88901b2b530d9d062985f743fba0b230b918228c3eae0b770f1f87d742dba1f536a487c6a63ef25692d8d4c5a5c9d26f9d0c8d4d393ce90de1a98f1aa8ca343531f890614828a418e9fea984488f8737d530c535ce4a5aa4f0aa15d305f187fb4c7da0b47062d8c5fb2d531e4704a38316c2cb608bb069db2e0375531e4704a38351c18b6165b04ad8599c3f4e4d5325b174aa62f1656970bf982e6c7409c2a9842485e9c10ce0c5b04ad822ec3cf608fb065396fb496c5f4a9862982f3413be63ed5c5487a74191a1ec705318afe371530c530476833b55d2215d2d454c5bac13d60af30af987fac13363a052099782a63f12a2210ed4825443e9209690658a7ca62ee20b08f794c2594188a501ce794c3635aee18f298400826743ffe0c19050c858642fce0bd7052785d3c119e0acf0ae78773c3f9e2fe1040c82bd526520ae1625064ca615ee086d798868ca61002096504ce87ffc162609730601b04a418320a190b0c8779c2fce0bd70bc78293c2e9e08cf05678573c3b9e081904b2ac4a415ee0945051682bd4c679b1298f048bf8415ea096553c4b93c382530965042987ffd44520a2304a98354c2eae08d706bb85ddc179e175f049f835fc13fe0cff791482c3c3fd25deb0b66abe052f12ef210fbcb0a83e453096504a2828b4d8e6e229840c9549b44531fff741487c0c3cae0d57053b879dc3d9e1e5f061f879fc3dfe1f7f7214b0a44121de42984b287fa4bbd616cd67c0a5e25de421f7949507a0a610921fff6148bf7254792d3c95014877253b920c76d014fbf2410ae5deb0ee682bd412ca1f7962647bf2612ca1fff4ee48295c2cae0ccf062f85f7cbbd617e90b66877343ef21e4555e4b2f2415ead908d5e4c7ffcbf5dcbc9857aadb242d8615b539a774f263ffe1e0f0b07a772347931fff0fcfa772410bdfdc98fff85edc10ee9dc9c72482065f3920c97045b8313c3d3e1f5f0bfbba52412ca1f79057abcc43f3932fe168e46e7262cce0d67062d87d6c12768148e4e4c212418a608ed06768e123a393eec904f387b5c2e1e15e705fb8343c13aee94972649549bdd93dac96164820c42dce1f3755646db2614c270f6eb64c314c12760b3b13a08316c12b61fed0b338a51bb59308110f738225d55930af55e2072b2617a28ac9862982f6c10760c5b05ad8599c3b8e59bae164e2325f192d4c9766482adc153e94c8f664e3324109e16f54ca46332729921dd73be9a6523a9930af547c065326bbd6e4c98ee682bd58993d51104b2613272f128b80fc64c36742fba1fdd05af82bd5d292)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcef050f8316c12b60b5b0b3382c1c2e760c670bc482e242f623e28c4fce60041339f1f9ab368ea75d9f20c534d7cb6de42f260c5b0fd38219c14ce08bb0b7d85fec2cce165b04ad87d6c128e0b070f9d9e1542ba60a1f77a08219470de62f2cd7cc287c12ca0c530bf1aeaa4f0aa15d30b338316c2f4e1f9306b1833bc108ab4591333aa2a544d1ecf984b2be3e43f5eb4590422833bc143e0d6305388f03c3d1a17e35d547e3e62b72cce8dc7cc77f511f2758704ad82e1c116aa040c47cc580c95a9f0f98600836752d720d19058c85c643e320be70eeb87b3c17020c41066e8277534f208f555bc82d3d36f2099d05fa8253d5152566d056a8999ddb51db7985e1a55e336f3160375bcc2fd4129dab7985fabc5e43fda0be352bc82e3c1786afb9043285fec3ff60807062d8596c12b609070f638799c3f7616a70573be3c440bd95798f1385e9c74fda579845d832ec18b6165b0f6385e9c2d0e1747064e8364c1a1aacd0f8bcc2e3c18260c5305e1877d53cf2179306c98298c2ba62a950b33679e618a617a70fd38219c18b6165b04ad85fec2cce0c8704a392d8c170a15d3066a82534f0a99a79bac38256c3cb60b3b05fd8201c3d0e0d2705d38219d8b721e09523c8253c18a60bc30b0182c0caa4e17930fc982f34169e7d750b339f6fd5d21a4798424825942c8adfb91d0285a6c13360af30af987d2c13e609eb1d469e16c2d1e0b8f0bd2a7ee43d0a0a6904349034bbf73b5b977dc67ee62f4a34e4f7dcc33d54f71afb98bf18219413098fb984b2823944f221f693cba8ea345719a7b98629a8ee43bfa17930fc985b0c2d1e2f2b2eba8599c8c660c5b0bd287b1c1a26b8a90f4e68ee7cbb278f70b4790334bd6ea8a93ecb8323c131e0b8f059285e947bd9b5b9bb9c82fcc2fe61deb1d4699a1b8b7316f744dc87f84aa723aab05c485e24500ecd693103626e6129e1603115482bd57d72b6b905308ea744a429e690b476fae610920965042282e3c131e52470fe485ec4848db6b9bc7bb5ae7c2b2cd00cb5ce3d6419eafcb8d35cc20043f12096504ce8214c3bca09a50ad296a5c3e920b530b1e8224416da33010f949ba5c18e9c2b986ce9b21c18a5fcb9bbfe8365c136e0abf7f9c87825c5121fff0506a12e43bfa55270596835ac925ac508c25ce35858172cf290efab648492460b890bc4b3da418e2636f062d85e9c3f264d532862702e6652e3dad28267fce612ca0c0f0b22a976414c28b390b338316c2f4e97390efeabb632e7378f75bac821bc819aa8a90bec9f65d39a2161f057785e94164a7ff2c59cde2d5f4721dfd1d4685bac13d60af30af98222c3b960b8b04e58266c4f223a05631c8256c15761fbb04bd82bec160e16c70ae385a9c15ce75876aec833456c7217a70fd38316c2cb616fb0efdb04e415de8db17d8c704e77c720b2f7f1cc3265d6b1be3984248314dc332ac910fe4b0aa417660c6570546d8e63f264d5306b192d8d0e320aeee31cc209c10ce95d8fd1cde3dda552279157ec8e814bd6e0b2f611c8256c160e1f673ac3907b54fa2b838e11cc219d08720ad12066aa2a42fb2b8393ecb822641a0e0aef0b2d82c941ac6177b04dc8b88457418439e81caa2a570738839060d857cc19967d9767c48587b10730c2305c187e0cd7e9d03984248241c3e0e3a43062d87d6c11760bc70f4e85a7419da5478d7ecc367418a6169b04cd82bcc2be6161f0fa5827ac2f4a17d905ec9edf496ce0b2f057782c94112a0907068382c1c3e0e0c5b0b2d8256c3eb608bb06238251c10ceb2d905e3b5764181a0d6315d0abd641b25d5d9e7949c0cb2bb31dfd327a79766f1eee688d2ece4b643bfa3a8d0b75827ac3bd60af30af985fcc11161dcb05c58272c13360bf313c88e814ee7216c30437820e5adb2095b0433abb662f261f9305318798c412a161eeb6cc7e2415761fbb04bd82bec160e16a737ad876a418ca32270fa4b82a4112ad519156e6cb66104e0867327a64b661b3a0c532a93959b4e2ee77391d02ad1642d36099b0b0f821bc15e615f30bd287d2c13d617d905ec9edf496ce0b2f057782c94112a277b3ff98241c1a0e0b0767948316c2cb6095b06238251c10ce0d6306068364c57421f9357acc5f8c2d7a4454c7acc78d415eae758dbaccc4844f22d459634479d677332de591aa4be7455ab21ed745ac8580d1861eb5984b28310c104a7334c5acc580d06b20a0f133382b541a6a099d5454a600306b3cf293ac38256c3df608070433b7e635ab308010fc48259415c289590618828c42c6216010680829242c0616452a939513c2bca3a052b5c82c2312b3160304b285915235278f770acce8142d360af30fa585aad7cb3edd105ec7796614c2ee58cf2cdff4cc465ee59fce8ac965ccb2090f0b019549c179ad7710bdf79966133a16032a93aa96551522667752c82b55b001ea59ebb88283b54b3096505e6b5dc43b6ea3d0d92cdd61c12b61e5b0f7d8201c148e0d4704138219c6a92ef990f6b8580dbf320c0d7c2c8283b68b379f76a2cce8142d36099b0579857cc3e964e3afc2cc999c68ce0ad51c0e820041802099d06ceaa2a410aa0c5506ae87a0410fa0d21061e87d041042f5c0efccdadd54f321df6f7ccc580cacdacf99840087e2412ca9b990618858c42c02e970d3ccc36741826589520e587fc52b32f000cdccc25942c8a83d0d5ccc5c5c109e0a9f3bfe8267c15eab99905fbbd6c4aa4e0bcd05cfb6664eb0e095b04339add43fde0d9d21468304cd0c29599847e8298c1ac62cc31e2482194e2a9b9998f04b3923b333d77105cf66667fc320a61428ca0664193e0a9f046fb86a5ca32099ef0ccc212411924bed51106066612caca99059f87f3c15ae08f70b9f857fc17fe1f79728c856fd8d3208f57878aaf038d33758704ad8796ca09a3a110b7a959b44cce8f70e54cc200412ca0973614c85a04149ee1a9728c8793b8533099d764c85974127ee1a9728c87afbd933099d6a4c83174187ee1a9728c82afba933eb1952f4aa2657132c499840082205c352) (ReplayFast.packedGroup 6 0xe3050b7b8263c182a1ed1470861196753abe58fc32e01943f0a1e15048ab219550cb174505c77219612ca082f04b9b86a41406094f2a93a04643fc2f218c032c25955b4a0a73040a858542e2a1f15047987dcc16e6280104178599dc3520c5b04a782b6c17b60b7b0b9387de41092096505e187914140615b504a185ae48c66168f76d285bdc3fc239c90fe8822a41b21eda5ae2d904cb5b4bf5a5040ca66953331f5a58589ae6941af295a5840cb8c13cb4b25211a868ea74d5a585a584b282094d4a5b9a5840ca69e5334b0af937637a69612b6d284d4d2c8eb46f41c9a5d35c8789453e1f1a58ba2834db634b0bf3138e959b3234b0c011e3782123434b0c010424824c41a6262f304eb77a970d4a08970f9b85e3c193e099f040c93aedad4bd9997ad8977ac179ab99905fb61a97ded2f9d1040082594133ae5250fc285b943dca1f65565282a542d2a1e950f4b832dc2d6e1fdf0b1f878041602081930c96b29612cacd255252820c43dce09b7040c85915e4e1a4a5e7928355c172ef8a584b287ffc2c8a16033005aa2a481e234671333904cc753a081b0f7987e6dbe4a0d8d3e4aa54241259df2584ce87e5c15aa98011c0e73c966a9209650b2282065ae4bcf296392856dcb2b6fcb8e392c580c180208493c53971b4753abd250498834c42e6209d705db98bcc15aa0d3b1c0e8596c2f2a09470f466f4975152b999752cbb49615aa89f91c0e7349612ca08d70bbb87afc10321645438279496133ab1250b2e8235c2eee1ebf040c98b2d9e52087f4868977ac179a8704d892c200412ca099d431282a542d2a1e950f4b832dc2d6e1fdf0f0082c0415be08196312833143fee0ae12bb1879ccbec5c625d4e8825930c4b354971128580da44a08310f73977ac1032f27105708883d54b1d225ab368ea75ad71e2258adb82e5c1032161f0ba29656dc609dc25ae8a8216b384bd0c5040985f8cb4a6093b0f9dad09618b61f5b0533b2a13c84b0c010424824c41a620d8904eb6e09614c2d8258600821243ffed6c50f0882444179217e70f4b8595c3f0216c9047982fd5bf8abfc58ff08579bbf8b09650429b8f143bfa4f390be38316c17b6081905e885be415f20c170b0b88815f18aa6f12a798e815578b1f4b046582bcc3de616eb05e58f8e55d11e3c5fee29add412b6081967627f71618a6c9c50be387f1c104e0c5b0b2d8256c130e1ec70bd385a1c12ce17930fc99354c14c61f1d0ae985c343bc61635045a727161032361d48e29b61c12b6cec4c8e2c36743cc60c3d67628256c4f9e50f50ef185bf4413e170d045a73b163fb60bd17b62c2be42d861616eb62c314c3ffeaac5047985dcc1ae60c5f0ae98259d358b095b0f2d92e8b558b08490629b2315b18a1e09746282f142f8a1ec925d1827841032085b052d8d0bc18b6165b0483858ec2cf61ffb320e82be4103e0813060987b647849f8c584b2857951f71d8c5f46287f842fede8c585fa820649971c8c58fff8317d6189f0c5cb428347b618ba0c525d1743163cb634655c4278316104e8484d062c7ffc3cb6095b04b39994d710a0d1ecfa2c33d48266473954548306c2be60ccb20cbb1d15ce8b1745046298e5b8e8b1fff69a287c543fca0a1536f99ffcc1576095b0413a4a14fb2e09eee9a2c300410921fff05e1856d4a9660cf5209991ce5515281e92066b1a24bd6e081b04ac85f64fb2e0a6f045787bcc1a3e089904f785e9412960b252df99e15ccca6177306b98599c3cce096706b38316c2cb6095b0fad82dec2e4e0cfb0ffd82a9c3cb61ebb4d2287f243d2209d174688794412861f41051e823042f319a45860082f0c12a2097904e88270c2d22644b18a66491612760b3b062d8256c2cce0b0721f96f1163ffe1e094cc2823d4ad2e566d2ae987f842fd24133545487fac10360c1b057987bcc2be60b4b049585a6c2f561f9b0665abe14198a79f72f5b9f65c14de47af04578347c13de17a5144082c957509af858fff85bfc80de791d0fc48212412ca08530fff9e7dcbd6e17d905ec9f65c14de47af20b7822bc1a3e089904f78359451020b2504ad82aec3b761f7b7cc287f2410521e910bd887d25d1a215a90ed28260c12da0b5305199905c2eb23062fcc2c214c3b521eb305d266617fd0a1fff2fd787ffc3fc20cf5239c9e7dcbd6e791d053791ebcab5a08aeff42c24551e220abb04ad8796cf572c108e742d994cdaa58e858fff832fd350ae1a95ec465a16f572a0850f2d820542c2a17155d42c256d4711da8593c8bd463350b1fff065fb86a42dfdca8586ce8314c2f8e1667272974a16c7a67278c942c2314db0ec2b913e770a16db0e8f6913e77f216133a08534ccc82c4dc60a165d0f2e8588c3c46092306918254c2eae0d770fceadc13090b6d87219c89f3b710b0d9d06298216c2eb6342f062d87d6c102617e30bd38309dee0a0c3cd042c314cf5726d25042d8796c685e0c5b04ad85f8c2f4e09677b82da9042ba5b705bbfe87afc2dea16033575bec150e0bb99905877ec1612ca1645057082f3410fecf291a919d61c12b61efb04038219df0a1e305840082675f20ae905064a82a542d2a1e95054b832dc2c9e0c9f0fef87804160209650fbc9dff415be16f554e87e4161832178f05279dff5ded1e90597f0aa41618020d9d55ccbc3e4132a0d9505ca820f42d2e0ab7061f85e0411ba1edd067aae3e4aa4ecff96954959b44f22a40505e68b64413be5e8f5a028caa4143e0c1369028256c15761fbb05838571c12cef8f0e902c25941a8e1f47043383334c7da0d930bb887fc593920d630546833bc3e620c4505846d016eb0e095b06a387d1de951a40584b297a3d51524ad53a6a9d61c14c2164540f49033412b6b45904ac9f65c100e0d470fd78287c19de17a506b1b40e43d1a1f314f948ff239ff3080f7ad4878d56ff30bc378fc959b5fbf20a6105818789c124e0b27062d8596c16b608bb04a385cec4ccef77104b28211419de0a1f77a0829c4c5e5fdf984b282f0df1f21faf1d4ead164160608450f138349c164e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78570592822bbaa6b09650fffb98d5846a0a7304b98e8142dfe169b04cd82bcc2be61f4b04f9827ac751a8135066285d14118a63970f07604d63ffe6d534deab5f5412b60abb36f9a58d43c1e785b053782be4467996358fffadf53cc6b09650fff87e142c8a1e4504228783c2dfe0d1f04f7a6f542fd29d8914409994c12b60abb76cab07c3846b1fff6fea8783d186a16ff0501bb7c59c12e10905df630d63ffe5df34deab5f55406abe090fe885f4419eab1a53b9cb4d143bfa69ef04c385e1c18b60b5b0be38599c18ce6653327a680d63ffe16f9057c822bd1a2a0a6eefeac7ffc3c1217e951ea85bfc198a9bd55beae18250fa9d7d585ed87f6c18b6095b0b33b3a130fab573371449994deed2313ccdeac216c3cb6175b062d8256c3eb609870bd38259c184e8e08d1eac300412ca1fff05898280d2c1241330ff58206c15e61ef30f6582f2c2d86406f20b7820e4df5e0a6f3c8e9b5bc1aca1fd10be8879441a221f411f0e997cc115dd1d584b2b5354117eacd505fab38543d8e15c70ee38316c12b60b5b042d85f1c16760b87041db73541032e2d50bbf87915e5aa160f303785e2417123e3d057c85b0c18ddf2d5840cb8b55992a177ec96aec694ee71e2d584799b54c9e721e150fe89a7bc2fa1dcd584b2825cc910a177ed66ac2fd59c2a1ec7062d8216c9745d4d584248314d7b2a1dc505e285f143d920cd306cf833d5e1a9e8d585619f0ecee728fb9508a7c35612ca1fff4eaa829cc12e61765067287b942bca3a05066f85a6c3d36099b06cd82bcc3de615f30ef98222c3e961dcb06b585f2c13e609eb0ae58ea3410320bf52e21ae094daa6095b3a1182c1c112a16f9057c878bc175e0a0d336982cb33aab09654a2a8280c3c8a8df10bfb87fa417ea1fe162aa82d14103dc555cce8a45542b720c01040fa315412b61ddb0fed85f441aa209f10ed09bbeb22ab0baf209987fac10360af30f7987b2c17960839432a87dbcad361fdb0be887f443ca232c90b2d834ec14e21788c32ac207d18aa095b0fed85b1c2fa21e51592a878bc188685a4d92acce0c10b60a5b062d8596c127609870b4385e2417121df10f0e9587598ab1f0d1c6e631563cb60b3b04038f8bcd88d945584b28337c11e687950b228206417eab1a53b9c9710d704a6d5304ad82c1c112a16f9057c878bc175e0c432f5bbe314751a08030b75827ac15e615f30fc58772c16560cab05d585e6c1716099b4f0a61e562fee1fe9066282fd533a25772f5cac2004962eb459040d8306c3de615f30bd58302c1996735b0b7087c842bb1bd95f70aa465417eab594f6cadaa8d5b2b093b0f9d85f8c1026b424dacac2065e32a09655cca87e143c8a5a9b0479a5853732bc9950607b7c552f12d5654b0a726561032be9578cac280c742208f36ab26465612ca8c957e4a8591410328e955f4ad656ddd2a8df14b0a7ba56162608f3215dba4131d2b0a031d088ea34100608f30b75827ac15e615f30fc58772c16560cab05d585e6c1716099b13c890aed520a16f9057c82cbc10de0c43708a7f25612ca1645040cab255d92b08f375486b2572c2acc958501a37c3192b08197c4aaff95c3d292150479a1a44e6068d657e427e256181edf150adf823cc198ae9050b7c82be4165e086f354a82984a09a3dad0efe833d4cd365f5b258b77c5616260a034ee47bc5618020d9d0fff826541b2a1e9f0eef85f7c2f0216df770ab2c54101e1fe9256abd6a43fc217151b2c72c5612ca1645256a82065462a0b137a0aacc63462b96150479a74543f5e0af96e8af785552099d15ef0aba4142df20d2f468ac310dca2a27917c62bbbc41715e515e28a988ed4229c5159d468200c2dd609eb0579857cc3f161dcb0595832ac1756179b05c58266dc22b0cf54f0a6845612ca0853537888815578a54f2ef0ac5d14143d9e15e4d282593dc2b096504b9a5f939c2b08490629829b42cdaf2f0eb0acbc2c13d596158bff85cfc3bfeca14e30ac280d0c2b17ff0b9f877fc2b7e1ead690a7a8562b7eaa159d089082b942b081904b2a50543ef2d215cbf2a485612ca0bf5760a87e14108a2f270ff0936557002fe18f60af3055802ad290e60ad2e8c3cb6f41584ad8259c5002d284ca0ac56fc5fc297e5540a829847422ad0104b28591509922f26d40ac259474225527272787e142c8a08451793936551701c01585faae0059fcabfe5a5d18796c12b6096714009c9e39fcb238104ad8796c170e08277f7465f9612ca0a730bb2833943dca3a050b4d87a6c13360d9b057987bcc2be61df3040587d2c3b9616ab05d582fac2f9609f304f58572dabca1dff0bff82064751ab80133cba6663abcb0d9d0629b4b943bba0c83054187a0c751a0cf5423285afc10320bf56f72829849746258d0bec82f643cb6166f7bb28256c15f2541cef72eeb94ee72785b3ecb85f6417b2166f058f857bcf11af765057c85e94195e5539165e6eb961a1e0cc514c382be42df2166f06579db0c595a15d8e972c367418a6c0e50bee85c8c11460819627285c3c751a77393c2d9f65c17b2096f0f8f9e23412b248b328769d3cb89cb0cc53a7985e9c14ce0c5b0fad8216c11761f3b282697ffcb4a60bf505f7826fc751a6988e072cea35aeca77393c2d9f65c2fb20bd93c46bdd951ecb3ead4ad27dd961002fa9104ce75d961002099d65b282064753a69890bec82f644b1a788d7182bea447d59cb65840cacd94198a7302d9b2f8c1415f2a3656ab2a759346cb0c0106ce826541b2a17817ad48203b3acb0cf57ab2ae094d55a8d658b618dab3eacb086f35be89633aacb0bf571126559618020d9d0fff85d041a320b190b8c87c643fce17d7062787d3c199e09cf0be782e0418820cdd04ee8259514ca16cd4d32a39943c8a16450417821b42ded8e6584b2ae994105e097370d48253c3f5a08ad0b7bb3824169dba658bd69f5cc129d9a6585018580c105e17ad04a762997c4ca0a030417a6de550ca8064f132c2595f0ca08f575bcb86a4105e08f3040c8d19c753ad6b90fc285914108a) (ReplayFast.packedGroup 6 0x89cdd9c68bf854399b1cd86298571c12ce69bb1bd068736180208490fffbd33410221e11048882f243dce17e70f4b8595c3f02bacd0fc2a1b342bce0b45058b61b37992a76430b6b6eb3612ca8acd0b2287745afaacc950b6b62b362bce1fe90ee8942cc17b61fdb041d8316c12b60b5b054382cec170e1dc70bc487a751592cc54fa66c7ffdcf1ac4cd043b831dc119e868ce266c30041092ac4d0418824c41a6217310ae482f5c2d6e0d81042083324159215b5040c825954a9a0cf70479abd343f0a164547866bd37e34a6d5347868d87476dad7d504ad87b6c3bb60afb0ae38259c6f42169d06ce8314c3fa217d106c88354419eab1a53b9c823b42ba60a650ff687ecc112a1f390b3c8256503d21dfd1a1487ad42f4e09fd062d82a1c2c69a54d84b2b25341a2a28010b338316c1276e42554a6c25159929c94d84b28791414060cf52ae98267410a6cc9504eb87a2412760d3b059d89d0418b6165b04ad8276c198e17c70b338251c3fb60b070ae38de842fa2096d06a8aa2a5c01a70470ff582bcdd89ad6c905db95ea43c3a43a9044a87ccc1aba30630fe29551c16a5ec4d85a2834db589b09655bc682065e09ae84d050187914f37a1f4b066582bcc2be6169b060d833d46c1de84d8fe7823cca87ae304c426c5f341a9df04dcfc6afe3447023aab04ad8796c3d0e0b87243d99e4b7f1b2801174599e4b3f1b919547c6823cdc3d208f6c7c6ff215c3d2204edbc6c5cdc3f1e169f68ea79e363ffe16e70f8b8295c1032eb8d0479bdba415adeb8dfe42833d51f020a03376682b5b671b0d79058a85c543c2a838d057c92cb3071b0c010424825956d1a083104e48572417ae16b706c08210419920ac940c68791414060af90b7c828dc106e15b5746aa954412760d3b059d8316c2cb6095b04ed85b6c3fb6f68cc0c6c33dcdaa6d7d504ad87b6c3bb60af90b7c856d5ed1b0d9113a46da37811ae68d057c8a4f3cd1b1fff5d468595d0d1b0c5f7d46c2f7daa69ba8d86008212412cae88d0f088244417921e97787482be42df215d10b0b8305c3fb6083b6bea8310c12b60b5b0b6b82cec3b8e1e45050187a75d1aa096d0af385e2419eab1a575ca8326414e20916f446c2004133ad1d5054a85a543d2a169f0f0082c0419eac624e046c20043ffe0c81054087b9c2e6e087770f49c46c11ed8f0d842487ffc2b920c7752a88ec7419eda70d8fff823d5761a0bf5063b6ec3612caaff50fbcaac33d61b1fff45866ac363ffef30d4586c2fd410bdf30d84b287ffd3fea0bf50fbf8295c2cae087704678317c17be16ff04b9b80343c8ace0d050191ce47a4e4133545487fac10360c1b057987bcc2be60b4b0fe58346c3e16094b0b1585eac19969df11e39a04342d86416ec086c259410a60d65066182d4cdd320d6d22e7738363ffe09ef664a8783c2fd21f450501904cd5152bc453c8e87fac18360af30af982d2c12560ccb0b61829bc8f5e1fff0adc905bc1a3e288104ad82aec6efe0849042987ffc14a60ba50ed4829c43f921789049d834ec18b6165b042d8236d501a08af0fa197f9b501b0c010f48827443ca21f410fcc82d541241e00d8b4d8266c15e615f30ff5827ac6f164132cffac7ffc17ea0cfed7fac7ffc1626b7f505fa8595b6feb1fff73fa82fd418bde7f585fa87ffc3efe0cff052b821dc119e085f05ef9f7cc3ffe0b510afa8bf85b4ea1e0f0bf4a18241092ee75747a9447412b60b0740fa8e8142d36099b06cd82e6c15e615f30ef985fcc3b9609eb0ae585e2c751a4ea90fe4876a4518216c3062987ffc14de08390632b546579ea08aec0fac7ffdddea09ef3551a70941a3deef58424825943ffe1df90422bb3d43d4a0895757a8ea349d521fc9068f85bc447dead9505c47abd618a61fff0b75827ac15e615f30ee58272dfc7216c30457829bc114abcf595619ac2c3b665824f67ae33d43bfac5751d46633d6109209656954904cc9d520a1b0fe4877cc3b5208ab14608309561ea1de4f47ac2aec3d76095b0fad8209d8509b0f5860082124a23a095b0feda9dd43bfa4f39275485f1c184e1fc9062d87d6c1276175b0bc482e2415e208697dd469dd63f12084904ce8214c3ffec5751d46904cd788a4ea90ff58206c14361fc9057987bcc3be61da90b4d82aac2f561f9b0b2582ba419860a2905a987e0c9776a1a939ad828cc167a1e54e2bac214c3ffe16eb04f582bcc2be61dcb04e58266dfc7208af066182d4dfcea08a505a185b0cd6160a6eff3ac21243ba63a9f67b487f23dceb1fff040a85854cca6924551c48359c2f120b8904ad87d6c3cb61ebb48d28347bb4eb096558d285914ee72bc750fff87c543fca0a15058a9b7ccffe60abb04adb83141a3dbc758fffbacd53e8a1dfd1d468200c2ffa16eb0f75827ac2bd60af30f79857cc3be6170b044587e2c3b960a2b0595832ac17560d6b0f0d85e6c1896096b058d82e2c1396099b0615829ac4f22d7b50b7c82be4115e0a6f0621a7853af6b1fff7a5a820542c2a177333298599c3cce0967062d8596c12b615fb0f238231c2f4e1ffb0f7d8291dbd6a1df9068f85b0c3f120965042987ffc1072c9b504578310d17d2d51906b287d241986783305d48a28416a60c890ed8835b42c1a0a32e4daffad4181a0d6305c98825410b20d5504428323412e209ecff5ac304c1ac60b92ef5ac7ffc13de09f977948347c2d86c6b505df858b418261eb14f94836138d6b08010fc48259410a686f10ffab72d41aca82b505298278d25220ba9145082fb4149a16b11a3760ad610a60b530fd18e42bb96b1f8904b28779577120c251b3c82c23e96bb8b505ed87f6c18b6095b0be38599c4f9e50f536c36e2d63ffedf3504f7bf8e41a3e08af7f9a8256c15761fbb05838259df41217a5232582253fe6b27cf67789b61bbe6b1fff068f9d34c12b60abb058385b0c3ffe0839053785e945192785704e887f14164a0d111f0e822bbd66b1fff05398e8142d36099b0579857cc3e9609eb1d469e16d03d27d970bec829bca5860d1f04f7949f42f4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb575f4e7ce762d36099b05cd82bcc2be617f3044587d2c13e6178b3de97767612ca7d730b6f85afc117e094f06cb87de5ab3bd4d54acec5b350b3a0a5f3eb98267b0b3b2fe15cce7e676bbd609b6dcced77ac136e0abf06cba867412ca172d1dc5826b5d42a097304a2b3823433b096514d2ba85412e69dc8df4ec300410921fff0f208250410221e11048882f243dce08970b2b8355c11ae0cd7754e85b34fae61ead05cb7aa7612ca1f796a4e823d415ea0b974696a0a75cada09650b22aff13053b09650b6b825cc3c8a08190ff0942cc2bcece090fcbbdb159591d49dab36a7075c35209651d4eb22743dca3a050b4d82bcc3e9616ab423272277ad7209650fb2be293613bc09d040c8ea753732f3110bfb7027612cab22d4bf2823ccb8dacf1d16c88591483edcf1d840cae664e60609655482a2c744a5a36ad04228d4342bee0d636b929c9e412b62ba1051e8ff03163b3a9d5a2c97add1ec9d31d8600825941b3a099506ca82e54132e1eb70f4f8777c1a7e08dd0f6ea97a5dc2a08f3040c971b4753a81ad0407833156ff216f9057c834bc3f5ee5a51a8682114143e0cef608e87b459b52ed2504ef70476e4f20d6305388256c1a8e1e8ccf0ee5874132e0ab70f5b828fc1a7e16df0f56bbc532c3b9c1d041887b9c2e6e17b70b3b82ddc136e1ead6f96bf075443a08f7790ec2fd41032da912a9385f343b6da21d8479b087617ea821d840cbaa43f83b1fe10f6b6f076198aa085049b670761092a8ed2ae9b5fb42b921dc904bb87ddc2b6ef81d04ebb10763f5a1fe16f967e07610320bf5540e85eb5f1da0cf6d40ec2595be5a0a610b22ad164bd6e0a371f56820ddffdacc95067b7ffb611e6f1a51db6834dc2f4a08950592878dc819aa8a93ecb75fb612ca0d9d0629a07b411e6dded064182a0c3d061ed304e982d5c2d7e17ad6d768206417eafded4fd682be42cde164546767f7b612ca16457a76777b61092096562f685f2419ae0b97417685eb5be5a0a610b229d90db049c5edecf682dfc117eb9ed8bd6b4753b3dbe1ed6656af655455a09bf44f6d2e8c10b60c5b0bd395c7c428de1ed8b6685eb41b3ebaecc0f6e3bb4172e16bf04df822fc2b7ed1d57c76a77231ddbb8ed6676a0bb50dda097f05bfa9bb62c1e1fad68ea61bb7b5da16cd58366ebb61032986ced76c3675995ae2ed0bae82b741a1e1fe90ff082fd5215ad4acf176ef65545dbdf2d0ff085c3b05db08490be482d5c19ae15e70fd687f852e59ccedd4a68259319db77395a2c7d3b614c24ba30f2d8256d68b25eb70b378fab4a839f8ed8b66a21b371db16d70bbf8337c10328614d476c259414e60973067287b94740a169b04cd8366c15e615f30ef987d2c3b9609eb0ae5b5db419ee16d70adf87ab54ad9d76d8424bf5b43b9209770fbb856dc2f5adf2d053082065e34ab4590bec82f64fb2e0a37069bbdd94ed861e3761b6c5e9488ae0836feb6eb5b4172ea56d0b669bccc5349ad6d842485eb54ada17c905ab8335dbe5ae56dbb21ae0934adbccad7656bb8530adb09650fff823fc15fe1657043b831dc199e0c5f0bef859fda8da16ff693687b94740a169b04cd82bcc2be61f4b0b55827adb4daba6d0f1aa19b414c26f333ecb85b34f11ac8c4c336e0ab42d9a6f32dd36c7ffd94d9da6d8fff8783c198a8a6d6536e1194197d8a6d8f1a831b564dbb8256f96749b63ffe8e8541368783c18dad86cc136c25944f22b46d053085914fbe6d8250b669f02cba768838da36c76b53559d46d84b282c4c12e69a8554a687ffc3c1e0bad6c36c7f853559986dd836977ad10da09ad430a621b612ca09457fd66c1b780da806d0f879cd4c3f5aaa14e036dfb745349806df0d49ed3bff5b0c930b968ee3c77159fad84b2823cc6302095b0b229dce43cb679f72f5b859bc195e338305ed8316c11f60b1f0bd2859e412b281e8e5d6c212418a695ad0536859b416fed1d570d485dfc11e60c9d0ae38256c753a41f756d6c25942c8a08450b0787bbc5102091ecad6c367418a6a2ad0f1ab86a4fdba96ad7f56ac8b411e6f0f9059185c8c11461f5d0b6e87d4da922170f16c8a06b6601a5136ff56c212418a61dc50be287d7c19be08f3679485e7c179afe110bfb65ab612cad2ad066f823ccaee63a9d0bfb85914a26d9aad8fff823fc15fe0c5f0b3fa3a143c6a82ace956ec8b4bffe08f37e4268ab7a3aadf2d04df60ab63ffe08ff057f859fd2e5a0cbef656c25fc16fed1d4e656c7ffc18be095f0fafade33a95b0d0f4a56f6bc5b6825c830589b62b412b6f0ad7640762b617860b3b05c38349c2f12d0ad05c47c2b63fb60abb119e742b61a06d710c856c7e15015a0d0f05a282c7b015bcc957f96c77fd7e5b1745058f77cb618a61fff4b9685b4c19ae1f77057f82fd410325ffecb96c7ffd4e1ad32d056285c5c112e1f370bc78327c10be081958f48237c11e64ebb6a9674cb6133a1fff4696859743cba1757046b85ddc2ebe0cff040cac7a5d92a0bfec696c267410a608834a96754b7d34a6d52ca96c25943ffe89cd0539825cc2eca0ce50f72827942bca3a050b4d87a6c13360d9b057987bcc2be61df3040587d2c3b960bab05f585f2c13e609eb0ae5b98b43e2e0c97045bade3418bde62ddce6bbf35285aea2d0bf387f3c1032543d2b667a8b61032ec2d1d46adba5245ab22d8b6b823dd2c29922de11687b9c441efc84e116c30041092d2e50f089d90dafaa1fd0f616c2004133a0a950f4a87a5c167e0cf52f11650b6106216e705eb85adc19ee08191d46a20b42e8a08c5066298e5c13ad882dc7868edb4f0b67739051b85f6417b27d97069bbdd943c6e17a5165e820dbdf9b0b150f0ab57350f9a08310b7385add1e1a3a8d3c2d82be4146d87cd840082675a79a0a950b4a87a54152e1e97065b878041602acf0e9e6c30041092bdcd0f08824442daed7d50ae86f7362df2adcd6a6abaa4411edadcd840087e2418220a111f0e8205bab9b080104ce828643c3279bd0411824e46539b9cd8fff8295c2cae0877063b8233df519) (ReplayFast.packedGroup 6 0x17df4742878d43c8a09650fff85bfdcffa0c6d50f879ff7055a975d77ae71ff611ea8f81677e87e153dfa80dd040c82fd5bdfae1a956ae85b35897aa3fd0fafbbaf347fb96150479825941b3a0c5352fe87b45c60a17230fae85b75b6f2b5fd862d8591410b6504d0b87697f612cab9fd0b2285c3ddd79b9fd86ce8314cb8da566d65d6ae6642fca0af90b918228c3eba16dd6dbc8316c3e3e0a7b0bfdadbc3bdfb566d4f0e67bf63ffe08cf43aea5bf39dfb1fff4ebeb86a5bafa08cf4b7ec2fd43c9de6fd8fffb4bf519fa15d70fc78293c119e16cf43ae8793d82fac41d0589a777415edd2fd840087ffc2e021f170b4b8295c12aec17d0589b86a53bbac499620e8279b19fbe4fd055b87a7c147edd7d60be793f63ffe98fd0b66b8d75167add7d0f56821db31fb1fff407e85cdc10ee167705bba1ef5c3528b3d6f9687f85e43a1ed6c07ec367418a61fff6ebea75f419060a830f418274c2eba0add047f877fc1032b37d4dbe82984e0ee0d0f51409413336fba17d068783314530e16f948be832bb66fb16bf61be8343c198aa37d8ff0a52b386fb0cf5496abf5f619ea78f74e0e775f61626b33ccebef96f50f7af57d060c82f9dc1b9f57d8fffb05f43e2e1f8f0b4f87a7c18be1f5f066fb8d741032a7bd047985b35c2fa0cc52bb985be43c5e917d857aaa403c2fb17f750bec2b84e0edc17d8fffb79f415fe0a575b5e779f61032ba7d064a85a5c149e0d3f0b9fb8d754f7a08f30b6682bd552020d2f0b7cb745374fb0d9d0629a31f42e461f570ee7878fc3eba16dd0bffb8d7411e616cd2fff8298513da09bf663e83314a09a2c816dbc731f6e0ee170ec63ec200570fa1f01044082b5d1f02e35d047985b35d5225a72dc3ec2004133acfbd054a85a543d2a095d0f0082c04167e08f35fde85b3410da17ad2b3987fdb7f7befbd056f9488d64d9efbd8f1a82bd5d979cfbddbdebbda493eea7bcdbdec78d54f7a97bd8fe7950f5a1b9a7bdc3ce85b35c6b987bd840087e243ffe0c810540835243bae1737055b821dc16ee08f771ae8206411e616cd5edebaa44dc9dbdbdab36a78743c6a91a90530bc9c4179a1db754008256c441ecf98f2dec20043ffe08f547c0a26f419021dd70b9b821dc10320bf5705e626f7637a0c19706e6c6f63ffeaebd0fc785a7c3d3e0c5f0fafb8d7417ea16cd06cfbbaf68e72b09cd75ee3af41032babcc75ec7ffc15feb6bd846782f7c2fbe8e850b7fb8d743c6a7df363ae6eaf617eaef69655eb8d7481c60adee55ec2004133a16cd6a5e83254152a16950f4a878fc3c020b01059f82b7c11e6ecbde312833143fee0ae137b187e0d2f01d4bdcb0a823cd097a16df625ed1ce5a63984bdf85eb62f4e3eeb594ec5ec5c3c8266a8a91a338306c6292c4e4f85ef42f5217a09bee85eed655217b0ae15b5c782f610021f8904b282a0418620a31055b82ddc136e08f77cce823cc82665e8f0b66bc9c410360ae1058487bcd54b208e50b15b7a94118a0ca31e79858db167b0b13544caccf61002099d0fffb28f4192a0a950b4a87a542d6e169f0aef82f7c107e1e3f0f0082c041032b63d0f1aba4f411ea878939f487fdc2d9a97896678b1893d27bf63d0b66828b4beb21ff76b648d48d2f12504d250ca2b243c2a1fd1057a834447ffe0c430b61824bc670617aefb1ec2bd4e7d1b63d856f82fd5547a4ba30b618796c2f5e352d04ad92b345002384b69426a8f67096972ce51ef86a5847af23d8fff87adc2fbe0a3f0b6fa7775d1b9c23dee1e87edc12fe9ddd5eee770f63ffeb43d063b825dc2b6ec41d664a8275b687b1fff621e85afc197e9ddd4724710f63ffea83d6704b2f741a1e08ff0fd6b6bb3507b085353ee9b5cd5fba9fdd0fdf822b5b5da77396f6e89e44ba76f39d28c39202b3fbb9ddd4678bcf735fbb1fff047f82bfc18be0bbf4eee8783c2d5a83dcd3eec7ffc2d9accad55ee823fc15fe83dd4eee8783b57bbcced6d7672f7767ba1ead79eee8bb50f39b3dd8fff82bfc18be1e0f050182eb507bbdf2d0530af1137bbb0b7f5c6e822fb3bbb09650fff87824128af9dd042b85d3c3bbe167f0f3f82dfd8bbb08bf0f56b4753f3bb35495ceec2004133a1fff40ee828643f1e0a4f04678773c3c9e0a0305faa93c509ba884cc0eec7ffd95ba0a57664a77b76133a085304c58362c1716281d057987bcc2be61f4b0b8d82c6c13d60bd9556e82e742e7a1f1304598578b55bb2e1d04ce72b761406cc950f8b85a5c3eae0d9747c0823d41032ecdd068a87ab5be5a9ac569427b37799ba1ead6f9673376974616c30f2d8285c12b60af904b38a0043d5a9998c26ec22b5b522df2cdc6ec215c2f6e1f9f5fae7a376192a09970f5b834fd41b9f0dd8b4fae7b419bdd0dd8f1a85eb564d9e0dd8b27a559341bbef150fd68203b01bbd2a92b36a15b37ebb1fff0fdba9bb42cfdef5d8fff831dc18be16ff0f078331418daf0c4cbaec25942c8a7df3593671d762d9ab26cc3aec78d5d6d1fb5d86ceb5e7411e617ad49ae85f74e9e6170f6f9685e9c59027ab8c9aee7e7573d9e35d8fffa15743c6aa55d6eae9f5cc18eddd5d8fffab574fae60876d6aec7ffd2aca7d73047f82bfc18be17df0b3fa3a134abb1fff3eb98295b0abb1fff40ae85b9c17ce1f170b4b8215c14ae09570fab8365c15ae8f81047985eb411ea821cc0aec300410921fff782ea5595f73a865d05a08772418ee0977067b85eb5be5a73330ff08275b0cbb1fff752e85f7c147e9a5d869fb7e73d4bb0c530fffb89743da608ff0eff85eb4e666daecf12ec7ffd38ba177f0b7f8337d2c2a4f3339a96717618a61fff7c2e82b4c15fe08f30bd6b7cb49e66170f06629eae5b84a74f2fc2ec7ffddf3ab9ed062f93ccd50bb1fff47ce833143c1df05d8fff820c42e6e17b7043b859dc16ee09b7047b85eb5c451df9d8b9fa7e762f5aef14f7cec7ffc2cfeb9ed0bbf63e763ffe979d0b7fb5e76e6a69614cbcec7ffd64da8a6d0bd68783b0f3bef1568ea7ee763ffe0cbf0b6f85afc117e15b704dfb5673173b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b05ad8216c150e178725d196c7c630215d10b7c83643b4c716c3635a6698e10020c010f2d82e1c10ce4ba30fc9826d419460d6305aa857bc3e823c73069087a04bd424ed6f631e318c2f260c13058f6318e2f4e086706338316c12b60b5b042d8276c198e1fdb0ae385e1c9746169d0f5a8c604103a6f9f057c8c7244e91906386cea5a8d2f4617dd066b87ddc3dfe74f34ce185e9c18b6085b6bd1878d49746df2cebd1c580c137d97a38600821243ffe91a305a0834c4166217310ae4831dc3cee08410564a670c3bfa16030adb82fd410320d3746d18256c100e086736c389f3c92c217e331a96368e2d8e15c704b385a75534a17a7062d829ec2ff60b4778d18304c480e0b8506c285f542f4a1ed8f8d1c7874975217e306c26468e3ffeaea30fbf85f7d3386fea38b01825943ffe0cbf0b22ac9b35d470c014d51825057d3a16031806bea8b2d471fff062b87edc2cfe0b7f4d517ea8e1aaeb26d05cb76a8eb546b1cccd51e8a8c10ae17b70ba78577c3bbe1e7f06bfa670c2c06c5dcd151c2005314616810ef38575c3f1e0a4f05678573d0eba1e4f4ce1b128c15ee09650501859152f79c4a38fd6b7cb414061fcf0479ba70b3147099d0429b648c2cba16230f1185d5c1aee175f049fb2c8c3d7ee1a905ff823cd9e460b0f0ff4abc8e15eab998e791e4344c59616f5559185b34179a087f040cb5dc5f90ad2850bf28256c10ce400d0b8f6ac8e135ae228e591c25943c6aa52305ff825cc6596df2d05308fb74ca721f130b8d82a6c15e617f306798262c3d16d523620e82c3baa47da85043f82fd509b9a523847985eb5be5a081931659d8ebb24708016f11822043e2e16970f2ba670c2c060d975f11823cc2f5adf2d040c9bb34ec75be23850182b5bbc47099d04298220d4c4617370b4f87a7d3386160306cf8280de1b9a623d111878d5a446e223040082674192a0a950b4a87a543c020b010b01acf0ba44708010540b888e2c0699c2d111c20043f1290230540830c414620ab704dba670d48461ed70fd6b7cb4140608f70479af073484709650b228280c751a08f70b75823cc2f5a0af36f968222c14c20b0906b4aa90b204709656fe1832542dbe935d0b9f825cde479dfc3ede1a3f0c15bed4d504d68e8431f8797c35cf6820658c29d7c3eb0a8ea332f87a7c30479914e34f8787c30bd6914e30f87df2d229c9488dd189dbc3cce182b7de7860b3f047985eb58439f3c3e4e18259367870965056fa8f0d93860b3ed1e1c2c4c11e60965040ca570c3fee16450570a75f4740a169b057985aac15ea0d34cae1c2594198af9c34ebe85795b385f9c384b285b95b38716f530c96670f2386fec2f4e1c3315410a0d8ee4e1c7915638589c3866fa5853e38709734eee6c70e12ca09736ebe6470e180208490b2085f242fce8b9cff61c3004109209650fffb290c14e609730bb2833943dca15e51d0285a6c3d36099b06cd82bcc3de615f30ef98202c11161f4b0ee585aac17560beb0be5827cc13d615cb706182d0410621dc90b7382f5c18ee09770fbb833dc1032c4c30b6685eb4bbd6fb9ce261f350c2b6e972d05309f65c4b1a0bd90bec878dca91a0d37051bbdd9415f2c36cf061e350c3c6a8f292ef585b353a86081953a1823dc15ae0cdf0bbfa5853ee870c530f698274c12ae16774bf269d0f0e865a7347c061d0e18a6ab4379a182b4c2da60b774bf26ad0e156e1e9f0eefb5793e68708010fc4b350c18620a310bdbaf50c3c120af579386f50e3dae2d0d05846750e3ffe0a57043bb350e15ea8464c6a1c7ffd128608ff057f8295c10ee08cf062f85f7c2cfe0cbf0b7faa175928616cd7c2e7250fce8ab26cc4a1c2064f37a9e430f8b85a5c10ae09570fab82b5c77e20d970bd6a08733c870d9d5b21877742cee16bf56b6877fb6c87c643732187ab5f739e643d2b6834fd0f39c6438b9b82adc2f6e0b77047b826dc2f5aaa4385fabaa43948708010fc4825943ffea0430640820c41a921737055b85edc10ee167705bb82065288609b705fab1075cdfa16450f6b6510e12ca1e3570d4977ac11ee9d7d0b66823cc3f0af0f90bf285914108a1ed7049b858dd8b12e22175706810e180208490fffb7a0c16820931069882cc42e6215c90ee485b9c17ae0c7704bb87ddc1032c98370d49f5cc19ee16cd0479b360c13aea1a50662824ec1a761f3b062d8596c3eb617fb0be38251c14ce0d3706ce92585eb820c3ce6c1c2594179a0bb70b22b160c11ea34671333a42238b070d9d58e68256c1a8e1f4704138219de34af150e4c1c56dd883a09d770c1833dc2f5ac182f0c1c2594128add7ce0c1c2595be5a0a610b22bf5f3bd070d9d062987ffd010615dd0eee87b4c13a609570b6785d7415ba08ff040ca4a0c2d7e0bf5737e87e147dba1dff0bd6825942c8aa37d068764a0e3c6ae1a93eb9877fc2d9a08f35f9682595e90616450570b9bf411ea5136fa41c343d8106e6fd04b282f0c108a15ef58418316c10b608bb28269694ccede173b05ad82c9dc105b08385e18789c2f4ee08385818358c3f25c083847aae66301070849062987ffd02060a6d0b36879b410ae174f0eef859fc16fe08194881b86a4fae6177f0b66823cc193a1ec704e38571c3b8e0c5b0b2d8256c16b6085b05a385f1c128e0b3b041dbd40d3206b5030b07823d4a09aadad38fb7d40e2e8a091eda81e640c2c1e0af5282682e242f12adad1f1eaa4042df21f2ecc81c3674179a1dbf35baafa44187a1e630b5e83233220708bf5eeeae7b53bbaef9cc081c25943ffec7fd737e87e152c060a4f0467a1d743c9ec41d0b2282bdb2c070965600182065d406169737e98365d883a164504f37a80f1006fb9d70d4ab5742d9a9203057ab12f32407084904b28314d08061dc50be287d7c19be08f30b22821142fee081f0fb7a500ca09a8e10ca01f96242f3e1ecd0b7aa4c43080709654b0a823cd90065fff3a79ad7f42f4dc803867abbaf310071e351f6ea6975c0061f5f786e7800e12ca16457dae7000e12ca1fff057f8295c18be) (ReplayFast.packedGroup 5 0x91938b6693aed5731a1938f1abda4c14068e9375868206509ba0b9f0be687ab4aa4d8e93e20e82fdbed2708df0bd6823cdbe5a4ebb746269a4e12cab5130b66b6a4c17ce9612ed49c300410921fff6e49859042f921e970b2b8355c16ae08d75f4ebf24d35c60b96fe49c5eb4140616d6ee49c3004109209650fffb424c16821dc90b7385adc18ee1e770bbbbc24c3c6a17ad0fd6833dc13ae097304a287de41406dc3cf849c56dc2c067d72e849c25943ffec3137f898288defc60cfeff89c25943ffe97130fbf82f7c3ef29ae34ce1832fc14061dad0b7f65c4e12cad8136589b6b8c12ca2fe14d51826fc2e1e17ad78e185ffb9627086d0fd6b8c4c157e09bf1d08b7673c627e1a90bffb004b86271fff0f81820fc13fe08ff04b287de533869ae30b5f85eb575e1b51386ce8314c3ffeffe347098777417ba1f030f698274c16ae0977041f827fc2eba0add047fab04c1a1e1fe904b2a6b8c2d7e0bf50ff087de533860a036bce8331529598e13db0987d3d95c5b61384b2a984d2c27164f05e7b4b8b4c270c010fffac84c168216b7063b879dc2eeeac1304eba6b8d883a15b6d909c7ffd98261f7f067f82f7c2fbeac130f07a6b8c3ffe82ad0ff0832fb58271e0975f17304e1802f81304a087a5c11aebe9d42098580d883a0b96c209edf8c2bcdf81384b2a604db0271e3f7bf16604e12ca0d9d600985f7414461eff0fbca670c2c0609bf620ea004b80272fe14d516004f6fc6170efff1c25943ffe08110b7382f9c14ae09570fabbdf8e3ef29aa2dbf1c25943ffeebe30f4b85adc2c9e15df05ef820fc3c7e1f796f117af8f25c60d155971b0f8c3cee09650fbca670c1406f1a5067b70f8e1092096546f185f241aae0b575f4e87de4ec86b8e2c6f1c25943ffecae37cf187dfc11fe1f794ce19f7cd71c5f9e384b2b278c3e061f794ce18280dfe59c9e384b2a478da3c60d3f73717478f43c6a6e2c8f1c25943ebee6e2d0f1c25941b3a0c530f1ab7cb49746085b062d85e9d55c60b230b9187bfcce3e1f794ce179b8e3ef2a2a2d371c2595b5c60abf04df87de52045dae39aa4a6b8e12ca1f7971116ab8e5fc2a2a2e571c259412fe1f794b516cb8e12cad2e38fbcb838b25c72fe104ce8214dc1c6dce30441a738d3385dce384bfa5a8b39c71fff7a71831ddc9c60a03067b7d38e3ffea4e3047faebc5c9c708f348716938e3ffeb8e34871823cd41c5b8e384b287ffd61c616570b7f825cdc35209455cee6c38e140616d744e16438e162680e2f071c7b3d2ac9a0e3857f85f7dfd4580e386ce8314c3ffe90630eee87c0c3da609d305ab825dc15ba08d3047fbdd0d33861dfd6be1b6d8c2c0616beedb1c25943c6a164504248200c2ffa3a8d0b7587bac13d615eb0ef582bcc3de615f30ef985fcc10320bf50445828ac16560d6b0f0d8312c12d60b1b05c58266c18560a6b05f99dce5d8c61fbf4f2cbebc534c6095b0f6d87f6c157615c70f4e85a7419da1fc90b34b698c2bde0d630fc985e9c18ce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf938fc4825943ffefb93041882d243dce1dd7043b859dc16eef7e2fdc9c25943ffea693056285c5c112e1f3704278327c153e1f9f042f8297c2cbe0d5f05afa864c133ee1a9046f823cc3ef2f5b1040cac64c3c2a7d730b66bc64d13260bcd05cfb4a15b546095b0f7d8201c10cea7990ff76264f5e460bf6f8c9c23d5ad49b193c8c9a5674aa4d) (ReplayFast.packedGroup 0 0x4b287ffd5f260c190bf382f5c2f1e08cf0b678773defc5))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 77, 79, 90, 111, 113, 145, 168, 193, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h77, h79, h90, h111, h113, h145, h168, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b55 b56 b72 b84 b96 b103 b106
