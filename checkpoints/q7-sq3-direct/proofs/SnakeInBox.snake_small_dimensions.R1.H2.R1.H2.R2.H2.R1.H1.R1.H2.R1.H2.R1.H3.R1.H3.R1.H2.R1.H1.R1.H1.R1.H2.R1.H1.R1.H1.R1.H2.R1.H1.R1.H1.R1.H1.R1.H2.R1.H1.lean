import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 1275125763)))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92918464454791) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217805837) (leaf 86321394720901)) (.fork (leaf 112710479093893) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (leaf 31337759301641)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 1812094987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 65425170161715)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 12953559217) (leaf 12953559201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455598217) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 1679437)))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589)))) (.fork (.fork (leaf 121510062301325) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134705007206597) (.fork (leaf 134705007206549) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804653068499)) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 136904298930391) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 123709890896033) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856913489)))) (.fork (.fork (leaf 70926084186217) (leaf 62129722695761)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833451) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4276563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4342103)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4211047)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff2b60a13101d4e0771079d81ea11eac07aeaa91093a47ff95add08da04a0074f81dc01e0c878503c45548849d21555196c8fff2b23214e414ec0a77029e01d681d6e0779079f01f300f9a07d403eaa3eb81f5e07da07db159301f3e8cff050b81555ad188c2f0977229bc0d9286cc43408343c0d180d0e020022cf8218440b3078f2172490cf2a720aaa89ce053781180167c5682443d03c79130c05c9806505556b2e21578157e0ac604c30421524120f1e46f721be10df4a5e806df01b880dca07d1438103a1c0e74074a02e1041b47c460fa649a3235bd0d748681034301a001a4e39e8452f814c40f888f77691aa8dcab280bfc90b8805c502e484d191e3c8d6f434081a0057968ab658130b7e254e301c90b83219e15fc055545c7833fc14de3ffca0a155a245bf159091d4d563e1ffe561a422401d781d9c876903b6142bd171e07606a9d818580c2812ee4364a1b291b2c86cc42e4817100b8a0681068301a101a1e07514763a1d890d22069806b781b041b4e068a069b01a780d8806960687156a1e47c3ffcac248e9e03be03c1d0f0c078905c7d20fab0821fe6a9ec3ffcac1687e243f281fa2aa443ffcab5c5606463b955207fd43ffcabd60ff707fd81d980fac07e107ff82738abea0fd747ff817280f2a850d290c2e662789415551ffe0afe0537957b483420f6e450b55ec8285155b690c55540aa9255e743ee554882aaa1724ab628afe067f817100b8a55d803cc01e58a960d53b0285028582c87256a0aaa8bc6465b2273814de55cb461f018840ffc05e505e794f3d142d4f62ab7855c129e1343950a140a160977306840f6abc8f0f690fee47f3af23c25dc050da4310bc7465ba1568a960d218463f031fc0c800fee47f3a4e39b2a4285ca9608b8f1fbd0fff030f01da01f8e0ffe2ad207fca5890464c155c0531a7733f5405c787ed85e3b553cab2485f205f3018780ed40f0e07e383ff8aa7c0f2e42868fd500fdad163a31b559047a7d53daac6a1e841ebd54e60802d583420881df00f0c07892a9f0fd500efcd104a0a10fff2ab383fdc1ff40ffb076701f580fc207e22a9f03ffc0a1a52186ab9230bca0b2d12b1faf0fff2ab6941651faed53ea2570555457f02cf82608326542873e56aaad95540178ed54845f3831dc0ffc050d1faa03f79a0b6d53ea2bd075e03b481db00eda5551428682498aaa4518f0ec10b3ea9c355470ea30fceaa910fff022403a781d4c076643b403b5c0a1b52c21ffe553e43af01df00f420fbf03f0a3f1c1f9d54f22c8754e20a1b53de0a1b4fd60a180c2fa4310a17aa130a1705e3232d91ffe55092a95954b10c3c0c3e031081da40f0d541eaa5548620ff353de1ffe55276a920f0787ff954890ff88555467fd50882aaa32dd1ffe5508467f819f819f40ffb076701f580fc40cce43a4a1b880dc2550c497721b311a1e0d0e08c982cfaa6bc3ffca0b2a6d61faf0f5796030b3aaa0307d803f201ff80bca0bcf29ec0ff7aa7c21878a32c54fc1f2c07ed857f153e50a65414a83ff414aa9e48fff03b281e081fde8ff6a9610fff2a7623af81df407e243f4541e87ff953910eda078a03ff03fed7cb051171fbd54d6443d15382a6bd20aaa0f42f19196c8c3e031081da40f0c07d802f282f3e9ea4db5290c43ffca96c54cd2a6794fd41fee505e1faf0769282f076082988297ca990d41e43b4d4c287ff83b380fac505943e4ae8647ebc10051276d41e4226011340ec087594757b41414f6686e2038648b583c301df9a430b66b28282219dd0d5529d0ec8078107a703efc0fc007f803fd0fd528cac10010aaad491440781d481dbe079e03d001ea80f5a511d03d1344a81e2c9643067f82e3ca266d050452f89b5952401e720aaa8bc6465b3507917ae063c063d031ec0c7c0ed6078783edc1f9e542303f7233fca8a00f2f44c3017240a7045c242ce0f9541fccd453640da309c0a1c07b95aaf31fb990528867036f21b850dc8a92006df01b880dca0f96474381d241cec0a96032cb07781f0c852e053f852890800868c4346a1a041a0c0680035801ab8148cb4fc2787055542870a5523f74155514de5445459b151250b82087aa85907f642e20e601a16d171a167c087a2a1c242150df0a5e8037103f990e7405c20836950b07c461fdaa85a07f642e20e50c61be85e24371017344ada0fe642b613e882e0950a4119c845226bd068c434721a040d08068006c3c7ff857f02e3ca0a089ce04474ff7820021555a7ea8405075b03aec1d9e5218461394fd81d7ed3fe067f82e3ca0a0886702aaa29bca238088e136b2de240ec28750549003b192200875842e001a3914be090f86030b36031b0155519fe0b8f2798a155514df188a0b38c6a20aaa8bc6465b34f350bd40c3e031081e100fb007e402f282f3ca7b0079644c314f6515fc0cff02e4814e089da859c02aab4f3d0a1c32395ba38219dc72d44a83f642498a7a807ec45c7cd45857f02cf810f453cf5ba3b8e582aab2ece27754f1d0ef007ce07cf0fd50a2681f42a6b88afe29ca92c416f342f1aa43092ee4364a1b310d020d0f03460343823274e5e0b380400449d34e88125cd3aa0477811d8137c04084251215e8160e842c42d413618200224e9125c88ef023b01021094488bb24c50400424a0243825a28408456f8229c160eade802da019105abc2cf861d4e2da0800893a42aaa203808dc08de023803bdca4308c270977230bc19fe06c94365236590d020d060342029bc0d2206c106cf81b101b5e126529b2b4dd09a528b360b98b03c98b8d2106196c8b7e02e201714125c8780477f216000b0205aa45b7a16d916ae86710334906882aaa1db9515609862694b1709166c050e18a88ee6a9a623bdc1df6855544e7033fc171e0a6f26a1b4141166c26d64370b1d9c0dc406f88e67534942b3144007ddc1555a4368c27291283ee89b828b7e09352249814de055544e714bed0ac8055e055f82b18130e10854260048241bdc8def437c21be973300dbe037001b880dca0e87038901c380e74074a1279017100fd287ea698421558155c50fd1d0214c55152c0f8f68ac8a371a45221b3687a87be87b3aa3e17726086707c7a86cd0d2286924340834180d4406d60352ce8ea98083e3d14be090f297312ce0a5e1190651b8d2291dc981ef91ece8531a4c5399802aaa33fc0b8805c503f521fa5a4a052c507c7a243e96f44635086806824342a34180d0c069e035881ab028ae4f1aa1fa3a042878051dc73d0918d0348b4954a5054b70a31c1efa144e093a687e91a39231a8434034021a090d0a8681068301a180d22069e035881ab0125e8510023b01289152e14c7658f945782aaa2f1d196e8520293514890a54cd2aa146e2e8400dc40e3703a4815950a8c0cce4329032bd0c90051a051b8277d0e048dbe038881ce02ccd0c265db8d0fd1d021456634741ef908f0528f694fabb71a1fa3a04a2b350fd1d0214564231a8f674340213840d0209de434881c09125e8dbe048301c340e22ef1250960400449d22f19196c8478149e215584366a9590348a1a490d020d06034a01aa81b0e069903570574c69fe3a8d45172e3f10c840c070302032fd153c0ce70251216e10b6a890e05a7810210830257a0aaa854a055d82a7c0aa20f67693001ef9a1fa3a04a1e50cb7692e14931a4a4a37210ce284b1d03343f4740839e84348a1a040d3406d6a2ad06e20647126782988297c0f7cd23f1f1f0bc75d08032bd149e0ca70527014a013bc870246df01c440e7012405187093b42aaa32dd08c04d1507b3abb7057e404e1054fbd1a82aaa2f1d196eb7082914a1544199c8c8e0657a293c194e124009d90bc75b80342f509c8dc0aa44741b610cf1a3a08008bc64567015a0171e505044338167934641001178cbfb907ff9465ca416846d074f01dc41e0e8f0e29070fd503bf42bf8a31eb9a573150fff28faa1d481dbe079e03d003d380f508f5603d7144740f448b8f28282155519fe088e078b229bc4dacd13362edbaaa85e3a3ffca3d685f203b401e140ff8d1ec1faa07ed857f513187ff9476c1ff60766078301f580fc40fef28f01175115fd46468ba88fff02e501e551674e6dea3a2876403c081f801fec51d245bf1439515fd46567ea937b20800893a68d3a11b811bc08df049f81de01dee078802aaa33fca3828b7e05c7942d077dd46e81df6d10322e201db9167442c39a870555457f02cf8a358d1af44930ad310b844838477f21585b6e415550edc89869059055568d401db90a713c9a85873e5ea33a37971faa12c34a1dad19442aaae628a22085380f310b7e28cca3b5c171f43966f300b8fa1d90ea7a15f0768961b50ff1fad50ec47ef03eee89054165a25144aea2d545daa1e137fe196e8fff28c49460a8bdc32dd1ffe0cc7076b81e201f6c51761ff7066503b401e141f5e07fc42e412c3682e545dd0ec8078103ea512e82e55050a8b7a1720a2e05162282823efe8ad4159a8aec1e600f22079003a883b7a836ca0a8a208515e28b194590a20b44ae111c1e42111c3cba127684a803a8a1722828422383cc43af81df407e8a2610ff6a25d514a45e3218168a6c24e9196cb9fe02ae21508150c04a2465fa12151cf410d0231a944b09c1514148c6a1a091a0c06a824d2a319c08c450f70a09093a50d9a1a451a4c868103420353c0d1c14a246338e7f80a08ae2d0ab907cea0db0afe05c7d05e82cf5082a6a1217203c8c3ffc0f0450691fdf0fff8beb05c80447505087ff94165a23c852d052f81f254dacd11f0dc30b7e9b8345d252411643a0bd0afe78d30b8e281729b590dc2c5d28aa7055545e3a33fc171e510545f394408b35c1555178e8cff05c79441517ce166b43cc341411d0e901643b15100a0db088e1dbd0b36a14550505cc98e8785c7cd4287ff941b47f7c1a510d2c8681034201a441a0ee7a20a9a054e73db50f242ab0153a86b424e9a1dc1572121e0a96a19915efa1994d429bd90fff07eba3eec0fda0fd603bf03f7a86f543741f7607ed07eb03d181d7e0a17286d4dc1828682cf861c6c39224d4d0d702e287e9a58bb98a865b21a450d248681068301a500d5406d6035709b78af0c32d90a6204781cdc81571125e854102a001a450d0206d6065fa24e90d28069a740f0401437081ce851b8882648368271db7f441b550ee42160800893a423702378793ea2ae08028fff040f8104008900e9f075b83b390ed2076c050b82ce87caf420a0aaad05044339423919ec0aaf055b049950dac8dae4340834180d2206b1024b01db95bd4853822af889dcc8f4e645124c0555467f815558f244d43453789b5952403073452f8776849db2c34a0f2894e078701df9735a0ede42e4505f865bb41cd0cca076a03f6a2e3e833d41c10ec0b9ada0cd506c47fb03f59171f37b2a0d4505da0b739ad24d5079442e44deca82ed05c849da12a00ed4076d03a8a1720a0bb40baa0bb41428d29414210cebc26a0a84dec68280fde87ff81ff01ff60fef28170fd7a185016789b2242a71e5d055545e3a32dd1ffe502e463b831f818fe0664076b81db40f10078a03d703ed81f9c07fe07fda1434961a5037459b10c2814de367e9b2105556819a1584130d40c20aaa8a6f1b0001e611674d9fa1ffe4eab2804a14e40eb40eb7077781de41e7607cc03eaa3eb80fb40a1727749350d0aaa8cff22e203c7990d40532139309cd11f4c86e222e801f450b802ff249cba1b250d988681068781a441a1ce7a2178c8fff27faa2f5c0bd80ed603b603c3c0f120fb707fd2285c139c4eea437101d24200e45c40797b341267d42f19196c8fff27e2217a817ac0c3e061f818801d9e076903c301f601fee850d02aaa33fc8b88079667ef93e590a653f7a73361556166e4fc9139a253444e4c06e203faa1cd82222c5d002f0a17340fe28bae02e00bfc9184e058a458b215d815af3f1a0aaa8534029b47a5858f2406059743ffc9e628cf6067b819f0155e0559055b02adc24ca86d646d7236bd0db28681068301a101a1e0691069f81ab41b4e06b106cb034bc9f4c8eb603ae01de89dd01f5a08008bc667a633d609ec04f994262813181d4e45c4078b33e5d087813a69ee24f9502aaa29be54e53df4272e4f7e0200224e90aaab99742370237811be0e9f22e12b9e40a68053603b721dd90ee89f7e424b2148946ea21b9190f059e61c7040045e322b38159e0568075d01d781dec2e7903c822cdc08789a020800855545e321584130c4d2967b2a2b380ad2075e03c8210f231949cd10dc44b62422403a7e5844155508da0e9e03b881df09e0089861cd28ede82aaa2b180ac009ce27a693d450ee32a729538846d074f0e69675841df254e415551ffe0766076703c181e0e07a803f0830ec14de09ce2775337d80dc406f8279b214381edc859e0627022987f5f36861ffe1ae3278881e550b3cd9ae9db80a170200a24ed0aaa8fff2792a2078129e0ece45378273a694c3ffc9dca4f0d078303c1c0f5007d603f093ba90dc406f803a48590c4df60c3b0d71872cc9e22079542cf36c29a8a01271126eb36166ef093b6775a11b4094c077103be015559e048986076f21679fcfc155519fe0555453782f1d4e6894d1037101cd80e92111142f0a30ec249c858a458b252041d0e89de44efa36f80c24060150e54ee89a8d06e19d914d210aab077803cf01f3a6f6415551ffe0e9e075b01d999a42055553a012db82aac15550a140ac6056382aec157c056002aaa27380a1c4ecf27652167a3b3c3ffc08900e9e075b128b43b353b197f5c1e661c8e073a9bb9040045e32fee49d7e8ee742cf1345675c416789d70cebb254e4dfb87ff81d709b741f5a1ffe4eb02759a1d709b721f5a1ffe4d4307673c6e849da3ffc094c0f074a7637e18200a24ed1ffe0b362746a11b408e20472025303a780ee2077903be03c1d0f0c0789028693a607f6c3b9e0aaa850e1fcf83b7914dc093646f3236f81d1e10074a0304f07fcd0401449da15551ffe4e51422401130129e0e9f075383adc0ebc0ece43b481db0128e0cff23e42143486140a6f273a139c9130c3f9f0ea30ab61b614d9082aaafe7c0ea2ce69428701d59189c08a626d0ce5582002155538021ae30e07a12710dc40715272a015950a940c4e0453139550ab225d64a2a81195119c84165dc735cc8d6b0cb7433701470ac4c24ed196e8fff2721214e414f40a7b075b01de00f3c07ce03eb21f601f6e050d9b7505556709a33fc14de093a465b338610a144a2f0200224e9178c8cb6671821314131c0752076fc75d8200224e90aaace284224811281d9e0ed68edf473105e3232d99c3e85e90310817940aaa850e8e05055545e3338650bcc05e804e74745a3b3cdec850b938550fb5300a8b84c5d8210b055547ff83fdc1ff40766078301ea00faa07e10b21811800a1a4dfd42b202b18381e86e20727018c0162e2d1a121e05c096713c6e5b35b6c282aaa3ffc6c6c050e268a8f6e836f21b850dc88dbe037101b940e440e8703a4839d9cd5c24ed196ecdc145cb02e5c1faccdc426ea92d990e68873646df01b880dbc073807238155552484b0f458b21580540c8ae7447f0555459b10c289b8c07944537137348dcd3732156c4dc702aaa33fc48bc9113744b35cc617d09261fd7ccfaa185022389a881e5212768cb766cca29e814f607d0459b827380aaa8cff0537936a9156c35cc02aaa1ec50a1c4dad44c3133e878fca1c54eec4cfa7321055566c383c7d130c277603d8a2298189c35cc420022abc0ab225d64a2a907d1082c2ee308cb4b0d26a322cd89b0ac72c02aaa33fc9b1c892617742d731afbd35100aaa8a6f26c4917f22e141555158d2c16124c4d279939055544e7135389ac60cff02aaa29bc960e44ef576e2fec00f24c85c571ca309c6b60c9a504338565929b886de4370a1b9152400dbe037101b941f1e8e8703a4839d8152c065964d3145582aaa15900ac20ac604c3042150f2486f8437d2e2dd0dc406e5061381d288b8c1c0f60ee097a00fd48867234707e982aaa14b49a9289861b6107928cd3117096b98bb72139d350e139c4d2799f516439a53040142aaa2f1d1ffe056a056b03e780fc007e2440b82f780be00fbb6586934b00f228986053701678334c44d95ae629668493027387f6133ea0aaa8cff95394d04269221fe1fd8534509a2c4d209a3705619a3d059e2609938282aaa2b1856872d8a0aaa8cff0537928d5166cfebe0fb0fec20b3ce86e19ec0aaf2687a1f600b3cd8da0aaa8bc6465b32c35187e0621053792a71166c08ba1b150a0785e323edc0ff405e602f40590c99f8859e8e8d3fae467b4ceb82aab32710a5a055a055b015600a620a5f265a933a91f6e07fa03dca143819fe4cba8b850555465bb33710ccc07f8185f01f010f908cff13d9a1b880e6c36c9459b36c282aab33550fb00f6f4287033fc99750c0e12768555465bb32fd14f40a7b029f012900f6287bc43e2a143819fe27b362eca1b88130e0dd6038611a3d117c844196a70555467f92a71166c4ad2598b05554563042150df0b98c4769040142aaa3e780fc00fcf02070a5981ecc8f7b47c722a7c09c20cff061d91ccd89dacaea46f721be109800dbe037104a311d0e0a360cb5040142aaa2f1d98aa856a056b03e780fc007e407e78205c081c0bde02f80a5981ecccc644433811180a1a4b0d2641829bc0aaa8cff89db055542b2015780ac204c00842a37b91bde8dbe037001c881d0e06ea070b81cf80c600c3b032d2a1d94f588641064b02cd85e5a88be1b1f8fea497e00f8e42708194985fd3169210a8dee4286836f80e44296242c4a2cd8184ee6de0aaa850d02cf033fc14df13660aaa8bc6465b3308918f4063e065d83edc0ff405e803dca143898884c0d261aa33d8156f2dba0aaa8867136b21b850a1a06e2037c01d24210a100722e1229980b3c0f966617b69082aab303461548c270286829be61241a310d1a86810683034ec0d4406b00352813c0967c855629b745c252e0a8f882aaa2f19196ccb6025de13005187c0c3f03fc03dbd0a1c050d2602816780c728d9f46d321a041a1e0680034a3fad82aaa1584210a86f8437101b840e74292451ef0555467b029bc47691cce12768cb765e322e58172e07b6585f12fcc0aaa8cff061d829bc0bc0911351f12814459b01435fcfc24e997b426831b48317280d18868d468f21a041a0c0686069d81aa80d600db6035b0b1ed9674848602420515c9678128a231a8438021a01a010d048d074342a52e00d020d06034201a181ace06da23e101ac41b5e06ac163da1441490c1555142e4b0d25df215900ac20ac611da1085985522cea5694219c088c055565d921428158e0560185f1188d0a1c3dbe088226d6422201b791b7e86e14372236f80dc006e203728373c0ddc0708038d01ca40e68073c073f83a1c0dd40e17039f01be01c1c0749073b0a49096da8b3f05870285c12768555465bb2ddd0ac8055e055f81584098404c00842a1778115c08be02e6019840cc407b652c5a13c50cb4ca7204fd2269809a808ff02d8864a849da1555196ecb7045cb02e5c19fe17820aaa90070537c5c282aab2d8896cc11d34888a401c14deacf612768cb745cb02e5dccb415550ac8a0a612768555465ba29ec0a7c07d80252033180f62850e25aa2a0b2337c14340aaa859e1b1b0d8fc735a8cff05378703d0dc4070c0627022987412369f431ca46350c5006804507a1a0408b05c36148ea3c3148d055602a014f082ab0a0ac24b432d908f0092f4348a1a491a4c8681068301a100d28069a069d81ac00d9206d60357036d80d6a139716b192c850a982936197f093a658f0cb68a3bb9e882ae240502be28540065fadca05bce128a24cac1d546d7a1a101a0e463623260a5f7cd30b3e6239040165860bc7855b4b0987038391c0e74a4d216751b9a272ee65e0aaa8a6f95cf108543c921e448c008ed20802855545e3a3ffc099004c903aa01dc81e7e0f4f03d4a1eb01ebe4acb461392b7419fe0a6f257312aad166c4aea63734ae882762db66399d2b342aad2b502aac2df8171e05c902e2817101e8c8f1743d231f383d3414b4156c0555467f92b59171e497e1e8d4aab459b4ad384c3c7d0a568ad8fe399415551e2e89862288a14386b981e6a95724ac5429682ad895568b365dd10555467f829bc95528b36255e113bd0a1c42920f35055544c30e6dc78bc2df895620b8f02e483d191e2e887a059f3de5855b02e3c0b920f46478ba21e956b4155519fe050d02aab25f81e8c8c3b02cf12a75158c148c44338223883d03c5e6db713b60802893b42aab28d50890044c022683a7c1d4e0eb703af01da4081809472536a1578158c098603a8a2ce8950c3e580ec10afe253eb1a51916a8531052f81c311d5ea9b10eb32734437101c306c7e36361cd6adae074120c4e03ab2a06031cc2f1d196e86300336017f8627cfd500ec094ec0a68830ec167449256520329618d288531052f83abd0eb28649064709ecd0dc40e5f0888a2c5c2eb42f1d196ea1d5458b216290dc4057603860397c0e6c07490888a17850cda05ae05d7033390bac8cef05db09ef16d52061213e28756865ba1d45111c0b17024e28755162c86e205af8397c355c444612748cb664c491445945a4a0b453b014f23bf41001127485554202010140892044a044b83b3c52a8050e03aab28480ea0ca15075fa53444dac0c3b02c522ce80aec046548e4a657859f0e2d971cec38e8b882e6f075fac32c167c49f84613b0e3a4dc9277493c849ef059d015559404c5c403cb488583c92bb711f7407ec17378a550619649f846138b8721494520493e486e2039b01d2427be44460de80dfe039d2e5a85e322bf8167c49ea42f5492c85e32c394260a05554287124b43c6415550edc850e22e20b9bc1df68b3e65650400449d326c115fc0b3e043d12739101c046e046f01e10793ec0f2586fa1b89ca8c1555178c8cb664de217a8187c0c3f0310018840bca0bcf028703dbd62708c271ecd252bd155d1fb208008bc65fd6497e820021555178c84c604c703b7c0f54050e059d44f3820022f1993548ace0567815a1bcb526785db88efb03f63fb0a0ef242d83402341d0d02068403460359c0d2cd5ba0aaa93ef0a6889b581876050e10eaa16290dc40b3a02bb01cd80bc28bae24c6a1e106d523dbe8ece363f1b1b0daf9cd6c1555158c09860842aa0a50df486e2037281ce80e8a074a92fb0b3e7caf04004840b17614bd0106d1d470190410ce4622032ca3258434a41de24b50fb5892c08405075fa2cf9ef1424e9196c8a76053b83e7d1e3c8fa643e22f7c07bcf144a7dac495903cb01e400f2494f220d0878c865b2f79c926c0fba20ee03e3d0f7c87ea477d81fb00fd2ba0404878a56483aa286f10cfa1a450d248d264340834180d080694069d81ac01b0e0db6034709d759272468c53470c67031a8a6514b841001178cbdf0059f124bd159c0acf4da13e20244dbe579737b2b282aaa1da40f2c898622e12b9bc0a1cc99e0802893b6464211b408e204720473012940f0c040a03bf2155514de0c3b15c2a19690dc40e8743a221d191d1c8dbe03700371c0dca06de038881ce00dfc0e1f038201c900dec4902237c46de82aaa2f1d91b88abf0563014780eea85311b1f8d8d8735abfaf0773aa3541ddcc8ed443382c5913beb510030084d9849d232d97f5236905341923598f848d1e434081a188f8a06b6080a01571197e854002ec84a28888a17346c7e36361cd6b12fa4674fea46d20c7c2468f21a040d0c47c523e7bfa285e3a2c590b14c8c9245c287e9b5d055582aab22fd1d3e0784077db220c14de462223b3b5c7a45721d810aaa8a6f15c2a1b880e191b6213be8612030085f5843391a51156c0a5f03acb1a3c740c1d5a0aaac89943f631710910607964537830ec8c4445c255c2a53440b14850e0371015d81ede8736154b36a983f8b19043fad222c0aaa8a6f084091ccd210a2edc54aa0febc0f249596186581969184e7a160aaac5c42441922002c8645c242870fed83c6415550ac22b86505339b742aaa309c14de2b8562e1253440dc407362436a219c231a8d07468721a101a1e0daf036604995b5f5188c6c7e36366d7d055542b0015863eac15551e3c853804c30f95481debc6a0e998bb1525dc850e7f79055543c9214e0130c41e4571ca309c0cb489ce084083a1d1d1c8dbe037281b780dec1596137601271126e87be642203e3d0a5d210a0802999e127746e66b610400449d211b408dc08de074f81e10793eb97381e505556419a11b41d3e0a6f905f482d0b21920bd0ed2e6de5fe4bc6a81e50786711b0e9f23e6aff283b4be5885e3232d917ae0c7a063d83b580ed80f0f03c481fb98ffc852d240b11f7c78d42ff243fb31f5c0b823cbe0aaa8c27032d242041d0e908506df1170978d406de02870c6e90f72b1b423f7221e80b8214a2434621a390d020684034001ae628cc15558fc48c270537842040cb490850743b170978d40dbe02870c6e90dbc07b963f603cbd2b2cc8e610f405c10a512a6110d1c8681034201a000d280d267fc5055563ef21584210242160aaaaff263eb83cbd0b8207f64537b98082aaa14e228b415551d6e077903ed029be288c287e288c15008d64f23c977415550edcb974029c0f1a8e914155515fc0a6f8f190556054b81531cf3424e9196c868c034c0359c0db4369048c6a341d0d080daf23d6a1558152e054c163da1289197e86690229011d44af424e9196c901402ae232fd0a800c57121604a285e3232d98f248c3f031001e10179e0cba03cb21f090f94843c2137ada4109080486048781a310d03173e0800893a6185211b811bc42c30edd093a465b2ae150dc406f8038611b608ef48a76029e01de40fb447334286815550a1c2d124919b985850b810011274855563b62112408940e9e076783b588e66850e03aaa18b63b2d1d9108da0784078791ccd0aaa850e85c724ce85c50400449d22f19196cc74f4262826380f5407ad0627022987fa8a5d6035221a951a9c868106830343c0d2806d67fc10bc6638eb1d110f1205e602f4042148b8489ce02aaa143a2d641001178cc72f02aaa2f19196cbf9f461f818840f0c47335b15014381ede88ba1ae622abc503c4216288cfe6c5e341001178c8ace0567815a1c6942f19196cc30a43108c284270485590453053690d4886a54340834180d00068d600b0bc6465b227381876065a4743a1d191d1c8dbe06e381b940dbc0738038201bd88df046de1cd391c2117ae0cbb8ded0bc6465b31bed0bd4062102f283dbd117408a61ae621195155e28a70d19040045e32feb237b422381dbc9b5a8dbc10851cd391709178cc6ee42f3017a22d651ba5156c05581ae60d7dd662d1b986154b5b08bf705590932a1b590db08681034301a901a8f1b660802893b4238811c8126c3b7a8524bba60802893b440f01120089a0e9f075383adc0ebc076903b60143486140c3b032d23a1d0e8c8dbe06e381ce00e0846a503a8a22388d6446bd2149075682aaa27ec0a1c164644cb82298189c25d61afb8d78947469efe0aaa8bc7455b0d7300eac850e2347859193cdc075942faa14b809ac3abe6c6c307463508febc3ab41555178e850e234781d6514be46940f37017d574120c4e02fb0e71c31cc219c8d0e8ea703af11a214154a4dc2aaca12c8d130802152c2d61480a1190859d45ca82cf41e882aaa32dd1ffe467d467f819f819f407d606672e6303a4c24ed196ec5f963053187c8c468a7b029f01f3809480cc62333a2cd88430de9e4dac844106dfa1b800dd40e17039f022f92c5c1555178e86301416030ec4dac8441036f236fd0dc8991e46df01b800dca0702039101cd01d0e06ea03800385c0e7c0e76032d319000fa4c642432a032980bea8bff13d6216e818bc05e1456307a2147643e9d0b3d085a0aaa8bc74647817d50c1c0611030809eb10b5c05e242cf02b187f5e05060f6310855414a1be90dc406e5039d06455570a874a122e107780c8226b903ef2e1ac7bd51884731b17ea166c3fe383d1040045e321318131e079e061d89b596f12254c036f21b850dc887a547a3a36f80dc406e502e003a1c0e920e76746d3fec05e331819179ce626732046002181b17e9166c25f88bfd10855cc606f88447015550a1c35cc0f1913ef4dad0fff03d401f580fc317d2111c1e561ffe088e061d89b596f120795436f21b850dc8991e62a981fd11b7c06e2037281fc11d0e0749073b017000cb4c1de03e0a11e0167517260dc292748ad730500aab06fa51da21b940e949bee1ffe37981faf06e203a4a6fb9414a1f287ff835b81af60d8f057b9712a2e3869194c2212650d0307ba0aaa85616f170555429c378a85e3232d98a228bd702f6018f018f40c7b031f032ec1dac0f0f02f3017a08a9207ee62b9a2ce8162e45a1061d90b800f7288ba031686b110d1c8d1f43420343c1b3c0da6030c1043821e1160061423fa91b4821a310d1a8681068301a000d12069a035101a9409e0040046270229825aebfe1027d2133020f2855902ab053880810ac2c431ca241c09d0042c42cb04baa0fa21a310d1a8d1f4340834181a1e0d4f0352836980c5a0c4e22b90638a1468f2f8627022986b988aaf02ac88b3509d027da178e8cb7436f21b91323c8dbe03728329c0ca40e87073b115502fac32dd43b0a20e436f21b85323c8dbe0371019481d0e07490d698cce836f21b850dc8991e46df01b880dca0e8703a4839d923242bf8167c45360797af9548a7041a1122f2e6c0656486e20e9b81c601c6e074917f92309e0d7c30bc7adebfca10f409ce20d08f5b80f72aff260fa2309c0d18868e434081a100d00069403580361c1a4c06b91e3583e198a3207f65e35106c8535e0f9647f32297c5226441215dc0400628a0b6f9f2a8f1a8e9bc243824cc2c1e121ea44608008bc66282113bd159c0acf02b403ae80f980fc6040302f38142ede4e08008bc6426201318131c0752076f83cec0f4007aa1f6b2143418762b44459b02cfc85c00799445d0bb255154ff4e142f13b61eaf03fa08028bc76077912f50ad40ad602fa03aec1dee07e4040b82f780be044d9459b0ad050dc40e4702ce09eb07ddd1340736e07915f2c03eed5e129e8504338fd4c7b34309c89942b4143710391c161f12fe89803e571f8683eed8986b6361b1fb6a083c8a22387e5cd71a167e3e581f7708676d3f0401449da2f1d196e86302181a1320099204ca04cb03a980ee00f57040b0103417be05f121dca2cd8884207a66220b11f9184e04ec4381238191c0e8704587ea36f80dc006e206e3817440ba40ba60378037b81bee0711074781ba00e120714073d01bd40e8c0cce4254a313c0cb4c3090cffa192416bc0549427e222b908d40468024e012458934bfc9888a85a002d083d197cbe3e6d02e083c5d1274893b42aaa32dd088a4419495ea1c091c0c8e074382236f80dc006e206e3837b81c2c0e4f074781c780e5406ec037a816980ae8049c5f4588f3c11ce04a953692333909680aa704bb0697d33fe85cd033a812890a0c08d6453f01e69089c38a350bb019f166ccbcb510ce2c73221b8f1783d2310d45fe4b9b705bf83c5d1e8c85a11784a219c3d0a3f8b0f350c27027621c091c0c870546df01b800dca0e3f038f01c947cb00f46459f815d40afc058944338223884303c5e16ce43ea220e21944877b106e882e39b7187238bd82228c2f04ebc24ed0aaa8cb743180309c09d8870247032381d0e088dbe037001b881b8e0dee070b038b81cf60e8f06ef037d81c6e0736037a81d18199c8659432d219b80ca80c8e033681595343205e04254a155116ec0c5e0d3ca9f1508d0046904b3a24dc240c32dd169c43ca078bb0f65184e43de21dd819690c8c0cce5b6f8e8f865ba1980176c065121eb865987ff8fa997f943a1d0e8a8e8e46df01b880dca0e571896a6ac90dec091705bd216b545d4d8d8735a8c2702762381d0e08b0fd43710371c177626a943a30194432cc309c0cb2874651e004ec95a0a1b881b9c0ddf03790381c0e200e26071f01c841cac072d03a290c19124c430b07a330e69527c8a5f02988309c1e748f3757f9217080b8207a443d3219240ca8c37212768555465babe85527cb6e844338309c5fe485c202e081e910f4cc34b21ae0f98c199c85e2432301cd10e6ab0dc46df01b800ca80dee070b038b81cf60e97079d2c2e40b383e6f21b4a27ec8632050642a905c41147604a9431103cdd09540a7f1227a49957ceb0d0e1274879a61a3a2a5821a804b402512150866589265436b21a041b3f0d12196e866005db10c240ca205e1439a236f81c2c0e7b049da18c015f605be448fa25d812ee68f61d1eb7a146df02e98af6424ed09528554482f059c2181430c079d30cc14f5405d102f122bec0e6887356191836f80dc00e7b0747837d86172431905072233dff5c15d016760afb21918f98c0bc4873446df038581cf60e8f185c90c5c283424e92c000bb6032c216f90c920906048fa3cdd7faa125a196e960d199d0555465ba2ae8154c0cce4323095bd147608e7047fa12a9f3a41951441430ed49f41679f86c15550ca4055114ad0f175fb22223895ed073016750c0222d012620800893a4230107f985d284490225022581d9e30e34613811950d188d1f43408343c0dac0da609328ad11167e42e01aae8755a15e21e1056888c3b059f90b807f6c3b9a114c0c4e6b910401449da32dd84801cb30e07aae6c0dc42876432d21d24800442155859a91890ca20946039c2333947108dbe0d69816e80e040e3b03910162513be88460aeb0532021e012590d228681036484e5df37d0a91156c0b172157214c814bc05301f86b0a301ede87ca43e121e594702fe3a854a35cc21539093884988b671afbb8bd9b1f8da81cd6cf6b6147509ed8526bfaf449d22f19196c8c3e061f8188411743fa91b150281d5b6a0aaf025121149ae550a38117435cc455781565fd8c1e59111c9dce178c8cb65f86a30fc0c4205e5045d0c28427048aaf0503a46f90d508681068301a300d04c016178c8cb66132a30f80c420f6f613901e59111cfe3a114c3a091b0394a49b482fea47ffc068c434721a040d08068003580349a120d08ac162e3f0d21271090d84988b671c5ea30ec381e9cb303710ae6c0e9224cf439c236f80e040c4e04530d7dd13be89974bad42400447078ca121b09094a980c3b0e07aae6c6ef406e203a4a4f293b9878c861dc2159cd20496849da1555196ea6d65bc481b791b7e86e152a6064791b7c06e003710c2cd0e340734039901d24128c1f430cd0912ea0ff9083910ce118d43402341d1a1c868103420343c0d1806a403670367c1a8c0daf0366049946d04c2aa6c7e36366d3f05c083cd1c0f4e00872cc0dc40e66039b01d260ea410016d848aaf02ac8499528aa0daf436ca11990d080d0f022e022d81a0ebc6e0b80de4208789e4e1d7e0efb03f61079183ea1c0f4371039386340ad0610cf07a2119c8466483b8114008a4045a218b0d26434201a3808cc845c045b2f1a9b1f8d8d9d02ca12c52f0e7a20f248630122f21b881c9c227f56830bc754b90cb7839d01d1448ce0659432d29bd848b81fa6156ca122127685555859aae6c128c06594fa18fa342b2c2bf80b38416e20cb8f7640800893a5888a11b811bc0efe60d981db973601d2217f92309c185e41a1122f2c9a10dc40718071b81d260d7c1709e4fcf1a80ca826f756830555465ba565910fe06de46dfa1b9152400dbe037001b940e040e87038041a084fdbe54873b019650cb4a8f502b2a33b80aa88cce43369a1985e3232d9187c0c3f0310018841d9e078402f282f3c0fe2c17320bc81e598292b8cf0613903f96e8e13825ecd22ad85096379054c2234990d020684034a01a38855d03f982e09596549001f29152c52be10ce087a03cb303f913f6c89e178c8cb65f2a904a482908c3f031083b3c0f08079660a4a309c381ec0fe5ec3904bc0dc407c243a4814c4828c09de426d021e882a4138246cfaa3f8368c2abc0a048d4f435421a041a0c0691034101a552becf61d7f9504b4828103e20e04870446df0371c0e70074649e51c0f43710ad0578d4087a20790bfc925dc86c9434081a4471ec8400449d211b811bc3c9c125d06491d08065a8200224e9089438ec61c708672091904891d9e30e35c73910085b3bc9685e3232d981ec8c2f030a0185881f0c0f2207ea30f8187e062103c201fd581fcb74709c122abc156c2984434081a000d280d3b06a7848c4278290ab428121a39260684e04342011d0121e0d26125d3fed1edf0400449d2e3d908dc08de793f079603b73c8c97f9303c80f2c076e791305c103fa81e01f2c424e9196c853a053b029dc0a78075a077783cf80f9a0fae024f1009c1f3e8b3e20191020181808b4e1f2a83c7981aa407142e083e9980e4f2560800853107bbaa6bd80e485c117f924bb90d9286cc43408343c0d1806900348835bc1a1c38b644672dd410832c67e080087d1605883c790b842ff2497721b250d988681068781a301a1c38b649a408ce85e3a32dd73600fa64e998bfc9184e12ee4acb291790d9286ca436621b790dc8a920037101a041a0c0d0f06df01b940f888749034401ac41a1c0de6038103a1c1cec065a432ca32588118852e14b90f7782002291d148c89060244813685174840842762239c08a00adf218723b40e07a72cc35c606e215a0b018980e4c07618a80f1e82e08bfc980e28c2780d139801f4d2ff2497721b250d988681068781a300d220d0e57190a5f029881f111eeeba180324865a83e8b01381e3c85c217f92309c25dc86c9436621a041a1e068c03488343857188a5f029881f111eeeba18557f37ac140829bb009389d33048303ddd11ce3b6a17f921f11184e12ee429701b250d948681068301ab40d620a2e428b214890c820997026d019692e56275e10ce087a1c67043091e3c8d0e5f2a8343c3a6606cc09772ff29ffe0b56c166e402213b98f1e82aaa32dd6c542d12461d8cad138021cb316878ae6c50ec86e203e2219690e6c0749052f81904800407d15859a7d0c0aca8cee0667232381eeeb985423c028b90d4c86841abd0cb75279219184d04ddea1a7eb77e0d4108671ffc8de247d349b59111c292012a6064791e3c87c443e8a3258121e0a5f02e0291184e73e5684470f16849d256a512ce84aa04739417849d232d97398157261ca2f1a506a12660a84fa1e0d1a06d006bd011950c72845c02ca8315c0944859142e80cbf823a95aa84532ec8849d232d9600e862d045d0353d0d5086a94340834181a1e068c06cf81a541b5c0d7e0232a18e508a4058e03128128949c4e6660d948d0603542d12856702b3c0ad0de56117435cc455781564156c14553589059e1b1b3a1b82cf35cc868fb62b856702b3c0ad0e3460d288696434081a100d180d0708c6b690849d21a50250c9092178cb63f1b1b0e6b5189c08a61d048d81c6d3e863948c6a18a81a0e85ed43420d4090a846dba7f183ea50fd926b47da7040145e3afd8d082404c4075301dc00f420816020682f7c0be23f6457d0a4af5167e0702470321c110e0a8dbe03700371c0dca0e3f038f01bd40e8c0725024e224dd18762876432d2fd940aea058945bb857e85af30fd9faa0f468200a2f1d7e04856602b502b581d760ef703d00205c17bc05f002868fd4c1f768b3e7cb1093b457f0be540b3c3f2e061d816250e448e464723a1c910e4a8dbe037001b881b8e06e5037801bf80dea0746038281271126e865a44ef2277d09c20a3a1c5ea136516ce19d552b3a25180c8c0b5e4da50c2702c4a1c891c8c8e47439221c951b7c06e003710371c0dca0742037f038dc0dea0746038281271126e89de44efa13840aaaa876432d228e809b2b5fd02b2a2a980aa4399a471139ac49cba1b251b2c86cc434081a101a1e068c034b03439803424ed0aaabed31f6b0fb7c0b3c3ef045b3879cc7300282250c92245c157404a94d5a237b916ec667e0aaab2b451da08e50396625011f4321b884dd80552070701c300e2a0736073f0a1c5789c562612768946105e2309c63583ed41f518cad10dc4fa420800880f7d4f08fa7d49093b5bc528ec07d663ecd44a31f6f849dafac54410bebd024e224dd7d76848a0254a1be10df486e2037281ce8570a874a48b90de65cd731648200a11f8104c86de5317036f81bcc214d126f1e2c10d4b1ac9859a1b880dc206f4039d0c1a50938893750d48de1cca7cf1a43d14e2e85c342739ef04c59024e424ed0aaa854502a4012c009388de646f3a1bd10dec8dbe037001b880dca0e8f03a001cd81d1c1f433d0f055547330e6d5154c20cc471108fa05d301271456e16c608a8536a0802893b4254af9f90df0840d020701b8995a424ed09528dee46f7a36f80dc00de603788124940844658697c24e97cda04a24242012590d22a49a731f0d2f580aa343c0db249960800893a5c4621261090804864a8f0cb742e902e986f42333a0d928d96434081a101b3e0daf0932a8708286b9818286b11c8b21be5482e3319e82aaa3ffc7bc0856402af02afc7c800ff707fd01d981e0c050d059f0f9040f2ab9b5437101b842b2ccad210f4dba60aaa898704c304215098404c00904837b91bde86f8437d297a01b7c06e0037101b940ddc0e87038901c380e7432b443a5041b410ce36dd1dc9828987c40f88a0b88de1e0a1a0b3e7c310400449d211b811bc0784078781db978d8f27e7c048b7e02e20f8480ea007967bdd3de21f048c4710f9487f544878297c093093ca52f10bc6465b218f018f40c7b07cb2297d487442056f0e065943208325869a43df01ef922f19196cbde21ef7a17a4179e0cba1c7c2e0083a801e59ef7cdb6185acf7b01e5e36d45d170bc6465b2f79c7bca8c7b6de70a5f02988f7696088a6112692ab5a1dac1d3f2689055542300f1d119fe3dd8428682cf86350c38e178c8cb65ebfa30f8187e062003c201434167c3d8717002309c7b6e079642e48e6c06618b19e03faa219c0fe2ac2e0340035ec08008aee0fca863a80810af1a456f81a39228c2c1e124c087a1ed68f6bd0b8a05c403f8add003facf66916cef6ae156c3a092705055554c221a040d003d9c03e521384153e3bd45e9921948194e3d9d1ba007f19e9f8cb784878a6350cdc1fd5728637871c91017850bc4a83a45d7017346f42b75f0597216656ea804aa057f81170218a845025070b7e1ec0a24980b8238cf5eb507f583cb2e6c1bd242f19196cbcb9431e031e818f6063e0787817a00a1a0b3e1eb422df87adc0f2f58cf0e6c0e9bc17080b820fe643fb295b57244f2527a128926043d0f49c521c298457f921a04184e0694069d81ac01b0e3d4b07cb2dc6d152e107942550f53c0fecb9431bc38e4886f42a0ea121e0b6f4ba6a15e84dfc1555196e84e1054f8ef517a64865403290329c0feca8a607f3297a04e70065a4743a1d151b7c06e20383038581cf60e8f039b0f138667419651d0e874646df0371c0e1a071103820a20109d885190a25093b42aaa32dd0ab00a5f029883e591f0c84e1054f8afc85b928c271dea2e8c10a8a0546037101be01c1c070c03a4812a509e20cce546ba14190ca4045e04bb371882aaa32dd1e5e85c9122f2e6c05ba6b30c58cf01b880fec8c270acb222181fcc86f8070701c300e6c0e7e03a48eef0791a06de46dfa1b910cb2865a47cb236f80dc006e50377037980e0406f10743039d879b839b545530f32d199c852e06470f8685e3a32dd789c1f430667219400bea8600032402bb809d88482026d01269120c0b6f4e65974d82aaa32dd154c055206672195562520c8e04e3012691f0c84ec44738265c0ad80a2f45aba86e86afc10011274bc9042370237811be0807028682cf879383c9f03b72a2ac5fe48c2709772eef0791a06ca432ca1dd91a0c0c96034f01ac428ae5d36124c173149a53a2285bf0f24d0b8405c1077f21e017300256d43712b4183b72e5d07360748a142ef2327118847648073c470aab0b3e1b110f21961c892ee42c1310d9e40243091a1c8d0f036604bb98724f1f90b92f1f678f8310e5fe505c40b1ea3c9d621c374c1742854bc2a529f6a1ffe0ff707fd01d981e0c050d736d0fff1a86879585bf36d88298a57d85b3b980820021555178c8fff026201314098c098e04c781d481d4e0edf03b881e780f400f4e03d421ea81eac07ad03d7033fc75ec8c2705378285c7696f12612768555465ba152019bcc3fa08c00b3e788d0a9f77873b8d03ccaeee0785413b84433821e865688f1643710172477782501037c019690cb29cb3024e29bb0126e8641064b0239c1e6c89061db5028bd74ac1e720aaa8ab61e098f0881e2c8a5f03ce22a7ddea41555196e85c9122f2eef00cb486e203a48e6d5153e0aa603ce233390a5c0c8e1e6d093b42aaa2f1d196e8aba1df62172448bcbbbc1de18c6780cb48659437101e710cdc06f806fd01cd80e922b414297033393e860f36433b019406166a6d24254a19200a3815200593016500bea96d9473b24aa4acb424ed0aaa8cb7478b2297c0a62079c479b213840a883a3042a3015140dc406f8070701c300e9204a94278833390968050643383a1e8200a15550acaa602438d238dd1b7c06e2036f01c340e2232b45d1801448083c28bb51ab051251ab05c91dde0a4800cb2959603290907d1ca43a1d1b7c06de0acb2b9b82aaa1578130c108542600eb401e2c8dee46f7a1be10df4a5e806df01b800dc406e507a3a3a1c0e24070e039d0cad10e9405c21dc981e7114be3a3642e201e95121e04984348a34990d0206840a8a95bd8200ae8c009c205120295210b49464155513f63b67453f01560770089860842aeb401e2ca5e807a3a1709d88c4b8512768867043d03c590b92245e528088ed039662871437101271126ebb6a04bb81c60120c04a95c4c223dc38ec70a20802a394424615889d7c0ec85155c3b1844338eb4010f40580078b2172463582501122f28ed0396607a5424e224dd0dc426ec1d9b23cd90d48852e034081e7147308ccf333705554563014380f328b3e0acc2219c10f40580078b21724635807a55d950ebe076428aae1d9b21a910d020d4f459b093a44f7a13e108c204510318842bd094486a9468782ebc1afc166a12748a8602a10568d2aea04a24340822dc0d186b1275f03b000ad1a1a040d4809ef427c211440c6847c67624868c4346a1a041a0c15b247313b021275093a5d84247fc150c15a34aba81a040944868c20ef093a5d7c0ec002b46868103460233920ee4ee60cf814bd435221a950d020d06036b01ad1cf3c1a512b7c55d60aaa8a171d5aa2abc0ab20ab60932a51540dac8dae436ca1a041a0c0d0f034881a901ade06a80697829bc0b383adc428701e6509f086320a053acd44338eb4010f40f1642e489179736023b40371039980e6ce9b20aaa8986043d0f16849d21555758289860842a3c594bd0046647a3a17080930bab7093304601d5c03c590b9239b018cf01e951e8e8b7f22f13ab6513904b522f70b7e754905555d24029bc0b383aa945bf017240b880f1643d2a21e9d264297c3ce4ea1108c0087a1d460a2710c6005c202e083d1d0f4aa5e812b6ae50c0dc40e4e03a481d30568285a242e8817814e26862209618233908cc845c21f3073a727b0478745f055542870e8b50f3285560543055b0475e9bae12748555478b2c6781e8eba7742870e8b50f32855602a102a182ad8e89a48bcb9b0037101e950df00e66039b02dfc74aa3a6c4433ba4c849da95ad417825010e59812a5472826ec049ba12715206079c479b224180914275704738e6d532f08a7e064b0145938885d3674988867105e0940439662394137601e710a5c3cda15dc05854b752315dcc4415550ac209860842a3c591bdc86f8437d221e81b7c06e2037283a1c0e74074a144e22df820dadb620cb2865a526783258434a25ed0f4b04e16e010499537a051682aaa14380f32920a431308ebc2b26556a2aea128a0aaa898602e405e08200224e908dc08de569906280aad0557431cce391cd6cd8fdb4fca48136b42f1d1d0e874646df0371c0e7007041bc909df8743a1d191b7c0dc7039c01c10432a591a1b3ea8164fc7239e094512eb1b4fb6e486b3a1ad50d020684034003499cf4424e9196c854d02a70e7b473d08691434921a041a0c0694036b01a6409448cbf423b011456f44a12d738c8438021a011d8862c4635bc84d5602ae424e9178c8cb6434001a500d9206d608c681289197e847503128e7440c728c0602f6ad3fd0d5c8d06034681a48b56c369971c68d0f02430347d78d41530152e0cbf4251211450ddc18a9c7e432d90d008d075425a1a040d080438021a023180d300daf0862ab7a065fc359d502ca40258e6bcb6167cc4460aaa86f8071b81d246a28a3a248bcb7596f5917f14353059e6c83059e60d70bc750d489bec435c647a0aaa850e51cb0b3a6cd70400449d223b808ea04084251226d8298e851509d305616f1b0b760cab0b3a20bf06366cd70b3a664d055545dfa15905df436f80dbc9b5a111c1dba111c3c7e0d2296ac1a4d2829437101b8536b42ce980a416793acc32d91ade92480d73093a465b214e80a78536e620ec3920800893a5c912203808da046e046f024fc0ef0078407878e5cc77dcc6783b74e50c72be8738439ca1ce91cec8dbe037001b880dca0e3b039483a1c1d2c0720039601be00e9206e41c5ab94f82aaa41b46f0e394e450f8e5450dc407491bac0deb00edcb94542e10e33077f41b844ada37ac7293394643a4a1b884ada245e077f21db90b84e516162ee4f25fe4934a2e630734439b236f80dc40738074781d15267c18c06eb024cf5bd603a1d0e88874543a3236f80dc006e206e381bc01c5c0e3f07278395c0e9a06e8038a039780dd80e37072701c10723e168a711686e2072738b882d0056e46d8816465804086546d22391002f02e445625a85d205d301524cffc1695c8742edc176ce262196e8bbb1c84833390ca2e32a0802893b42aaa32dd0cc005d5066f08e210aca897704bd095d9107ee36e178c85ed430c29a34364c1fc5719edcde25dc86c946cb21b310d020684068781a300d2c0d0e701f0750497721b250d02068c716d12ee48b6068c997314af9b1fb6b8849d2367d0da28681034201a501a4c38cb09450bc74b232660111ac88af426a017d5194c061216f70fc6040302f393514ded83f643e7d10f4df8e162ec49e08ea125a1276855545e3a85690b4a0946094922de9713c8afa060f0247d0aa219ea1ffe2ff245c3a1b1949347a2e08c0c68258e6de960a1a459e08028cb75c52833394d52864602e909c5d4e268658430e016e40b6085b24593810882ba4194432d2e25a196c895e50bb01a6120c647360802865105db016f116f4843215f7093b5ad884a9832882ed80cb085e05896a16b0338c85bc448f0afb8286b0e49c1b06cc837081bd01c0e073a03a28285c08008bc645e3ae01d184e2456032ca1969194c06540320817d50c90386a4567015a40ef807ce07dd21f790f8c8f7a42970deb00f20887a47c1047847bd0bc6465b2e16918f6063e032f03b580f120fb703f723f991f0cb7ac0797a21e80b84dc52196cb847465f03b3c0f0c07d803f621fc50f9487c242970deb00f2c887a02e1011e00932a98456b80d268200a24ed70688471023903a780efc8eff477721dd5517412ee429703b790d9885c2023c0343c4800a1a612748cb65c0724bb90d928d97436621a040d0c0d0f034601ab40d8206c006870169070328539029d029dc0fa287c447bbadeb00a5c0f1e423c0a2e9c082219c0b0405811c098464dbf4c3ab90ec2a3e46fd31100636f36ca22cf07d01233a3a3d1b7c072603180dead13fcc38c6fba88671bfd81f401f7407ee03f603e7c0efc31c2163987929bfb21df00f9c31c2043d07909bf78dfb90f120fb717f9295b46384def60f0cdeee6fd68779144837e1843d0df8c20da32b4032ca32984ea413070f19053918e10f1e8200a24ed08e2049c1dbd0401449dadf1508e2047203bc81df00f0c078903bf2a2e81dbc8bc74836895b40cb28eff4653019500b8405f54777217d814bea39e6f5037bb1bda23edc0fdcaff252b68deb01fcc85c21e5f07d803f62bfc94ada37ac03f8a17083cb4c3854ada37a717f92deb05e5a8f1e42e107d18acb31c282aaa56e4143e6b6a61ce2f1a0a720fb75e5b0efb61c307ec58cf074c43f6424ed1d1e874a46df01b940e6806fa24330bce0a62a759859f30e4859d30e387e302018179c0b3a4d4504d60b3309de82002866d48a012664e6886e250533787210b265f0aab0c3b15f226d686f721be10df48dbe037101b941d0e073a03a52467834081a100d00068e575f040142aaa1ce10e72873a46df01b800dc40722039a03a1c0df8072003a48a1d90cb4a7171896a9aa50bc08aa70328016b80b12857e4219010c04bf435ed0d7c8681068301a300d04aebe24e806de4372236f80dca943e0af008b608b3a4724597c1001081088f60214092e8364a1b310d020d0f06872e7b86cfa36990d020d0f034001a501a3e42ae5308ad5d143781a0427048694036b01564531a586a0f948a5f14c221a040d000694069d81aa80d6006d515d604e09155e372654c705108200210a4a2bc10016e368c9e50d9a243c1a4c972f51b5a1a100852068e22cf2911452321218a2bc18b80a58a9071b6f87118298811e05308a89e024ca45ad0d0206924a71234180a8006ae145d055545e3a32dd1574054609d9370082faa19215b141ce851b8840145e3a37381c0e0e2602762107809ac088f42faa329d46341be94bd006e507f321d2848c421a503fb23e5914bea29a6cd6db0e0802881602068223c95ec9f8c4fb4a7c7023329e68467436f80e0413b24dc210064bd0421609d89108505310420e050659432d2919c48b84ed225dc86c946cb21b310d020684068781a300d2c0d0e4ef9277a119d093b465baa0a456828b960bc5106d5737310e6029311c1b1f8d905272eda820aaa8ac602f1217340a1c36b15b038da7d231a8680434081a301b3ed58a1ece8b164627022986d3e8ad702c9293648c6c22e80c5a059a46bda1af90d020d06034601a0940bcda30178c8c4e045309f8c0c7288ce460301a310bda868102fc01a8825ae946409e12ff0178f08ce42332114808a09f06231a86804683a1a040d08068c035201b381b3e0d4605e323138114c35626bcf055545e3a32dd18fc0c7f03200d8d86cbe0cff0b35a3a1d0e8c8dbe06e381b780e08362342870d7303dd42abc0ab20ab60932a51541b5e86d943420343c1a0e0d2f08c6a77c85bf0155519fe0b8f02e2817101fbc8fe747f7221e855ac8c270977232bd0d9286cc49e023a1d0e88868106878297c1b7c06e00348834381f2e86de03888387d46a493e8231aafc60d928d96436621a040d080d0f034601a581a1cd8ae155e0559055b0499528aa0daf436ca1a101a1e0d0706978463532ac353d0d508681068301a300d04118d575f36076c4130e4443d310e8200a3138623808a607ef230ec13bc89df44cb827d90ab00556053f815081f0e9b6e426a81a10104c8d0704e381388231a0f974a5007ba835221a950d020d06034001a34231a9d760aaa8cff1865865882aaa2a38151e30b3536922d7832d42f19189c08a61af121a310d1a868e468fa1a041a0c0684068781a880d4a0d9e06d3013c00c72aec84603017e030c4100108ca88ce421289f2d082c082e1aeba1a041aec0d9f6b9d06a202780bb210d4a8d4e46830343c0da00d7a031ca165534943138114c08ba031689eac232c9f915a241005178e856a056b010380be00fbb42c4a1c890e48872546df0371c0dca0dff037a81d180e0a2810543b29d044ef4155120fc15550a1c359d434a21a591a5c8681034201a180d1806a406cf836581a8e356205e3213c0189c08a66b130bc65ab581ee052cc07561ac28d6110d18868d468fa1a041a0c0d0f0627022980d4406c903528369809e006395764230180bf017b60b92d57a0800893a46270229808ca88ce421289f2d082c082e022e012890a8409f64352a35391a0c0d0f0368035e80c7285950b210daf1aac0d4842ae4d5650dac8daf434081a100d1806a406cf83658189c08a6031ca9f78232c2bf9959422e80c5a15e7431286399aa0a24e9196c855602a68153809448cbf4228818986a920465427f0140009f492140c73068d468fa34181a1e06a506d3086ed13fc18e612748cb65a9821a311a3e945543408343c150c054206a783698197e84a24316022dc4f46281e6a42055c46b3a1ad10d6c8681068301a180d9206a5036903138114c06395a8110b2849d232d9150c0542065fa12890c5808b70232a279c13dc15e748dd8639849da155512fe04c109530bc74f37057684efc15551ffe0538188883f5d664809ce061d8c6b00fe8b4fb66b70bc645f7017e04fb42f190bf00bef0a31047a5361093b42aaa3ffc676e89fb19f7a2af8143c34a1024e237991bce86f658b2064ed1b7c06e0037281fc1192c0dee038681ce01d1e0e1f0747019690c8221a503e4a2898152c34c30254a12d069a407c1453f8d33d113e099f686d0bc7465baa1ed4b8c29fc0a5c145519fca9f2d58e4845a0358a11951a0c0451034a908987ff812a8696607c1453f814b8696089ba0244814950d6086b14340834181ace0dae289f0bc7543d89a8ce53c100114fe052e0a2a852894f968416023d010500a3084654356a22dc0d0206942113040147ff8d1dc126e8de646f3a1bd50decb1640c9da36f80dc00dc7037281b781bfe07380747837780e080e8e032d286940f928a961a420209968fc84246895040145e3a1024084204ee430884e68200a2f1d09048826451d0192051f213ba0802893b45e3ad06c68ba894602450c30d104c8dbe0370a1b91323c86ee038103a1c0dc406e5032d21d241cec245c0241228e80c901ad509dd0401449da3ffc686208264212012300f928a961a250c30d09528dbe037c237981bf60702074381b899fd410011ffe04aa023e01f0514fe052e0a2a852894f9684140232a22dc211286944697a1a041a1e0d67036c944f845d09f310d1a8d06062716e18200a24ed178e86de4370aa4801b7c06e20e4d237ec0e040722074381be008640431032d212a50b1284ee423e02ffc26cc3ffc104e047e047d823dc0f82b41210ac2a481a02c10011ffe04b4048b01f250a5c0a9619fca18b4117427cb44270bb2cc89424ed0952a15846f721be120220dbe0371037981bf60e87039d2e228a5121a311a3c8681034301a500dac06b60844a49948f14100512768bc7465ba917938021ae30e5988ed00dc40937424e29bb01c1c070a038a81c6066c204f219e3864043a74a876432d211f811ee083e021081088332c968342c4a25dc1b7c06101438a1ce00bea866e02ff20cb8200a24ed0aaa8cb7424501230086204a944ef212c00e08856546e3815510e8c0cee50ed0401449da1555178e8cb6465ba3ffc1edcb2b4428701b8838021ae30e5988ed00e920937424e2ae6c4dd8090604738a1d90cb487c1464b0190466c22d0f03e4a14b866e6337b041321090091404320218812a50b1289de4255012c017fe070242b2a36f80a940aa6039c033390bea8ccf030106dc10d08069606d7836e84a9c422608fc08f7182baa1f0b41c1005162c858a421117e6820022abc0ab21265436b236b91b5e8681068301a100d1806ad034f01ac41a0e05184292a90b96b5410050e4aa8004372810840e0a277e0802893b42aaa2f1d196eb333595a214380dc420bc0d71872cc476807490254a24dd0938a90315cd89bb009142776543b219693a74866e023f0108408440cce4b41a277d0ca00dbe0382a38fc0e7006e502faa1c95061410011ffe0f6e58e00435022e82ef766572e550ab90400483b811992112845a4ebf2f2d55ea94ef82aaa2b1c4df68e8f43a421d250e948dbe037001b880dca0de6038101c000dc2073a037d024dd0938a6ed0200acad03300903d517105555971a1fe0633c0cff1972a309c6358050e128087004396632b451da024dd0938a3a715cd81b880cb287150727039980e6c074915a0a10050aaa8cb74318016894eae0cce4cc5833b8104c8565447b95898557938297f92c708e98c2f19196cb111431e031e818f607fa18cf03f990aaa8cff02aaa14384a021cb3195a28ed0126e849c43710241811ce194f0727039980e6c074915a0a74dc0fecaff246138ae6c0cb28cb74318016894eae0aee066722dbd0cec0d8742f021a040b9a06c116ad0555428728539956231dc0f100fce03ff04c143dd410010aaa8bc647ff8c9a1159c0acf02b4015a41dec0fbf03f0a3f180fcc07b2593fa309c19fe31ac07df29ad50d02068c03608367c62ca093a43ef274a40c5a08ba132ba11950d7c8d7e536a834181a1e26b1034a81aa424ca04a2431ca13d56dac1555196c8cff18b281f7963841d290583235bd0d7086b94b7521a041a0c0684031601b580d8406d1065fa43f10cd0066a0b53326542aaa33fd93043ffc1fee0ffa078304c147b74100112748fff191ca11b811bc08df023801e041e0c8784078781008100e0ee658cf03bf96498236c58e11d22865b2309c0c2c12ee58d601b251b2c9d22034081a100d820d9f06d7849940ad805aa45aba19a423848f8e1ffe3227591524ad0646487f818cf0ff787ff8c8b929bab1bd64570fff18e3845dd633c3fea1ffe0f6e43db319e820022f19196cb1cc46138c6f4635831ba58f7230f8187e0620031081fc53a620f6f42b60c7f821843207434081a50621e868d4347234180d080d77035c81641160e845026bf068c06b7835d820ee0b0742c829a400af40450218b093a434021a091a0e8681068301a101aec0d9f035401a584d201382425122abc116e281e12748bc6465b2c4710c780c7a063d83f990f729d3702b60c7450d0086824683a1a041a0c0684034601b040d88069602d4a2e784c68907942c002dbd12dc16d621840aee0583a35bd52ec1ae61ffe31c718e203fdc1ff46be20ff007fa08bb87b697f92752163589e2c20db0fff07fd043607b741fe00ff413040f6d07b543fb01fd498241b250d02068c61ff06c452128361d0d888681068301a300d2ac6a63ce61e2c11e624678861277c8200224e908080449022503b3c1dac170e25dd063044ff0aee160f055558cba3ad80ed01643067f89a218b2c24ed196eb168429c829e814f6077803cf01f600fb20fb702aaa33fc0a703177587224bb90d928d964366256590d020684068781b790d1806960687036f82156071a11c587b198722155525dc86c946cb21b3150e2868103420343c0a1c068c034b0343821561ec66242313117ff3150932eb15d86f321bd91b7c06e5039c03a3c1d1c91960aaaa54c12f4099610dc40e37072f81d24627c0b1712bda287d8a0418b51f1cc50d0aaa853811ce299740b40254c12f40287c4cb09c01128081b892c741555162e053812f40c4a932c437990dec8dbe037281ce01d1c93ca178c8cb645eb030f8187e0cbe03c22c1282aaa29b80aaa8cff4d11093b437c01cd987041b89893c1005085a124a0c60951a0aaa85d205dd867fd157425fa0c3c078507ab03ebc1ffcc446616e92ee4364a36590d98868103420343c0d1806960687310f98722c3cc9774430932ac4bb90d9286cc43408343c0d180d0e61ff12ee4364a1b310d020d0f034603438218430ea08cd30e80bc107024703a1c111b7c06e206e383a3c0e6c0746138b85e08364a1b310d020d0f0346034382184046653c608ce8fcb022d93b44ae24254c1f301f8c0bce4eb32fa05e5b0ecf076b24d787cfaf2d891205e0837c01cd80e92a0ea61b0865845db860003a2c24ed0cb08e8743a2a36f80dc40dee074781cd80952a83a42f122e983f9424ed0e8a8e8e4b34a1b880dca0736037b16448200a24ed0dbc0dee43f10c5e0a110555428707b6849ba1c111b8e1bd6178e86305fdd2f09527d10c28793a2dfc793424ed0df00e0e0386038dc1cbe0736073f0c144254c1555196c8afe1849a19781e1e0cff059b8285d84dc367d1b4c8681068781a001a3ec0160aaa8a6f16e089dcc1e5eb094529f868088c6ac2c82aaa2f19196cb07d461f030fc0f080cff059b831b91b3e8da643408343c0d000d1f050b8155514de301113b98b3615d7c1555609e8eef067f82cdc142e3074078f2bcbd73ccc011804c100112748b361796a11b811bc049648c42870927d053bd784c1005178e86e1037a038f80e420e47039d0ae15322a849c449ba86a460ae082642190162517fe15d608028bc74204810880b1286100afd20ca0aab11304f6719a6059b81555604289fb028701434602a24ca14382367d0da08681068301a881b6c04f017712100112748555465ba237811be0a6f061d8703d39662b9b168781b880cb4a87643bb21cd80e920641064b0bfd5148e8ccf031281558199c8cd7433b26b2980f23b99142c7a166038850a5dd1055542868b8b014de2773180487a143c64bc0065b492e457aa118d5e5705554914236990a1c0d0f07b7a347c11746b12231abcee4808277e1174bb2629de995629deaebe0d008d0e43408343c1b3e06cc59b3055542b10401d1d1e874943a5236f80dc406e54bb106b0036b08e288344155519febfb6134e04d4417b0c1618bd055556b2224985ba60b3a17cf8bd6d0ee00f3e07ab814345e128867129e893e81e8c94ef053707a140f34850e095ea1c091c0c870446df01b801b8e0dee038883a3c1c3e06f503a30a0410938890604738bd8519ee0aaf02ac82ad824ca86d646d7236bd0db28c3b032d2a1d90d020d0603420343c0c820c96068b01a300d3006ad06cf81a780d6206be036201b201aae0d7f06978993c0a4a15d3079d228b85bca3cde2c04ad0657aa430a08028bc742b502b581dee07cd03f2014345e1288675f290b3f4fdf0555529e893e81f7694ef053707a141ecca96616638bd8519ee0aaf02ac849950dac8dae46d7a1b6518760681068301a101a1e0589468b01a300d300d9f034f01ac40d7c06c40364035fc1a5e07244392a993c1b8e06e5037a81d180e0a0937543b22779120c0c960270814947c74a1c11b3e8681034a01a8809e0bb8a0aaa8bc6465b2b9fd5e7e8c3e061f818800f08050d031c2b8001b3e8da643f621a041a1e0b3f0340035ec1a3e2baf4433853bc14dc256b428709fa07b7c285c5d8a2ec7177caf30979a21a040d180d9f02332b365116c501e0d0006c915d7a471d66ccbcb51f3e888e5db72f17125c81001178c8466445b011704ed02f1a43408367c0c74967e431501b650bda8d0f1283834bd785410010d0006945e150400433e0499536d606d6436ca1a041a1e068c069781199116c045c14f80408927d0afc524ca86d6436ca1a041a1e068c0697a655834a234bd477c068106878367c0db2591e10ce2edb5de708ba13eca9f30109c9f2e5dd085590932a7a140dac86d8434081a180d480d47027814db94382367d0d0206940f42aee08212a7cb849d2bb7905f424e9598a9e7742a1128689b00555849d21555196c853a053b014f01f3e8a6e059f882f90aaaa5c4428701ec15a2488ba06a7a2298953418b45034313827cc3bed111cba3e15fc0400544e2219c086c043a1747810210d0086824683a34390d020d0603420343c0d5a0d9f035401ac41b5e06cc0b3c024e91276855545e3232d95d20853a053b029dc0a782d124287072cc41781ae311da08e500952a6ec024e224dd0f888f77447382418122e052e11ba8291d43683e9a24ca9f6a127485554250029b9704cba1457fe24b01286ab9dc5012233a24ca86d646d7a1a040d080d075cf7050d172ea219c5cd6b9e20d180d6f5ce327940aab2e6e52b90694434b21a040d080d6f06cb2c6882c32b5dc2c2ca550acb45659111c26f357150bc6465b230f8187e0cbe03c2018e11b3e8da643408343c0d000694068fa65582aaa29b85c0cb9665c4412725c9e8fae058b892755c54359d0d6c8681034301b240da491ae5c0e2e4c524e87ec970481555162e2e3642ac849950dac868103520367c43d2256b428703138114c1e7747b3a13e913fe18e20aaa850e0f428f67849d2155543d2256b428703d9d21a82e174f3ba1508a7fc1a011a0e8d0e4b83a1a040d080d0f06cf836bc0d989f2220da065a432cab77d4ea486485c330ab602ac087a570bc194047769bb208008555458b8afc549f4256b4287079dd417c8f674212827fc081084163427040056f7093a97002df1849da1b7929fc91d346df012f0f37c2f19196c8c3e061f81e100c7086d146d3254e50d080d0f021d01ae41a3e170b0b0d0400449d294f508dc08de046f811c16a443bdc43b03bee150e45f2153c05d80975093b42aaa11f024a804a942a813a68200a1555178ea3e5450f041b44ea4865942f70184409dc842109b30bc6465b231e80c7c065e078783d781f9e05e80286adbb9615a1a010d02068c06b78233908cca84d4f37050e03dca3138114c08ba0d088c7696c62219c2cf02d6716d48b6cc3f7418b40a9a281e0aaaa773428701ee5114c0c4e045d018b408ca91c70c710555443d84309086c068043412341d14dc0681068301a100d18069e03588229808ca85554230822e836dc87b944df812a80a1c1ae311ca024dd1f2c89062e9b167802cf0b5c90800ad7c434021a040d180d6f0467211990b0c8585420c810a808b852f20800ad74434201ae45210161a080088ce55218466834701a593be41fb9111cb5be0d02a6320aaaa773428701ee54fc64302080088ce54058466859b02cf84cbc1fba2c86b562196c98f25abd0cb6480a0a5c10c9a32fe1acea816572b271d459f8874d0d4c10011274ab88459b0b1a510ce2d4642370237811be0470025001dc01dee0784078781008100e8db212748555465b232dd59b02d0e429d029d814ee053c079f01f340fb40f1e42868463510f406804341234391f3e868106830343c0d5a0d9f035401ac40d982cd9455b030ec5a24850e0e07a72cc573606e216878a1d90cb4874903e2232580c820a4744938243c145c0fa647bba1944f4b41ec1258808ba140f2ce80aab050d02aaa2f19196cacd1463d018f81ebc0fcf02f403cbd0878118d443d010d00d0086824683a1fb90d020d06034201a301b3e069e035401ac40d2c1255455782ad818762ce007cb21380524022cd03dca1438381e9c0115cd81b8850ec8e0e03a4ac7189f22291d137e8484045d041e508a411962be82f1a178c8cb6461f030fc0f2c850d1454118d82868b1cc1e2e079115ea843080f249e8503c62b305156c055810b6a367d0d0206a2459d040042aaa27ec0a1c2c9f45578156424ca86d646d721b6118761c0f4e00872cc0d020d06034301b88573606a403588351c1c1c0749143b213c0192c2c7103c72b1c808108414020b09ef82aaa85b51b3e86d0436921a041a0c0686034a01a880dac0db6035b013c05918078e454f882f914fca1c60aaa8c3b0e07a72cc0dc42b9b143b21969192c0641163da29f850e29ac342a902a9817768e2212748cb642ae22a5c0a9804a2465fa17408efcaf548c6c85a42004155509c20a9f0afc01948194e04f1120fa3d8850bac67945a8bc68200224e958b6846e046f012800f080f0f03b72887c125ca4c31a4d040045e3232d9582e2c0f432f03d781f9e05e80797ab0b1155e0ab614c221a040d000694069d8353c579607ee54bc0a9f80932849852a5030ec0fecabe4136b0b0e01f2c848402430a48c83cc15550a400654143b2b0c0459a07b942872b9b82002215827041a040d189e7a4fc64956584c86810346035bc4a18233a080086a213aea13c00d1a868e468301a100d4a06b902c32a1344a180408441b89ef85e3232d9187c0c3f065f09f8c31c44995233aa61257c68ab602ac024e9196ca0c657f1040047cfaaffc57b886b9434201a3808cc88b60b6004088340234390d020d0f06b78367c0d986b16516e27e3031d231d918ae06264e6726870aab0cb6527d0af990d02068c06cf8995518ec8d2f51df018948cbc1a500daca62a5244647a57740f1e15ea832d94d062baf4932a98885e3294304a080585446722bbc22da1a320d008d07468725bd90d02068406878367c1b5e06cc2cfd040055e1a1a390d0806b902c32a13423741022080088ce423329431116c06ba420421a18105ea43e12748cb655d3214e80a782bb35342868095d7a1a351a0c06a529b70400446724d2023341b451b4c86840687834981a3eae321274a984434081a500dac126515ce2369923b80d0f3d13280d0c750e8743a3236f81b8e0738038228e586b3a1ad50d6c8681034201a180d000d26068f0126156f412664c363e7e4ab4155652a42b8356c106e2039d01d150f9c24e9196c853a029e01f341f5c07da078f214355bb41001119c84664417921395b983e7d10f4a27229a213ef136b030ec4e688b16437102b5c114c0c4e0888a2ce809f485cd06a7216491a1e35ea0802841d51db0400449d2ad2d08dc08de046f811c01dee0784078781008100e076e510f8143456980efb49f789b5816748d8a167c96b65560855a055b0ac3c1e5e079603c8ab3795a0a1b880dc2a9961c6e07360888a178512768555465ba9a05227c86792b212a4b03c922cf8512294f210e989ea85002878c437101d140aaaaa25537e841b40a1c08670793219690cb2a50d4cee211600c502b1903c6a14b80f1c8a9f0270850882aaa2f1d0c9005f54308819400a109273455d01750ad4c2f19196c8a5f02988ab4855d08c7b07e783e591f0ca95414d783f9955e207ee557ea1b880e74ab620df0073603a4844450bc2a83a02e682eb80feca91442b6046d544dc30ec29a227b3536b01b88162c9111456b817349f441005178eaadf42b502b580fc82ad607ddaa5613d64ab650f84aa6414d781fb1167c710a1674ab5e0e8aab024fc6a1c2167c24b00999a41d9459c219c092a118d443d01a010d048d07468721a041a0c068406878367c0d880daf0366048a05576a81e20da065a432ca1920191c4a8a178c8cb6463d031ec1f9e07ee461d853444e4c058a50ad87f685e3232d954ec8c7a063d83f3c1e5e850d154aa219c231a887a034121fb91a0c06c4139a230ec29a227260371016290fec873602bb016d5175c178616742984434081a000d280d8714aa0aa0c0fdca6d6061d853440b14a72602bb01fd952f0291216df297812c3095f41fcca9af1f0d059e14c221a040d00069414bc09955277498c6178c8cb6552d230f8187e07e403cb2143454be2a6b153207ec859f018e10da295394342046e8a9dc9b59352c155552a8298742870a4e47b7c46350d00868106cf8167831c4a8500f22050d1521249950dac8daf434081a100d180d6f06838a8985492079249f789b59512c1001167c25174467216190b0a84194a672a261512aa5504dac0792459f0a2454a1aa1d31400a1b880e8a26fd079326771116c2a2a4340234392e0e86810687835bc0d985b1608008408456f85c042c34219c0aaaaa1d437109cd0381e87924287045e83c644445167405cd129e81e4929a20c3b058b22b5c9414a7f50a1a118d43402341d1a1c868103420343c1b3e0daf03660499416749f6a080286e107038391c0e7424c104132a49050e613ba142e29e354f4a49950dac86d943408343c0d18069106978126553da1262127484a2459d10768200224e9105e047423e929bc54e281a040d2806d602cf298a94b281001538429c502042a7611a4c86840347022d80b3c119a093284984483824e953868681034a01a88094484f004ab0255c5350868d468301a9409f489ef431211aa834021a040b3ca6120800a86014dd810210d008681059d29848200224e90932849842140215850ce84ea44ab0a6a835041b893d9c267c28c487c90c9206e2039d01d1483dc1a100d1c231e0800893a44ab011d02426231e196ca99f4633054594b841001178c8cb64637aa65020280525465fa3038137e8ce652d1093a465b21558152e054c14b384a292bea34990d08068e4ebb0cb6532aa92c8961c24ed4dac24bd4d4b0400449d21a300d2208ce423321265093089560417810a0096a43160d228d26434081a100d28068e4cab064806472458849d232d90ab8901402a0032fd094485d847ff08570b7119d0197f295d0aab0b3a045d045d023341005178e856a056b016207ddc14387b341678189c08a64c0728340dad0c3b03912391d28fc1c920dc8948a27bd040145e3a132009920770079f03d5c1ebc0f1742868a50c528a887a2919148c457f28ac84338a4fd1876293d527d28ac1e8d148109d9293b0aab29002b81050e03cd22ce822e8528a0a1ca35e0c4a054133ad0b1642c52a4bd108c06014daf04015495813b510cc209a178ea924058b2162909da8ae7030905f58d598bc7823a04088653270882ab0a46836f21b850dc88dbe037101b941d0e0749073b041b40cb4a1a50cb30b3b4a53289e27ad254a0933049852f48a478693849982e4817140b880f2f43fb2a2987f34a13493341005178e84d6026aa7f0849da24dd4178a1ae1ace86b5434081a100d0006940693257d827285f583708381c0e74a396178e8cb7432ca19690cdc21a506672a3b1351c107851fc2f1d0bdc0600027304ec937d856582ce05c05471c27794b1a277e08008bc642c2a161951668aef041b286a83708381c0e74198050cd164682aaa2a7c92d495d02aac10010802a8cb041321090138e0408452ba23bd20a41001104e288602042243849741005085a042e0a590555452ba14a90cac0cae055d013b14b8428ee085a209a0aaa85380935043109cd1b6b4313170782c2a9410b7a41001178c859c0b808a1e44a1024e10b0b0ea6513905c90edd06a848ca926592ec8638834091be82002a12c513c04084487015e816dea84a1b0f08ef056fa3de858ba8688200235bd0d708681068301a000d840408447782b7c2d542ced2ea4464d0d008d07468721a040d080d0f06cf836bc0d98a20611ce047807c3a135451f41385440416713e141555153e295a0aaa8a6f33010dbe1c7f04d603240a3e82ce05c05426c4a6c37c4155518760a6f0cb308660b1507380beb286c0aab0b3742db06d14342034990d9c29bce01425dc254c17b524441b261676985e0800893a442b0241c09d484a2495b8d3f820022f190d228d27434081a180d0006c903508102113ac84ea4266a1b283708381c0e7416464836896344ef416700af016160d0086810348a1b38200224e924ca86d646d7a1b650d020684068781a441a0e0d2f024caa0dc24c424ed196e85c42b9508ef023b119f92a5049886d7a1b650d020684068781a441a0e0d2f4afb04460fa123da148f088e0ea3093b465ba1be00e6c108545cb02e5c5df432dd126e923246f321bd1176c0dbe0371033391bdc8dea0c50283e231a119a0d020680231b055542b20158450042efa0aaa898605370937836481b58b3f41060085210224ebaa79a13c609de90d02170746cfa7c89353073683a4a7e98200a2f1d0e4487244392a36f81b8e06e5036f01ce00dea07050413224dd08621ab313bd23c5104d058843912391d1b7c06e207478401d35ec10014cae88ba0427a7cd939f855586cfa36990d020d0f068fa75d85e3242c913fe05f82b9727c818ed093a486a04e3008ca8451025121534459a8d4f435421a041a0c90f24f96889f08cb0400420424f9821f49f1865b49e893dfc9e888d141555141c8abb0a13167e2ded045c045b10c5865b21a312dd64b0e178e924e4743a36f81c7e073802bf017d50ae42c3e178e873a03a28645543520ca709d3865a861d8b0f88e38639870b2385d1b7c06e0039a037bc0e90923e09e818e6178c863a463b218a49cc4233908cc88b6022e275e86d7a1b650d080d0f0683834bd3bd414e132f49e18493008ce423329e30272e246d491b0d96436621a101a1e06960687277a8932a1b591b5e86d9434081a101a1e068c0683834bc119c84664200224e908a2089f29bd0555444701438e0149179380223b41280872cc0dc40937424e2397c1ccc073632970400449d236590d988684068781a581a1c04a2483b0408844f94bc84672119908a2089f29c5040053860bc6849da32dd0cc00ba711df85e08200a1555178e86f403808381c0e74074511f2a5fe1126e85f5432d214380c0004ee4218814a427341588158e10074747a1d251b7c06e2039126a485e3a32dd191e0646253d0e4743ab0400465b232fd0dac8681034609bf8119c84664204213d809ea04592ab5093b4a68887550dc406f8039b01785176c0bb748d10b3f10e989af54de606e20723a6dd865ba19690cb286462495093b465ba2ed8176e0cce4254a1918af5c2b38159e0568040326a2836f21b850dc8995746df01b880dca0e8703a4839d923341a3083d41744481c93ca0aaa8cb7433f033e86674590832cc17080b801faa2af81a4a0dc291d3437101be00e922215222326e00aab26df0aab093a465b232fd0dac86d943408343c0d180d2f09dc88ce820e8480853399ad829aa3ad83210cbf8200a2f1d162c858a42b902b9843ec17d64d1e1006127484ad04ab05aa849da1be126c424e9160e86b9435d21a100d0c068e0693823390932895609bca2f1d48ac0ca603ef217d508f006481ef506f8039b01d24491c444648b8246203ef217007df435ed32bc168447b2859e0b9a178212748dae436ca34181a1e06be069787e54251432dd0e6c07492ab906e2072389304acf419402fac27384d248d76435e235e90d020684068781a881af60d3a06a70995c09e00c4e045324cd8627022982c84114926d411040888209a0d021b3a189c08a604672472c2c849530acb426980a88980a0d02068c30c925f612750651199d23db227d093a52f8224e9196c868c4346a34790d020d060343035ec0dac0d77035b049944cd004a2422902c7d095c05d002ae232fd19ce79b612748cb6422e09381165e8625025c82c7919ac1572130c13ef43d30734439b236f80dc40dee037a2587845d018b42cc410011274846644672114008a4537a0800893a45e323ffc109c04de44dfa10f90c12062a020a810500c708465422e0128912bc85cd02c682e78165c8b4705d7017690bc0974551d60736849d241dc21e0233a435004ea531009d6836f21b850dc88dbe037101b941d0e0749073b086a4323c865a522e091892b3c100109308499442b0106820443ffc1e7607cc12ea07d5820022f194c128ace056781f300b0c8d6f434081b5824ca0a17065b2977c911c1001178ca5de4262826380a1a4b5e2586233a0aaa84e1054f815950e348e3746df01b880e700e07210d093a4932a1b590db28681068781a301a5e08ce42332114894341e71121e04984ba6a458c348c37b90df086fa46df01b880dca0e87039d01d2927945f64b7543ffc4ba80f0603ea8285d295446846cfc37980df4961e0ab2123e24cb093a465b297010a74053c077781434189c08a6027d21a910d4a8681068301a000d1a66ae19ec05c94ad714f11c3f1274200f0400449d294f508da046e046f0237c08e00e9f03b801de01dee078103c281e200804080712d6224980a1a8b220aaa876e44c3029b808c0050d12c7a219c2b2c86de4370a36f80dc4072603a48401c4b2a9265436b294740d020efe46b7a5298318093c00b0c856c077f217192a2c17251b64397d2bdc100547c42f1e0c6005054507a271862f4171924e415b00b0c8d6f435d21a040d0c0680034a0349d2b4412614ae612660802893b449ba1271326c918e11ac9121381f04e147130400449d211d411dc467e0ba4064616cd073a0836a456922f272cc476894a24a88126212768555437c038380e180e37072f839980e6c0e7e12aaa9564095285522d1f093b42aaa2518151c85aa0aaa8cb751e6a17810cc00aa6121785d6865fa315ccebc1b8524e894760800893a4487119b88cc84088727016890f94100112748499423b04df48cfc1a041b3e49560800850d127d043084a6424f01286a16190b0a856e021504088932a1b590d02068c06b7823390b0a8450220f17014a01056c0b0d1c0103710397c0e6c0401449da56584a0220bc049ba64d90fc41b790dc88dbe037283a1c1cec93ca24ca86d646d7a1a040d08068c06838430823343a1c1cec933e4960119a0800858642c2a106492cc941536d68c462e0f11930200216192de616160b926b8e08008bc642c3216150ada056e49c717074312832d91a0e9d3d4b7b21a100c525c320b8a106d48cb0bc6465b235bd0d7296ea434081a100d9206d60368831d9188e06252d85057849c305d9197f0aef20830cb646bd81b58197e85d9062b859985cf0b1f880b86808d5904a98200224e90808040502248112809420a17494d106d48cf205b24cb04fa427ca29fc26941ac10d62868106830367c0d940dae2cff06840368a16d85e3a88fd18740601162d06e2089f2251848768f6e0d188d1f43408343c0d9206d606d3167f831288e8c65fc1a310d1c8d1f4961a1a040d080d0f036481ae41b4c5c2208ca868c468fa1a041a1e06c9036b0369824ca59fe49361556474c12720a7087a20d0206d624cb068c43472347d0d020684068781b240d400da629b305e2510a85e185e3217b548ee0c76431d2189812748bc6465b217b50c520c0e0275234fd0d408681034201b580d6a0cbf429d029d82ae410011b3e86d1434081a100d0006a002752275909b84e0e0c4804cd22870c76431d2189085948f6c254c196548c4196a0cb2a45c0cb508fa43f10bc7465ba1944194c86860dc21596381f0bc7465ba323c0c8c05f543280cce85e3a1ce80e8a0659432d23298837424390ce424e9178c8c7646cfa1b490d020686034a01a881af606c9035b0128909e0055c51b8012e412de216f0bdb0d9f2193093b42aaa534443aa86e2071b839980e6c111142f0a2598176c85aa151c1596109c515e14fe1efa178c86d106dd018e533da8c47060385ed86830682849d21a500d3404a2424204ba82aaa32dd3802056542a4033391d1ea3b20e93055552068904c2b2c2418497424ed0aaa8cb742a40259890e443842f1432dd0e348e3a46df01b941d1e0e6f0667217542f1486684ef41b31272a8d0f06871193833a28ff1235c36de0800893a433a21b711b748dbb468301a101a1e0682034a835580d640d3702512121009748525424b28e2908520510447704088703a3a8823c0b57862706398271027190cb411e00b840b57424ca56683614564865bc1450288458e8921424ed0aaa8630037c01c301cfc04a9462f01548283419180ba416c2478415561d0e8e8e46df01b940dbc0dee037b196b8372248fc2fac12184dfc8e210aa456e21b8e1c1209782eea0d28a3924340a36d865ba1be10df486e20372844390e947a5a1bdc86f846df01b891d542cfd0f44418d23768e62474e12720dc4090645710702074381ce8d6d466a849dc24ed2cca08fa09530d1f49fa2343c0c520da60c7505d8045b84ba90f921b880de8074543eb040045e321318131c568e35c62373126f0bc6434a21a590d02068406cf83658b42c14382b2c1530523c2a7c295424ed196e86f8039b01d24095292350bc1220e50ec21920186e06de432d236f8743c24ed2464911145db81754254c2f1946d0145a1276891608b097d883120134014fe482a1b3e4512142e8d9e1a7606b004df852285fb8a2e82aaa8d0c0edca21f067f88bb00aaa8bc64c6f28d580bda86c943408367c18ec850e08778ee691a7815550a1c0ee6462b018e92310573e0aaa85580299014c40a1c0ee6462b018e90da08d06034e01348d09c24980aaa89ce067f88bb045fea339118784994460e637a0aaa8bc6519a22ad8465e637a0aaa8bc642b603bf94652850e077324e300bda90b20301231d8c6f26b8c19ee067c02ac84995093886d6447f01a043efc8da7190f0c4e02b6018e11dfc8d9f5101a1a04192c0d87036682bbc0c14972704dd877685e321b591b5e86810342035bc1b2c16f4160d055545e3214381dcc938c02f6a42c82dd45c4e0aaaa2f2428703b990c5a08ba06270229825860638423221b452e2210fa31bc9265436b21a041a2c068c30cb0bc642f2017d8139c0b3a113b28aac456c22cb09fa0311c18ec8d9f4368a1a040d080d3b03510353c1a2e0d26116aa2498c32c1db92e5815f042ac0297c09c022cd027820be8316822e828242bf8458e076e443d222282b682c5c188e0c764368a11800d0806b90583218c015dc05a243c0239393cfe5b8a0de824de21be379e10ce11444368a1a101a4c06b9049701db9111c0efb42b6858685e3233dc0cf80aaf02ac82ad824caa1db436b236b90db089260340834180d0c0d16034601a901ade06c106cf81ac41a8e228c4433822381df6858642fe017e4209c587e30ca8afe113f01180450286e20887219043efc8b5703248efe831803938162e168a178c8ade05fb03bf93efc9753510983258baa42f1d44622248437101b840de8073a03a2888fc0bea8efb513022abc156c126546d7241b40cb28d06064b0329c0d625d52188e056d08e2231d90da086d1468301a101aee06b90583221e80edc88a6024e224dd0b2485cd02f122bb80e68878046df037b8ca7c87c822228efe42e68311c0ae205aa4360a49e436141005178e86e107038391c0e7405f54a81230d80b14857c030902099108c13ba08028867111503bed0888044109f788269111256590dc286e210f903bf915bc21c5238d076e449728879156c876e0d228d264693a1a040d080686036481b440d746b161276a1c8196f0bc7447f05d4d09388ca73a810bc750ec21b91323c86e5065393e98200a24ed327619154c8f21fe8cab81005127697f84caf01b88126e849c437c023e808fc04a94245082682be0826824e223e8b3bc86a432d424ed196e86f8039b01d24222285e142e902e990e348760127694ec0a688875509388937437101be00e6c111142f0a12c4097812a624ca86d648d715f08200a1100110e209a0e7407454363093b465ba1ce10e748dbe037101cd00df007490888a17850ba80ba7088904a982aaa49950dac8538034081b040b548b5742e68190488fc189827d4343c6c342f19136e09cf02f6a321828c419382f6c497c9cdc13702f6c2f1d43521915432d21629162c861005ff85f589d50bc78200221b810ec1022178e8cb74653819480bea8645199d07be47c7a11e0af7423bc2044463424c41005178e84e404e3866702fac2f1d09aa04d6417b093b42aaa59a4227c86e2037081bd0093889374b3b885e13532a1844ab09654849da32dd09528dee46f7a36f80dc0073403990178516ec0676177505654a8795ae849d2367d0da08681068301a500d3249260c540aef0b350c76431d21894d5ac83302b2c1098109c1496127685a10c8b249092dc686e2037081bd02af6962a06eba543c89fc15d85b7c32dd0bac562a0802893b4254a37b91bde8dbe037001bb80de2048242048492849da1555196ea13950758831409528dee46f7a1be91b7c06e0037281c680e68073203a501595154c20cc2ab9093b45e3a32dd0c602114425e025dc12ec211e5077817810e68873546df01b800dbc0706070b039ec0e2815610278814150a928a0f460f8198062f41555178e8cb74318015953420871a4330036f80e0c58460802893b42aaa18c009528dee46f7a1be51b7c06e006e381c080e34072e039a01ba80de20e17071781cc80e7c0e0f0278883d40aca8a9f05530124910bc1aac4f370c5e82aaa32dd157420c30f442495c2f04834941869561480b072e865ba23f841c69665506d21b8819bc07150a93093b4254a37b91bde8dbe03700389c0e68073241af093b425e05cb4b32c32dd11fc054943300174894d432dd19bc20c342a4a1cc10dca1c5a327832de09f815260aa4168f02b2a830c2f0414f105f468410ba4688e325432de178e85ee05fd815f82c4c2298d64471a02fac24ed128c04aa0f47233dc0cf80aaf02ac82ad8156e0b3a0f86a7c393ede1f930fd80813840b420a31052882851dac20330fdd0752101987a2875d080cc7dd424ed178c8bc7465b2818c0f7c8f9f075f832fd0dac8daf434081a100d5a0d0706ab83658410c8641101f8127111ee08fa025801fa5387e0c8640cb106d10380820911ce80c608008a2e428c21445132e05200b2321c090e088dbe06e3837b80dea049c449ba65990848099f0811093b4f3987a103fa688f70258812c03c6e1d1e032ca78c0e97c17d50c0417b60800893a465b280cd0892044a0250832fd254c1b5a08008406040703c3c20d08774436b236bd0d020684035683659026c11f1018c24ed178c8bc74ae3a57650c820bf702f6a18080beaa03f024e223dc096070fe1bcc8de7437a21bd91b7c06e0037101b941d1e0e97039b03a3901847f60404e1b7b09390bc7465ba72f80cb085f54fa1843343ace15eb199d093a449da2f19178e8cb64473823dc08f804b1047d012c0387e05f5430107f94401a8a77079d81f301eee87d147d3274cc401c8c862a3d1f7a145d0cb6465ba7f94197e86d646d7a1a040d0806ad06838355c1b2c1ff94ff8a1904221c9cbe4371065fd0cc067b2178c8f3607bd03dfd1efc9d3c02f6a2b78b1dc1001178c85184517213142ba685200fc3017b509a2040842121d3a85e3232d90c780c7b031f03e191fcc9d3705172357d1a1e0d8602b60b57849da2f1d3ce61e840fce01555196e849c46f32379d0de886f646df01b800dc406e5036f01ba41cae0df6074b81bb01c9c073607470563c0aca9fb842ea833393a9e848d39e50401465ba178132fe86790e6e079d430c6750e12748bc6465b217a817ac0c3e061f832f81d9e078403f6218e11b3e8da643408343c0d000694068f87e58251423dc09601c3f0f1b817d5194c657e21844ad6175e0aee165d093b42aaa32dd0e7087394f16036f80dc00de6038d01cd00e6419400939040045e322b38159e07cc0e9483ef9392e1f1a0f0807744aeca567c83441ab50d5c8681068301a000dac06b80932a1f451f4c9d332a2f0b3f0fae21ce10e72873a473b236f80dc006e20372837980e34072e039a01cc80df006e4024e2652c49bc15553e6a8de646f3a1bd10dea86f64c9da36f80dc006e206e381b940e620e8f06fb01c781c6e0736039203a383e8605654f5ca23dcf9ec24ed0aaa8cb744b3015202494178212768cb74258812c00bc0997f433b078c0cd0c24ed178e849c449ba23dc096208fa0258070fc0bea86190f91a36f81c7607220743815d435a2196608028cb7436f037b80e62194f0413210c408641f1502f022ee919de067636150735439b21b800dc4071e0723815d42c4c6a34e0c424ed0aaa8fff07fb83fe80ecc0f0603d401f540fc21265436b236b91b5e8681068301a101a7e069e03588341c1b2c1ea903e0a6b9111ee08fa025801fc1380205654f6103f5d3d9c1b7c448307a5408028cb747ff874e918760424021881234091809de43e4a1c090e088dbe06e3838b80e840746032ca325819dc052542aa2195513f60602137f0401439c239d91b7c06e506f301c080dc809374413210c41876277a1ffe1d3a4f5f278b0f5dc6df11ffe048d03fa22dfca97c10050aaa8bc7465ba2ae819dc0cce4d69817d5397c8610030c819180cda05894d6a096782aaa11f00a8a049c46f32379d0de886f646df01b800dc406e5038681ce01d1e0e1f071b83a38359e1596191c333a178c9d264c79a53bc09b809d644cf05ed849da7a1909606b920d8c96ac1b1d0d1f256d16880803164a178f1e613a3f08ba3cef0e374f3221b8811ee06f4093907264727236f80dc406de06f701bd0329e1272189c08a62e1f1aa842ea92a48747a64451b7c048d06f3093784e31036820022f19196c8acf02b401f301f8c07e60af48b2e8200a1c69206a38de0802855545e3a32dd1ffe1d0e07fb83fe80ecc0f0603d401f540fc20a170e8e075443c469e2c0f1b878e50cc00651032ca196117f605f54ce1818300aca86790f2002099091a5d261b7e8dc64c7481b801b8e072c039412908e97a78c0cafc10051d0e8e8e46df01b940dbc06f620630bc7465306d103b9c17d60e70873a473b236f80dc406e506f301be00dc865ae1ffe07f44ed8074bd199e1de74301078410e8c8e8e46e381b940dec049c447d01fc116fe0fd7430c9c6887ff872f9399a0c8e03f821f0516fe0fd7430c81965192c0ca703e4a14b83c009d170deb093744830726908480b3a020021555139c1c6846e381c640e38056542a50155113f61b704db581a100810868e034b06db921128414256b040145e3a3ffc3b981dce02faa1ce10e728e7646df01b800dca0de6074301b90093889374413223e8091807f0432a82dfc0cb28c3b1faf06450e1b86588200a2f1d1ffe0e8743a221d1936880dbe03700371c32bc1957039c03a5c0e48049c449ba20990bea918f047d010c80c8a07f0466fa2dfc17f405891faf040142aaa2f1d196e8fff0330076351d0e874543a323a391b7c06e206e381b940dbc0738071b81c100dec082642b2a1271126e84310219033b80cf008fa03f822dfc1fae9b0a02faa30dc4ef475840802855545e3a32dd1ffe1d67024e224dd08f808fa03f822dfc1fae9d72461b819650cb48cee032902ffc0aca9c9a471ba10c80dc40e470b13055545e3a32dd0bea873846df01c681cfe05654325033b832c41555196e86f44caf21b8819dc44be0aaa8bc747ff817b80ca019c3032ca15950c320fd745bf81fc111f4049c46f325fc4d7bc24ed09626b92178e8cb74677019e432bc8659430605be8e9b874cc3a621d3f08bd1d3585e3a24dd392217f21bcd076145bf8ec689ff0bc687bfa2dfc7bf41005104c990137f70fe645bf87f683daa2dfc3da41f4516fe3e9a0fea8b7f0fe30cb74667272b50e929ca74371102787dd21f7916fe3efa080094ef0204213384eb43bed1dfc8b7f0f011d0e381b1c2843281969847b812710dec86e507471d1686e39c68847b812711bcc86f546df0371c0e70070435b5040142aaa735d081208f7024e237991bce86f4437b236f80dc006e2037281ba40e6207380747837d81d2e06ec071b839380e6c0e8e02b2a6aa139c8893b42aaa32dd0cc01c28432802a9832fe993b02590175039ca88bf11ad06300b450bc7465ba33390baa0967491d8737039b417d60c8a10cd19bf19a14653064ec947c32dd387e1ccf4330070a10ca01a71423e1ae48e2ba7324e48c19180c9272b61acc8d0f0d8b0cb74e60a409d091c06e2073301cd80e924aae394e1cad42ea9cbd88850bc78e5aa123421bc061a0e34217811b8e0e6717750401441321b790dc88dbe037281c081d0e6fda196e9b054667223e81d1e974609390cb7423e012711bcc8de746df01b800e1a0e8f070f82898199c8c8e0a3d04014413246c0249432d9160c963846b7a5ba919cc473608028cb7449ba37990de886f646df01b880dca06de07278395c0e620e8f039b03a38104c8cce42ea8178117748ca60e3c219610c8c1696194c0afa16f70555430d071a11b8e06f5038e01d180938893742b2a196511ce05280e31879c8200a37180e080826427289de837a81d1809388659432d211f0192c0641079b25d350a5c1c430d610bc742faa6bd10e708739439d239d90baa0dbe037001b880dca0de6039a01cc80df006e4024e2677449bc458c356c55d8517c2f190bd415440fd90bc742f7070a035e8864502ea870dc33d81962368810cd066fa4a641d2c8e9743a6236f80dc006e206f701d081bce19ad0da3049c849da1555196e86600cf9a33b80cec0565471ba38e90dc406e5037a039bc093884b10bc1093b42aaa6a800aca9aa8024e212c4222286e2070381ce8db4c15551ffe0ff707fd01d981e0c07a803ea81f84142e1bfc02b2a1c691c6e8dbe037101ce0db541528dfac1b790dc88dbe037281c081cec6b6a0802893b47ff86b9111ee047c0258823e80f8287f04dd6a1ce10e72873a473b236f80dc006e20372837981cfe0e87071783a180df006e4049ba2099120c194f0212012300fe887c9429702ce8178e8cb74de4217b837968cee2fe91b05432a81914d9c432dd377c8c96067701955360a855443010333c13f66dde196c8cb747ff819610cb2864a43300333c0aa889fb04e7030ec1fae99dc4a97832fd0c525a9e196e8b3a0d9021980199e1b58430106e4820da0401432ca3a1d0e8c8e8e46df0371c0dca06de0378037b80e0806f60413224dd0918194f0cea89de8200a3ffc192c0ca7065301f250a5c1b83041321b791b7e8dbe0370037980de26ab608481b6a437101c600aa889fb0dbb824dd0dea86f646e381b94d6e42418196c9b680db821a100da20daf2afd0d3e0359169c849d21a380d2c689636ca32da1c0e074535b50cb64db1a53bd1a0e96ed2ded0400449d25058081084ce04eb253100d4084a2434201170a91c2f1d0bea86450d9c26d10219a0cdf494c83a591d2e874c46df01b800dc40dee03a10379c204e09374ca786558200a3a1d1d1c8dbe037281b780e8406f60413224dd091a048c0cab040145e3a3ffc2ff0995e0cab819610dc40937441321d190e98048d02190371c231e0cdf43fa21c900c440bfa02c4831d92a523f5e08028bc7465ba3ffc360a8678067706bdc35f6093747eba6478104c8431021906c280bea8c37032ca1d191b8e070413bd0619032ca30991d0e8dbe1cef0bc7465ba333935e88e8f43a4a17b81b7c06e2073f951082aaa3ffc154c11771edd06f64d6821b9474741005196e8cce4747a1d210e928dbe037001b881bcc0e8603708409c2ff089374c318655824e237990dea86f646df0371c0dca0738038203a38178e906d0b9b0196513bc86110beb04200aeb0645061b865a830805898d658cb7865ba6b29191c0cce4677195f828f249845134313818ec921409f5170818ed08a608cb0555465b238dc0e6c197f42b2a1781199e054a05d706ad40c7499d308e68d9f8b700cb68a879a8a861d121a865ba1cd80e9211120bc1066d0bad0492126f04014246010c4141c1552196e8de6437a241d51b7c06e2033c83a3cac8c24ed1c6e8e3a437101b940de80e6f2c8904014d46844f92cd206e206ef81bd03464849c4ce7810242cee120a127684b004b314f4849da32dd0952913e4b34837b922bc06e2032c236f80de8072e039a012710bc4866d05af05d6831801ba41c2c0e2e073d822f80aa88c5e141d093b4d3221b8832fe84b105d3012711bce86f6437001b940e800e8e2c0706f403a081d14093899ae0cb10cb74d2c067ec34468658433685808cffc1555157419a5449da32dd12ec04bc0d26a19b819bc172e0cb106300d1da1b881bbe06f403a2812710cb0851c024122d780bc0873446df038581cf615c342828c5f865ba18c00e180e7e03a481d380a0a0cce462f867a8200a2f1d196e86e1037a01d040e8a17f84413212710cb085ee03371968825121170232c24ed0aaa9a19437101bd0126e8977025e015952a0a178212768555471b81cd80aca84be0bc10c4e045312168a910da6849da1555223819ff437101bd02cca093744bb815951c6c8e3a437001b941cbc0e6f02eb05e082aaa32dd1c6e07492b63093b42aaa1d151d1c86e20372838dc0dec5916127697f84caf01b88093884b132ff0a9e33af093b4743a1d151d1c8dbe037101b940dbc0dee039881cd80dec049c449ba12c4329e4a6a0c7496ea0b7b054e521844dfa0bb219d20c8457a2080284310925063a433a2498c6cfc2e7c66bc24ed0938851c032c23a1d1b7c06de06f705584254c2edc16f485ac0bc10401449da1c691c6c8e3746df01b800dc406de06f701d000de80745024e224dd0cb099680413212280952847c047d064a824e266a049bc43084674558408f812a612769950204f0cff0aab0937437aa371c0e084af6196e8660255510e00bc309160246194c84d70826865ba1be01c6e07490cc88cce8200a24ed084208f708b0959e849da1555122c05510254a12c02b2c1005127684310245012a5096204b00cbfa1b881c0e073a083689de82aaa32dd1c6e073603a481595223a178208028bc74c80819650cb08bfb030d041b532ae07384413236f81cfe65a20938994f126f061a0cb3047e047d864a8200a24ed09528492447b81bc52c1c209a20da1966178e8de6437b236f80dca0738074717f585e3a1b790dc88dbe037283a1c1cec5fd6122c640a0802893b424699048c8108268200a24ed0aaa8cb74c9022cfc326c0826424501234095284b10258017810aca8679177506f64c94a1b940c320e8e0cb3093b42aaa32dd09388937423f023dc09528977025e015950bc08cde0bad0bc746f321bd91b7c06e5039c03a380bea8c370cb3093b4a76186285e3a1b790dc88dbe037283a1c1cec13aa0cb305a1205f07450bfc2186432cc2a582824100512768e8f43a4a1d291b7c06e20372837980dc206fa024e224dd104c8917047b84a98200a3a1d0e8c8e8e46df0371c0dca06de039c01c100dec08264b232108424e453bc275424e90a821014432101484152e0a2e423c84a2845b0598849da1b790dc28dbe0371037980df0049c449ba23e8122e12a60800893a47ff811b811bc08df0238024fc0ee00781078321e140f1004020403824f82fca0efb45c78590c0aaa8cff05e325fc00c748d9f436821b451b4c8681068301a101a1e06a20358035ec1b0e0d8f036481b340dac0db70352836d81a2e0d26068f817b50c04185f0c5081db9315018830f0115f045e3a297c0a62077643ba21950c06c2f19196c8fff04930620c0f009882065fa1768199e188b03bb25d3509b4060904dd816691dcc8458061d860812210277a196e86540b93a5fe10aec06e20ba5a1d2492b42bd85b7c24ed0aaa8bc64c34a15d80c12186e033a215280a980776432a05d2d2ff08bb7037101be01c6e073603a49814865b22eb819ce174b02930776830525c9c0eec89b7021f022984674123441341271222284b1227d0bc6465b23258181e18124c2a85ffc30060cbf4667982982aaa32d9167e18444326019c40eec859a445d05fe11dcc84f0037102a7c1c6e0565453f14db849da1555196c8cb7465fa333c0c4a18294327016d90eec8bae0bfc21b881c6e0e5f039b01d240bc08cce42e6815440aca8a7e04b30335d2f6c175a1ffe078042ed0166908b008ba0773260810dc45fe212768555465ba1be01bf40e37039b01d24199c8aa605db043880aca958f09530bc743b7257c10a620774461d819651d0e874646df0371c0e70070402faa1358b23416d9175c17f8488985e1865ba19c02ff086e203a484445246a44fa178e873a03a2817d50cb28bfb0cb105f546df07388bf5031d90c4a0bc649f3a5bb865b42f191b3e8681036493e78219082682aaa2f1919fe17d002f6a1b251b2c868103420367c1b5e16f918ed0c5724170bc7470381ce80e8a17360836817d5194e19660aaa860205378313818ec8d9f436821b450d020d06034201a880d600d7b06c38363c0d9a06d5036b01a700d4a06ae036a036d80d72062a2f69179803208658865b25cdd0b920aef0911a2c190ad80efe4bc581e010b6c972905b7a5d14175c0cbf464b01dd92ea6077442a085e600cb0864106478335d0b9a10de0bc1093b4743a1d151d1c8dbe037101b941bdc0736037b01781126e8ba624690b67043d85dd10ab01780030525c9c0eec89bb0297013c0b6f432d9192c175303ba214b80eec8c9f43388166908b008ba0ba20ee685e3232d92ed01755464b018202ea6052203ba2327d0cb80c872a750fff02ab05d742e4e077642a602a580bb404f005972163027d432d91ffe067202ed0327d165c8a9602c615ed8b938291c3bb4192411fc0658424e23a390dca1bda0a4c8aae0a4906540247016f9126e8e5746df0de683270b6f82aaa2a7c09c2102d4371038380e180e370282a159509e28a8e080891868b99076e85e3a591920da06000cb50aef2e61087a125d087a24470a5f0a450745488985e0855715f083822371c3a3415e4192e2dbe178e860a45b7813680f0086540247024dd1bcc86f646df01b940e1a0711039c03a3814ae85f5432c2192028942bbc5834176859741a1068bc174866fc4b0c232c4a98364c1a30232c36bc65fc10012a728419119d16c50c7506804683a1a040d080d9f0a468c7686b7a1ae52dd48681034201b240dac06d12cfd063a465b21898af4c1a012de4341e15de17b60ae049660d02068406cf836bcb72436590d080daf2bd30681242f0d6f435ca1a040d0806d603688499431d4408922be24de0d4a27da0c540c572d8d16dc026915a085e3217e40bf8482a0802855545e3a12711bcc8de7437a236f80dc006e2036f01ce00dcc0714071b820990bea856548c108478b4b0cbf85e321619262816160bda8629197f089f046721a310d1c8681034201b240d72040045e3216190b0a9048020c817b5119c8606068fa472031d452d446741a040d0806c9036b01b44b3fc2f19196c9696065fa19342d3605ed4365234180d3c06b104df85258623815b418ec91c4421d153985e321b591b5e868103420367c1b2c451612768bc743180177012f615b8027895ad8507a141910be22fa0bda86290c750401437701c082070120a0c748bc6465b2315c0c540cbf483285ed85370555849da599409528dee437d236f80dca073403a5017890bc29641196f0bc74b2f8cb7849da3a1d2cba44fe09c817d6080286e1037a024dd0938848a20bb0c7e063f8658849da1d151d1c86e2037281cd80dec05e1425e09378200a44f90dc40ddf037a0381c0e74049c424121084b23419610cb28bfb0c95162b197f106d13bf1503126f103709390a6f0aab06e20e8b05d205af033390cec19620b8a05c91e4d0aee2c59093b44af95d5849d232d9160c8d6f434081a501b0e06d60251232fd0910064d0b7116202b0f062518ed093b4921224dd0960157b465ba1bb5225a8dc7066f1162895c8b068200224e913ec84f8422484f0849d21265093084760251212142ba087f603fa92658278838581cf656b60dc036fe0aaa8cb7431802ae819bc05e2439a236f81c2c0e7b24b1064a0cb106e2070392bd82aaa32dd154c0675033b014190bc290e01c2d0555465ba2a7c0ca456d218ec863a462393e7848785258ae7876e824295b38487892f827804fa839a05e282aaa1520adfc315c65fc173866bc32d91a9e06d6065fa18b00a9c281e1274855c454b015340a2204a2423a8a2e826a05f58200224e908dc08df145d04b10ab1846c849d232d914ee1446234024ea0800893a423702378497c189027cc17850bc48bb7278b0400449d211b811be145a196e8e8f03a6959b853f855c82ea8cdf834095af849d21a500d6014c70945110208030555465ba38dc0e9215990acb0540094506a5297b0cce45538565835214bd889f871a8507a1415183e317a0968128a1276855548af012a50aa411512a0f0cb646a781b58ab743138905455d836b42f1d1c0e073a2441067a199d0d060d250a8f199d0555428712e18200a221810fe209a0a9a55b20e921235222309660acb093b42aaa32dd12cc0548092b05e084f30549847b8826865b22bb8160c8d6f435ca1a040d0806d60368832fd18ae18ea1a0c1aba080288d7423622178107c209a0d021ab6196c86954697a34181a1e06a8036c832fd0c58432a196c88b70280a353d0d50868106830367c1b5c477a0dda921d0bc50401449ba12710914404a14fc5536199c85d20bc1093a465b21898197e86d6436ca1a041a1e06a406978128908a2054213df093a46cfa1b410d020d06034a01a940944845120110ecf03c2048a10fe286d14a9ca1a1008740adf035c8586853f8a2e82002367d0da28da6434081a101a1e0680035c8347ca89c1b591b5e86810342035bc1a0e545e1b3e86d1434081a100d0006b92a2f068e08cd0d0f068f84658245011784bf417b50d9286cc43408343c1ade0d0e0861133982a611a283470114446741021218411050b0b064a221d093b42aaa44f90dc406f4049ba12f012ee05e142b2a39bd0dca38ea12ee1596178e858843060b16845b84a2849da1b790dc28dbe0371037980e6806f8024e24f802f14127122be4446167c4c1e0dc0381a0a20291a08008435021c840886f321bd10dec8dbe037101b940e700e8f039b03a389d7c100112748680034a04b4820444bb88bbc4b9020042298189c13ea178c939704eb24b0d0c7484ea42fd030382f6c1c891c8e872446df01b881b8e0738074781cd80e8c4ebe09080a970a450b3e1f750694434b21a040d080d3f06cb04e5c4eb4189827c41001081090c549de068085e3251390c0a509a0800893a483b0255808108486092d14a2434621a351a3e868106830343c278286a506d30227c2704855909f508ce422892f88a4805249113e08ce4346234790d020686034a01a680d5406b0036b01ad8a33c1001278651261a0e94774342036bc932c3d19187652220dca0e7620db040145e3a132009920f46427722e3c0e048e074382236f80dc40dc7074781cd82222874627bf068043412341d0d0a8681068301a100d0c0d67069b01ac40d2c0daf0356015710a2051860a2012650a30855c85e322fb80c5a18e612748cb642a102a1809448cbf4242022dc148e867109750bc6430289bf8346234790d020686036b01ad824ca15720800840844dfa1a091a0c1a7a1274943c424304f210d02068c03488233908cc8496422c8255827a0128a0800893a420421a010d048d074342a1a041a0c0684034301a301ace06b106d781ab0119c92650288015710a4484ac2785040045e3210210d0086824683a1a041a0c068406cf81a781b5e09bf49328303831d446ac24b42f190d008d07468721a040d080d0f069f8367c1b5e06cc04eb249940bda85fa18ed04004364a1b310d020d0f034603438119c8450081106804683a34390d02068406878367c1b5e06cc0932914585e321a31258686810623917985e3a1b9127bc86e5061b818641cec17d60b3c4a160c5417b60d0086811a2d0bc6465b231e80c7c291a096212a6249c17860dbc86e148e9a36f80dc40e8703a484938888c1001090c0484020424315277c1a020d2a8696468301a100d620d57278d068043409198835501ac00a20148a09528bb6246b09ba08110484218b139d080106c949caa1a0408ec48860d020451254f11640d4104510945040045e321314131c4b5e0b8205c21fbf0cce4272019489d442f1d171e05e242f0a49390c320c370beb0caf432405f58200a2f1d196e84c802648265814768a56464712688340048c4204412610932848524b906240bdb0bc6430a9287849d21b251b2c8681034201a440d2c4dee2326903f25dd0cb64364a36590d02068406cf836bc20c611a221f904cc08110bc6465b230f8187e18e615be161a11de0adf24bd04a2424284988200224e9178c8ace0567815a41d740ef603e601e411f748fbe443d02c1d1ade86b9434081a100d280d8703470128908cc8485025c05b682870f6782bd04088200224e922ce88ce422804d44081090c54341212d409700d0603620b6e8487015e808b20b6f483ca1b111a0c1a560d22916c25dd0450045b040887d324ce43e8c3b3c0ec28ec6488021a310d1c8681034201b240d7212ee25e7040042c32161525e68adf02bd1040820024c9d0d02068c06b78459d119c858642c2a10a80832045c218b093a45e321a000d2806c9036b0128924ca131243472347d25868684068781ae41b4c058642c2a18e90bf206060bdb0400449d2459d119c8459025a810210832082f02c32462849741d400edc1177495a12ee834621a391a3e868103420343c24240d2606d301261156c18e608cc88ce483b81168113e4316178c858642c2a2b780af217b6178c8616030a05ed820021b250d988681068781a301a1c04664467211688c1c1001178c84c604c701e650c5a08ba050321199254a353e189c08a60467213e525501a3608b2128a127486c946cb21b310d020684068781a440d2c0d0e02512464c090a24ba0c5a1ec20d188d1f43408343c0dac0da624eb040145e3a13200992275e24ca919d1adf06810d2904a2422e04668364a36590d98868103420343c0d180696068710ab86672175494d41b9437243418352c1a30467411950d021a3212ce8455251f0bc7465ba1948194e0cce42faa1d250dc41cea17741782196e86de4370a36f80dc40e9603a491f285d302eec0b4a16f20c600967422b05a28379038980a548a56432a0490861705ed822e04a28627022982398164a1e3c0796079781678114c0c4e02c9235d91aee8681068301b580da0126518ed06e20e930cb74888a17890dc407344887236f8191c0e8f199d05c905c7879283290cce83a48cce82b70408865b233dc859c1a046dbc2ebc25d41961149c147a08ec12660b0c918a0933090e047790c58270850582bc0408862f050686778bba85db0cce86270c7682aaa32dd0a8c051c06672194832c432dd0cb486594336819d86674257825141a040d0806d60368832fd0c4c31da0938915f205f04d60beb06e51ced06d644fb21a0435241005127686de06f70209908aa12a60baa333a122c12a623281a9220ea24de08008bc6465b2353c0d9205ed485901884235a281e178c8cb6461f030fc637c2e98254c452063b41a040d22126613be917f061d05f586e38e6e82f124384667430d82fac1785176e12a60dac468a13ec8c6f482206a582140408849d21a501a9e06c90251242c80a9a46720c4a32fe241031da240e155623481b421c3c8e1f46df01b801bdc0e8f071b042148d2c24e9196c855604ab82a1c0932869143408353c0dac11900a0504a2425a88c7866f8cce865b247a4197e854e0316015710a0491941acf093a436b21b650d020d0f06b3834bc8f0c15082ae412890a9a15720c4a335e18ec90632345093a4368a36990d080d0f06930347c09328956119d06de4370a36f80dc4073403a4906f88ce8cbf8467235dd1a0c1a3620b81a321a1e369a2300369a16760c4702c32451c63b432d90c5810b248720cbf86a781b242164281e0d02367e08008836020c8126522ca233a0af4090e02c2216d9208a35be1b7e86e00de306810d2304290a0506b60ab904840945093a434a81a700944847509a510070acb0d06035284f883130cbf83408680825b055c82042241c25141a0436b412d4503c1021090a04740945069109310cbf468786d986830dae83408d4f8200221bc10ee10220c5832fe178e8bfe230f0400421a010e02044349d0d0c1aea22d01b4617fe337e13ae850544fb84f1844f8408826c026bc2a4c343c68fc2f1d13be860d13af0b9f12bd047609450b3e22ef06c90bdb0aee0b0b109a0854842ad0d188d1f43408343c0d9206d606d310c882f6a1a04364c21e822ce9165093306841a4d087a059f0466869321a1034741a04358439b82f141b880df012a60dc41bd20aaa8cb746f721be91b7c06e5038d01cd00e94056542f121785174e447612768555425f044710aca8ba7071d217890dca39be0b0a86d1434206b982f6a311c63b4275918ec86a0434206d1882104a9849da1555196e86f8071b81cd80e9211114254a1785097c05dc02b2a337866741b881c6e15962240159612768cb746eba1bb51b7c0dc706f703a3c1cdc04a94667217702f0c1b8837642a98667444390dc444460cf2333a12768555465ba1770097c0cce42b2a3a3d1b7c1c6a0dc41cda0bb8333a0e6c0749080385e285e3a1ce80e8a05f5432c2305c32d41b88703c10010810842a08cd0a96052f8a47843f01108413410011274844902250464865b2418c216631da12748451025121a510d0206a406cf813e10ab231da08a4128a178c86240313017b50d928d96434081a101b3e0daf0831906886cb21a106d7c431c2aac3a3d1b7c1cd20dc01caa08028734482da36f810fe0886217f0bc6465b21a0121a042a6178c8cb6434a242690d020c3e061f901585e3a2fe80bfc196a0a9c140a1b5c1063217d09170553897e82002401449d4265c20e41001086c411a0c5a410e0dbc209a178c8cb6485c230fc21649065197f0bc6465b218e10c748c3e033e0cbf85e3232d9187e422a08008bc6426302638280c1001213c41a6178c8cb643402341d1a1c868103420343c1b3e0daf0366108f849d210e820ec107709450bc6465b21a510d2c8d2f434081a101a1e0d9f06cb01b6420c60cbf433e041940c748c560bdb093a47ff81f54251441b4276424ed0aaa84c0026104a986f721be11b7c06e2074381ce820da196a113e233a1274906a196d08b708cd089e119d0de6437a236f80dc40e8f039b0401c2f0c323c2fac2f1d0c38061a0beb065e094510610811093a465b2128065fc19f0188c31da19ee062c0c75045a021b04668316822e82ccc11f841341a046bdc2f1d0e68873646df01b880dbc0738037a0381c0bea849c430d040f44ef42f190b0c846642fc818e113fe13e2087405700b0d043a081106811b0f0d060da10c4e0c710dbe1bdd05ed420421b311a1e343a08028bc7427281834104c842113bf04b10bc50c3613bd0dbe037101b780de808264246893783a48401c811410050de80e070813a12710842275e080286e1037a02099091824de0dd806f8039b011b111ae893b42f0a178912f604b209530d7b43408d7686df06de86cf863882a0814b82ae423ec413424ed0e04870446df0371c1bdc06f50254a245849bc285c4f7c1555200232de081084a24683a1a1034b433ec19fc333a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18123 22218 == neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18123 22218 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 77, 79, 90, 113, 120, 169, 206, 249] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b38 b39 b45 b56 b60 b84 b103 b124
