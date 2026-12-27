import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 4496384003)) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 22541129293829) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 112711552868493)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507017) (leaf 119307280490633)) (.fork (leaf 119307817394313) (.fork (leaf 123318403422882320981606548) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52231030431771) (leaf 88521357615247))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 125132013540254747425161358) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 127005338443943) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104984289417) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 34637770743823) (leaf 34637770711055))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605737)) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (.fork (leaf 106114751783085) (leaf 132504104607919)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573461) (leaf 103915996881045)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841239) (.fork (leaf 135801968418967) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 138001394393243))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 8657575999))) (.fork (.fork (leaf 4362575929) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042086981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125907840311429)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 56630687948871) (leaf 56630687883271))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 137221566992414602499211398))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013001)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59928820162573)) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 53331750412365) (leaf 53331750412305))) (.fork (.fork (leaf 53331750395921) (leaf 132505178595533)) (.fork (leaf 132505178595529) (.fork (leaf 132505178579145) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 64327135158293)))) (.fork (.fork (leaf 64327403610133) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 134704470204565))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 52232641470535))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 66526963769429))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70925010280529) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15369789603) (leaf 15504007331))) (.fork (.fork (leaf 15772442819) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (leaf 134705544192165))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 147498100627510491568734376))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))))) (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567638062)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773255855) (leaf 132507192107241))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 141303419363561)) (.fork (leaf 132507192074417) (leaf 141303419347177))) (.fork (.fork (leaf 132507057856721) (leaf 132507057856689)) (.fork (leaf 141303419314385) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393857718) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8523833451) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4210967))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (leaf 4309293))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4211007))) (.fork (.fork (leaf 4292927) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4276549))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4211019) (.fork (leaf 4243789) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4309357) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4325753))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4424073) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (leaf 4407727))) (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4522423)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4407751))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (leaf 4506085))) (.fork (.fork (leaf 4407783) (leaf 4506087)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4424181))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (leaf 4456959))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (leaf 1597579))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (leaf 1138803))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (.fork (leaf 11678146606) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (leaf 1597587))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 12550783022) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 136351656640566)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))))) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 131955623329876)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))))) (.fork (.fork (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (leaf 1794163))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e315d48338a5f530bf50bfa87afa4f5334c107414eea6166a0e8295d4c370c3d461f6c91d4c2a8c19a53da98fc38311c13d61feb0b638231c6b8131a98bfa82cda43530bf504734faa617ea1f3e9754c2fd43edd36a9860d8331a4d5317c30b588338c1cf222a98fa38f2a617d608ba9654c2cb415c60ad105d985ecc14660933048582d2c1456174b0bca839541aaa09ed06de831b42fc61fa90fbe8354c3eb13129859682b8c10a229c9056885ecc12660d7306058292c2e9608eb1b2482734199a08450bf182e241b7a09930f4c82d54136a0bed14644cf261aba0c6c91e4c27ac144d3dc9861187e4a5b93084505524d72612660c0a92e4c5d64184a169894e4c20041796082b051987ccc18660873056885b441c220ba104c04f3263ee20ae3064282a14154938c98494831b251930e29050a4c326126a0b3e9064c29343f253f49861487ba25e930e2904c04dd26108a09110b4c4ed265f021f0295a4c20042f222e490519830cc130217a10bc68ce241c5a08730f99820aa5c930bcb1b24c5e341c5926498400825ac16d60a33059982ecc1a660ad10f6885e446091284985d08c1262f4209809024cf30418013f8995c487e1a5f130b1d0fb64de263eda0915046a4ee2617d61fda95c4c27ac2df533898588828e43da13d89868887b425b130a4504c94d62612f60b7b04f587fac2d8e0c4713444fa261aaa08c1050a4da2614a20d409344c260c79020e829544c2b8c2da61ed30bf14f22617660873051987ccc12d6082b16f8834b241130c0105b0839841a8137098b718338c5942204104414cc26101a3e909184c20043da216d10ba08388413013909859682b8c2d5a1ead0bf14f826191e0c3d05ef4d8262e6e0a3d063b4e82610020b2d0fff8239419ca16e50f728299c10ae0a57043b829bc153e099f06cf87e7c18be0a5f0f808abc247e31eeb04f58246a5be30ae30666897c63f1a17e29cf8c7bac2fd60a1b04f587fac1c361f8704e38221c41012af1860082b8c14e208c91b3882b4c2da61ed304e985f8c1abe096b06b587c141466093306658272c123e0a6106b0820f41c1a0d411f4887bac3e3e09eb0ba38e6826ce328211a38889c4123d2a7184ee823743ed9227186008a4041ac228009a38c30043ee2243112a0835043dd60deb0bf58286c13d60beb0ff58386c18b61f8704ad85e6c138e08871da08b00455a22731049682f2c10560a330f99839cc3d960873048f838344b220d5f0bec833d415ea16d10451831241761273185a68247c7a6208e11198c38e43e1d3d31847883834181a0d9504b8835c41abe1f1f0fa688204134a1fa51ae88a8c615c6096b0bf1836341a8621209a18cb8841b6924318532825941802254106a08247c5fa31eeb0bf58286c13d61feb070d87e1c138e088712c84d74614660bb305e585b443da20d2d05c882044151a17490fc487c2255a30c011a6887c7c7222234116004d3461802254106a087bac2fd6081b050d827ac3fd60c1b070d8326c2ff61f870ba385e6c138e0bfb04438ed04580235c106af8247c11c21f0f071c8d64413620e711428828cc3d9638811a4887aba50a30bb305e587b441a5a0a8d059a8820416720d4f058882c7c1c2a08b504ba4d6462d62177092c8c2cd44101399185998a6463f661fcb10c8cda441a593e91850d8f004752136918fb8826243da13a918f7585fac13d61feb0ba38271c6b813491845187bd249230c9b04cd827ac1c3616c705638d7025e230ae305e585f2c1466093304b585d2c2fc61f8d052a4d44619262511852985f8a72230cb510884a4461b36311184f587e1a42230c01047885cb42dc6091f0530823841ac21f0f06a0823243dd60deb0bf58206c143609eb05f587fac18360e1b05ad87cec12f61f7b0fc38391c2e8e17c7046d826ec168e0e270bcd8271c2e7608871f308b2841abe0a0504fe85bf417fa0b3510408dc042e260da30fb687da4134a1fa51b9087c4c67020b1f0f578245417f20b950fd887b543e120e4d0baa4f98664c21735058f8dc845a421ebd04414c9862e5a16e30f8183a0c167209a50fd28dc84163e087d053e87db41352171317c08388c1af223a1853c8e884157209a305668334a73430ce304718390c12460db505e6833d26d431f870623827ac3fd60d070b638231c72812ca18f7585fac143609eb0ff58386c2e8e09c704438e5026e430b3906a7823241d1a0b1106968e4841ca92d218746834b414aa3921994085f2a52430a3304b54c4863e660e6a9090c36d41a5a2e218565824cc2f952621859987f2a74430c010478832c43e6230c09e10c37d4658238209a10c27ac2d8d2421859a8247a704320211410c2984123d30218f6187e4a404337c113a04ff062e2616c30fb64df06678222c117608db046b8133c1860085d1c13d61eeb1aa04d7062e5a16e306718238c3d860dc31f60cae042e252ec191a0830026d830c0104438386c143635409960c20cc458317f506af4f30614c20d6106a04d3062e5a0ce304718370c508130c18f84835042f362f418ff585faa6e831fc50fb249d0617ea1f1e9da0c23c419920ac90f8448d06138e1feb0bf58d5061a82254186b08247a728332410b714a5062dc61f870623827ac3fd60d070b638231c60812a41843e87db2648308e316208f1062ea617129620c5cb419c608e30b618a10610ba1f6c9820c338c40832f8106c985c4a5f03172d06718238c143a2b81855187db2670308a310c0828cc1796086b06968318c151a0e430fc94860615c61ecb04b5833d44d031f4d0bf14ea06131a17e29540c28cc17953281849985d2a450316fd0fb64f2062e5a16e3043e829f46401388184788a2063f6208890f84482061306370107414bc063f621f089b80c5bf42e5a16e30fb687ef413fa17129e80c27f414fa17129a80c331417521f589c80c7bf43ed929018b968377419ba1f6c9f00c5cb42dc609830741831f41cfa32018fb682bf42e253c01870d8221a580316e305e987f4c2e2538018fb68a0061a82300184438386c1435) (ReplayFast.packedGroup 6 0x2c959ed285b1a692b16c70b89492562e5a16e3168a8234c15fa0beb1a4287db411760aa91dc24ac563e120825115285c4a7a2b0dc50f844b4562dc617bb042387d9411a60882988acc4841be52115841287d927c2b0c650fe982f4c2dbe321504be85d7a642b08f10b718a39467ca0d8505c285edc1cde1f6f05b7883941332083b0ff5832ec2d620c7899f2c5d7c2dc60d1f053b8377c19be36e49cf2c38d4534a1ed098f2c30042e5a09e505f2823526dcb17130b638371c13d60c1b0bed87e1c17b620e504cc8e3967cf20e189472c23c416122e649072c35bc1bbe172d05548859413d61f87066f8b004138e1feb0b8387db41a6a16fd06414c59613223cb890b2c5b1c19be2c009732c300411e20de10bf085c24122e0b9916008b196684217da9a32c391450ca09eb1fd24a1963dd62e049832c266419b21f649fd2c5f6c3f0e09991f928b8141c3217eb0ff58376a7b4b09eb0fc3834d4130525a594d285b42734b0ddb070c4a69610e61f3304158f22412592ea591e487e1a6d4b08471dc482662754b084d06118b6e47b9122a584268f722794b097d0b9a8260a694b17351252c385412fa2b189452c32243ee130a59dc48211a414b0d8d06964fc9619b617db1b1c87fa24e4b0b2d057182e0c2f060c629192c7e1c108e0c4704f582fac3fd60d3b045d8231c1cf217630f5182ae24c4b08f10b7185a942f8a1fc50f8485c4c189a30209212ca0943ed93825865485e62504b0d070b83827ac3fd61f8704e38b00415053bc5961c87b1a578b0ca9074885e62478b0e5106a04f716165a0b9f072f831b24b8b08f10b7187d94637217c50b8987c241c9a16c30fc94eb166e8217129562c7b6c1c760a1906ec4f3161c320b989662cbd14180134c58b96838f43eda2d9905c34c31617fa0bd89062c28cc14553f45865c836e25e8b0ca10fb44dd162dc62c01168c4ed166f0a0a6a95a2c2b8c1d1a0d2d05e587f2c14660b3304b5829ac628b0a6307318348c5c8b0d430bf14d916580220809322c5d342e2a0cf49522c5cb42dc608bd065e8320a588b1eeb0bf58286c13d61feb070d87e1c138e08871f004de1616661fcb11344ee1614460d7895c2c2b8c1456092b051982ccc17960b6b1f424e61614660b3304b587f2c7d0b0d2d049682e344d01268585318ea1618660a3304354ca1618662285851982ecc179621909a42c341c2e0e09eb0ff582eec2f363f059da087d925e0b172d0b71828741b260e229582c28ac14660bcb11344f41613d60d3a9682c7ffc2de6172b0f74837a41652175c9082caae418013e05842487c225c0b0c0104b088ae24c0b0cd30f7c823a2540b1f0506714c8162dc61f0518204f0162fea0bde9602c24d43fbd3405849a82a3a480b3c390fc34e0162fd62805900c8b002600b17b31940835527ff3174704e38221c2e0a37089dfcc8ee440912bf98fa187ca267f30a1d0fb648fe62f8a0bd89efcc7ccc10e63d889afcc5bcc2e5634590bae82fa263f30c6d0bae828ac1466172a9b7cc7e14193126f985968e56417d12af985c68264a65f30ba3072e48be63f2209809e7cc2004165a09c91dbc493e6165a0de90f7487bb43e5120f98b58825d27ef30e3904c74bde61c7217369bbcc30ac1966084a9dbcc2004165a1ec90f7485cda7af31f911c4c4b5e62e5a16e3065e85b7c2e6a204919dc8320a7cf30bfd069a8320a6cf30c01047885b8c1bc21fe10bf38245c1ace17130b9a838542d8e08d504f587dea7f73093b05f587b1a6f7317130fb68e5a4138d2bb9998c8235267731f8711dcc27ac3dd53db985fe8be625b7308270bba896e63fd608069cdcc5dc411420d4098dcc37f43f8a08830fb28291c1836087a9d5cc34d415a92ab9865087c842db122b986308350279730c4d0fc44b2e613d60d071ac4492e614321ed89c5cc25ec13d60d070b638b0046b112f3986478dce618c22739860085cb41ace0d57068f829dc2dbe0ddf064782b7417ba09611c00484e610021ed1051082b426c730883046c8266274730883151cc39f42e25323984b487db244731eeb06a04f0e613d60e3a961cc2fac137534398fff87e3c11c21ede941cc2004130208610619828cc3d6537d9840082cb43da20bb30bd987ecc146609330599830cc16960a2b0ba582eac13e60a6b0bca8d56449b20c6d06ae837a414d2098106948a36249b30b2d06f68d7a251b30801059682b8c2e5216c10636835741bd2099d043182b0c11260b8d05aa4d566165a31591caccd1647cb1295994f48e96262b31ed110f482fa27cb30b5d06364b96618021fc10410835e274b3284904004a96615720e78992cc200417421ee9162cc24842da13459942c82cb248b30b910b6c4e16612d617e2942cc2fa4193a1ee8902cc2dac55113f99849882e225f330c010f908328417b13b998b71827f42e26084d0ba28f7225b3309eb06834d66668422c0092ccc34b4125a2df1124c87dc415c61f8d06c4826242fc60ad104a98354c18a20d590b748ffa249330cf10fb84e26610020bcb0415828cc3e660c33043989c6613023b19860887b4256330ad5198cc260c463308fb05f58211a5a33171304fe82a0a4a3334210ba34e4663da216d107088f1a242330a3304b58aa225c330bfd1dd44d8664c420d2c930cc5cb42dc60dc30f618c802443316e306718238c69821ec30ba985c1c2e2620198ff58271a7fd30c330699828cc16660d8b05b5895a267d3097d04cc48fa618020dd90b5087b626bd31fed04aa497a6154a39e985198362a53d30a3306194c7a62d46171290f4c7ecc7dd30b3304f94bba6126608ea9b74c25ac4c920a33070882ecc78d216d09e74c5b1c138e09eb0ff585d1c2e0e30689874c34d44d1120e9845a82dd27ed30ba9066287e1414521ee915b4c5bcc13e60a330599825ac2f162569954482a9272d31feb0b834a5a611e216e30742836144d512e698be18338a6cd31ff9066282a9274d30ba9066285de264d30b5d19e4489a62f1a0d2c9e34c20042f22098106198e1a614660bb31ec44c1a62e5a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3304b58260455120a111d214b50e1002394305964950e3ffe35f89ca1c2b943dca086f064f886027c870bc3073c4b90e17fa09d89b21c5bf43d460e5c9d21c2b8c3d9a088906c68211412620d9105c48eae41ae6094d049987c4c2f9617e30fa6828b277071f3b0fc38391c14f2253d04c14b60e1802172d059c8391475060bc90fe4833dc13ee0c0f1ff682662750708f10b718f3747bba28830b86832343d3e097f12464a20e1802172d05308cff41bca0be5072b8257c4ada293d04c882414720609eb1d068980a72071ecd0fbd8281c3f0e17551e5287f4c1299260386cd834ec2d8e2c011e528211c188e0a4705f587fac183608fb070382dec10f6175505ca87d941ae22b8c99fec30042e5a16e304828bdf410860a43049b8204c4c7a0c83181e8ebf4427a0e789d7ec30043d9a0cb106a087bac13d6097b0fbd8281c129a17550f6a835c417292f7d86008a4f45cfa263d1e528b0042d8e09c706e3827ac3fd60c1b0bed85fac17b6304d14264b9f6180208f10fe8830c410120e09073c831e415522fbd041987f4c58020e230b63827ac1c8d2fbd8b9685b8c3d9a3ca50fc38211c188e0a4704f582fac3fd60c1b0b8d87b6c2df6090706838261c1a8e1fdb047d8381c128e0b7b043d87db457ba0ad519da8325419220b95070682dc41c461f650ff185b34106a0d51056c8271465f1253d841987f4c1c45293d8f9d8dfb41175213d8f9d8bf7413d60e91111c498f618021f870423827ac17d61eeb0fed8af141a81243d97bc8f3e2707b09d50ba44a0f677f21f7a981ec26445fba1f31073c4bf763e7629cd04f587b6a77bb3bf90fc34af762dc61ecd05c9825327bbb172d0b7187b34157a16bd04898304c548a084705f587f6c11f60e0705cc85d541322094c9e6ec300411e2172d0b71832d474ba096d065e82af42d7a09130beb8a9143f0e084704f582fac3dd60d9b0b7d87f6c17320e9104c8835043e120a95052885f5274bb0c010b96884741d220991148e8fe741bca095f143a825ec57ea0b7a9fcec24146c1a0c0104788bc743f0e08470623827ac17d61feb0f758366c3db616fb068387f6c11760b7b114e835043e1220cd174648a76180208f10b9687f4418620c79055487db4181a0c9505ca4bc76794a0c83160085b1c138e0dc704f587fac183617db0b8382f6c6769291d8f4f825fc5519211d847885b8c443a170d0f6b87a7c494a0965198648876180208f112b6883b43fa20c31049b8241467da3fed8bed87f6c6fdb09eb05f585b1c108e2df499f6c5e64155221ed04f587cec3f0e0e7906418308c40e921ed8b9687b6c1a0e16c7102687db458020c831a528d624108e0beb064a822ec172a0c75073c483b618023ead1b3682594794a1f870423827ac17d61eeb0fed8e0941a81256d860085cb417ca095f18f28aee46b321f7a9b36c300450da17990654835043dd617eb04f587fac3f0e0ddb14264a1b61802172d0b7185f6c3fb6083b04f582fac3fd61eeb0b638211c19760d411e5287ac419522c010421835e27d5b0c010420884b4765a3c0d1e528211c77121f8704f587bac1b361edb0b7d8341c2d8e0a2716008b1341b4a274c9d96c25943d4a3ca5162287e1c108e09eb05f587b6c1a0e1fdb1866484b62e5a16e304218290c7f9a09650f528f2943f0e084704f582fac3db60e3b0fed82e647b720e189fe6cdb347d9a09eb0f6d8a7341cf2284d0fed828ec17d60e1b06bd82bec719929cd865d8a1343fd6083a9f66c7cec699a0e789b66c211c188e0beb0ff5822ec11f60b7b1c66839e2699b097b0fbd8e336449a0a75056a4c336409a27349066c3924129233b5054a820d24e9b0c01047885cb42dc60b990bcc8d2941c32084d062685c4c3e120bfd056683924106a31d5054a87db42d520d409126c300415420b949626c5b8c694a3055042685c4a509b38e505cc4c1361d220d409026c5cb417321799070c82aa472013b8d84c887e22571b08f10b7187b34531a1f0904a68371417262a5894c6c5b8c13220e4d182a85c4a5d1b08f10b718f03462aa3ca49546c23c42dc6170d064687cfc1c2a248d8baa87dec11f60afb04f582fac1c361edb06838211c147627f49986c23c42dc6360d16bc888342e1a088d064687cfc1c2a16b106068d7d26c1b16bf06068a7d2741b17651da08a4447949220d9dfa8f036580216c704e38371c13d61feb060d85f6c3f0e170705ed89fd6676a0c829dfacb11440912bf584f587fac2d8e0c4716facb004794935f58baa825d44b720cfa94fac5cb42dc6084306218290c2d7e0e150b5882dd41cf20c07070d85aea59eb09c70ff585fac409138f5847885b8c170a08670fcb85edc1cde09ef060f87dbc16de0e150b9a85cb4181a2c7504cc82aa440921eeb050d827ac1c36097b0fc38221c172a0c83062e87db258eb3bf90bed4d1d63dd62048923ac2aa414460d1c943ac30341729307584828b4d240eb172d0b71827f42dfa37b893dac300411e22db50b714ced62e5a16fd05fe8f5525b6b0c3504c18b1143f0e084704f582fac1b360e5b0f6d85bec2d8e1fdb0fe388a942e2609fd139a83a4413220d410f8482b3414a2174904d0820d24e6b0c0105cc85e64686a0e19065488f125a6b3e1506b78359c6269393585cc8c29413053135853b8347c1aae175f04be839142dbe255506d28377c19be3ad50faf4d0d61802172d044187e1c108e09eb05f587bac3db60e3b068387f6c17321799070c82aa419520bd90fb682da41a8131d5847885cb41c920949041a8297419a53ad58b9685b8c7682348506cd87e6c10b609eb060d8386c2fb61f870be382f6c178e0883115285c4c1bfa0afd1eaac38643eda0aa904cc495561bbe0cdf13ca87d7a62ab1f8704238291c13d60beb060d8366c2d8e1fc7043d88a943eca171304128c15413221f08982acc6e45a2a0beb04ed87f6c798927958b588ce54592a369499cac23c45a2a249505f58220c17360a5b05238c59418361f09043d884526d2b16e30b8988a943f8e0d3505f58211c1305) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e30f668ad6c1d060983110c85d1c3e8e09eb05f58341c2d8e1ffb070389a244c320d750bc98353245b7330910244f36e56b60e83110c85d1c13d60d070b638820241b73bf90ba34fd6e1cfa0c7d103a4dd6e14fa087d103a4ed6e17520d5895adca5047b5236a114124f56e165a0ba91fb487ba411721eed0fbc87c7418d93e5b9788834b25cb7080d1e744d96e2e5a16c704e3827ac3fd61f870b838a9041305345b857182e2c18d6292b05524c16e165a096b05b5828cc166616f3049588c6c1bd20be90f538b66e3f5238c89acdc24a417d1259b859682b8c1926094317e14866e165a0ae30b79837cc14661f330515825ac1cd617e307318298c12861f2306364a26e1c6a25a4984dc2fa412520801059682fa41bd20e290fd485ea47435231b8699827cc12560be904948c86a72370801059682fa41bd20e290494831a410d23a1b9c91831b254370dfd0f6c4c86e165a252306364f06e450217d4960dc2d6c3e7609a906bc4e06e15c63d8b11918de2c4bd63cf90b79837cc14661f3304b5839ac7bd70a6307318350c60d525eb840087dc4165a3cab074082f442fa209f10b8087bc440d63e6b0519826cc1d160a2b04b585bac18da37d305f4837a4133a0c690b4e87ea414c60a6b059987ecc2f160aa517a587c6416a60ccd0628833427cd70b2d057185bcc1b16086b06f482a9414c60c4504ce8d1ae18da092b059982dac60d70b230bf1481ae165a0ae310d5828cc2de6086b06f48298c1cc6099d07298350c18da17e3049582ccc16d521ab859687b2c14560c6d1be9837a41b3a099d0f7a48aae14c222709e55c2004165a0ae31965833943dca1f0104d68db2c1a860d8d1be58c4ac145a0bcb0fe5828cc1666096b053585f8c52570e5305314c4ae3ee20ae306a985f8c12d60d6b0519824cc176616f30665821ac15e60de905da8298c16f20c8907348bf2e1cb20cd09be5c2b8c63960a2d12e58298c14a617e30422897a412d525cb85358e72e1666178b16e44c72e18560cb304258b7225d970a7d0fc94db2e1cc60c6b049982b2c614532cb840087dc4165a2b4b1be9837a447a6099d0b7087b8444160a6297a5c2b8c2fc61ec5062282a92569708010fb882cb415c620a30636837a414560e2b0495828cc12660b33043582bcc1a160b6b05318398c1a8617e307298314c2e462c630f70827841602175907344de2e165a1fad04368305c186e1ead16314f62e165a0ae314b98b22c3f5a0b830fc1822b43d5a27251051831ac17d20933047982b2c1b1a2d329645c20043ee20b2d1f0583a041ba217d104808d02c18d60e6b049987ccc11e60a4b0565837cc17d22c0b0fda85ed43fda0e8d060a4f82e10021f711c0585b843dc20e011a058882e14d60b3319e14b02e2e862bf89a05c398c2e862eb29c05c2cb470e62bf3051985bcc10d60de905318267462652bf38571830cc1456096b06c68a7cc1cc6257317224a7ce10020b2d0635829ac1cd60933059987ccc15961fb30fe5837cc145a0be906f48adcc13020a690490831b42e861fed043a8a29419a12b73840082b8c198216c1043a8350c4d01257385318348c62652973857185fdc79f216f304f9837cc14660b330f99825ac3f960e6b05318398c1a8633329c39c20043ee20b2d067287b9418be0d0106568bacc18d60e6b049987ccc11e60acb06f982fa43e521f430fda82a241b692eb385718298c1cc60d430fa1882cc3e520be90b79827cc14660b3304b587f2c666520b3857187dcc11e60a330499825ac2f9633338bf18294c7a670d8d05164b4ce100217b506da82b041a621f289899c363442670b2d05718298c1cc6174306a1831b41456092b051982ccc17960b6b1288828b250670b2d1d6985ab43d5a23d31be9c37cc4ba61f3306a1839ac1cc523d38596837a44a46099d13424974e15c616f306f9828cc3e66096b073585f8c1a460a629d69c2cb415c61fff1631824f41a7a173d0f9e82f9c17ae1ef70f7782e7c177e177f047f8278c120a27630519830cc13660e8b0f658cb8c5ca62de3069a830fa7ca709fd06694b94e10022de3061f88e4c1302385316008271c3fd617eb102482b7a70a708f11a8982b7c492639930444824443e120cd10be285e44165d239387148284417d20a991ae487bca732708f111f185e14128a3e05048885a6419a20c0b049987bcc171617cb06f48a58c5125249386cd8c4447625289384008363412220d2d0668838d412420c509d89c5e6c10b61feb070d85c1c178e31629a89c20043f660873059987ccc13e60a6b0fc5820ac17d20de90731838a413020b21069085ea410d20b2f0bd78271415be23e30bc282a943d8a08cd051682ad415e923e39a428a40453c52de3874682c44126a300515714a78e76c63b4106cd8216c13d60e1b0fc38eb8e178e26889571c24d4671132e3869c82cbc108a09110b4c8302c126617b30f7982e2c19a20de9072c82a924ec7080b1ba44ed8e690a1f65148082eec10f609eb060d85b1c148e268894b1c39645b913163948089a2242c71edb071d892e25cc7091106684d98e3dd60a1b04f58386c3f0e088714808260a58c71f71059682b8c41460be906f4838a46d460a3306c582f2c10d6272505318398c18da0d43049582ccc16d629a38bf18394c14a60aa506c4828b26d470801059682b8c18661ecb05158260418da0b21069085e0c3f061ef49851c36341b6920a3859685bcc1be60a330f99828ac1cd62725063648c8e2e86092907318c45417d1252390918200272470d2b04c0832cc1165212385f4837a41c520a6904c04988e165a0aef0bf78f3241b16178b051982ccc145609f30535831b41bd2099d05314bf0e145a0c6d106282f2a77870b2d0fff8c7e267871fb3066848f0e2e5a1f93041188a026b870d3504fe87c0a738724250b964a70e13023a8507314870e15c6096b0b7582d4c2fc526c38600823c42e5a20490618839e418f20e1d04d44930e1c1e0b3710244a30e3e6e0a9710244830e16d609810599834ca6e87093306b949d0e1002) (ReplayFast.packedGroup 6 0x1713187382b34522e1ea113024ee3e572e16e295c7c23c42dc617c50fe287c241b36085b04f58386c3f0e0bc7151c82a0a5d1f099d06364da3e3f6217489347c366c10b609eb070d87cec178e0a7904e185c4a491f172d192b87db2511f172d04e1829f4421e09eb06838e43c3eda1ea904ee834541af20d1d055d8306c1d0d390f8b7e82374464a1f029087c30043e760dc106bc4d83e13961fab0651827d2541f172d05e18ffdc193609eb0f5d8341c2d8e1f6d1c1d85da417f13ff7860085cb42ee20ca105508258c16c60bf904dd836ec17d60c1b05838361c6c861f6c90fbc23c42dc60d9b0b638c3dc6ece1f08957bc340c684e16a30f518a65a59ef1ecd04a68364415a938f7840089ddc15c530f78b7185b1c144e17130b518f94a4eef33770bf1824c441853377840082b8c4b6e1f4d0b888830c2fc539778600835c46cee0a5106a088fc419c13677860085d241cb60d5b04f58306c1236174704fd8338419c60aa10501820d240ef2a8105164fede163a38c897dbc7ec451cd37b79f6382c5417860d7895dbc2eec10f609eb060d85b1c148e374492dbc2b8c3e9a17e304b5828cc12e60b88975bc23c42e5a33671aeb8aade11e2172d0b718f7ec6cb61f8704238311c13d60beb0ff58341c3f8e08c70fb682f0c2ec616a30b8983514422e3d150fb2494de2e5a0a7d043e881d4786e29970fb682f142d460b071a4282fac1c4e2ad69e1bc5b8c11ba1ea31efd87e1c148e09eb060d85b1c144e087b0b8982f1455ae1f6499ebc366c72ce09eb046e89fea6baf09dd0fb68885c1a0e0d4504f587d942f8e0dc5108b87c2275af0e4307314ab5e11e216a504a28334c159a1f089a6bc366c10b609eb070d87e1c2f8e0bc711528dd126eaf08f10fc38211c13d60beb06cd87b6c3fb61f09070c82d14173129578bed87f6c13d60beb06838211c4f4e16fd05414a95e622e1f08992bc23c4160e170705f587fac11b609bb0bcd87da43e121fb105fc4be5e3f0a0aa49bcbc21141262171105c44ae5e2fa60dd30b8948e5e5916232314194b65e6b4e359a9acbc5cb43eda34c517fd4a65e2e5a16e3043e829f46f712e978b718ca5c3e0617131a1087e1a652f09fd0b518d70c5d4a0cd29a4bc35e418521e989c4bc390c132528978b7187e1c464a09eb04e18d2526e2f09911dc68eae42f3217311f6348c5e11e216e304a2835143e121713148bc2b34475131178b898845e14fa09c3072687e4a6c2f097d04c882e6473860bfd070c4885e40ea39c29e0bc300411e216e304a2835143e12171306a482d2413fa083504d083a5277cf0c01068a8270415a923e78b9687e1c108e09eb05f58341c150e1f6d04ee821f417863b410600823c43eca094506a287ee43e120d1d1873834546d1128e7856685d2261cf16e3072d85b1c2e923767856685c4a4ecf08db04dd87da413f1336785dd821ec13d60c1b06838291c4f4d396786cd85e6c13d61feb0fc385c1c4f4d3667857188c6c60b60b330bf185e2c2d8a2dc89633c5cb43dd60a1b04f58386c3f0e08870fb68277410fa098293d3c5cb47bf609dd0fb64ce9e3ee20ae30bf18394c594d35a78fb882b8c2de609f306f9828cc16661f3304b585e2c3f960e6b07318298c128629a29653c3624154934a785718828c4ba61ee310cd4c29e4d020ae29053c300411e20a0d0be185ac47d220ce30ba387d1c158e09eb05f58386c1b360dfb045d87fec13363b410bb887ec410e21f09045a83504128a2e5905ba4d09e3e0a17629213ce2641a5938278b6a85e52504f0c33051982f2c41493fc78fe588f1a5f8f0a2b0495828cc16660bcb19e3c2dac478f0d2d04968b71e15c61f4d12f84971e19c60d750fa382fac3ff521c785148dbe27d8f2ac70b964bb1e1b321799070c85a9461892ac7848e82c52658f1f051e2348b1e18660a3305d98e1ea698f0a7d072682b52718f0cc51dad4a31e551222689863c24ac560a3f478599881625e8f1f71057183434161a0c2c95a3c2ecc423229a491a3c5bc43ee13d47840082cb41b160b8b0bc5828cc12660b3304858302c13e631071a8382604778617a917834f11e141a2c4795ad8ddec1d063f0713444a11e13a63e8705528e7a414552f87965c825ea6f0f0a1b1e008901a770f09d305528362c2f160a330599828ac13e60a6b174389be2630f1f4104c04861e2f2209809f43cc9a416592e8785968988c2fda0e629d43cff6c16592a8785528dde41a592287840082ecc2de634878b68824841bd138879bbd8ad6c1d063e011f83c946444312f078b8e835626e0f172d0fc38211c13d60beb068382a1c440e1f6c9a83c2cb412520be9067683262620f0e290508822627c0f0cc3043a4b81e1c1a0b17070f8e7c449852a07927c824a43dd12207848a821f417863bfa9a03c28443d3124078f7585fac13d61feb0fc38271c4d112ffb8683827ac4ff71f871efd4efee11da0d1d06148950a47f709051afd4f7ee1d06375b04c14d7ee41f60b17050f8387c166e0bff057f8aa2412d60a3305d985b8c50f60b3f167a8e3ec69f70e831e808260a71f71f8704f587bac498520fb98dd8e6ec60f6377b945d85b8a4ef70a7d1e204edee5cf6337a95bdc38d470f5337b84c187e1c188e36a104f587fac504a16c704638d4ea42f717671f3dca9ec5cf72941043e829f440ea0e82953dc260c57721f871b508265413d616fb0bea4e1ee12221ed0943dc24d47b11307b95dd85d1c118e09eb0ff585b1c188e259095ddc338c11c625bb0fc3827ac6b7716c71a9d496ee6976172c9cddc219c3f2e204898ddc5cb43dd60a1b1b31827ac1c361f870ba38221c1d060ce31c5d8238a69770e8304c18e2ee10ba33f8945dc341c2e0e09eb0ff587e1c2e8e09c71d9dc3a0c13060ce304718364c78812d3b87068e4ea6a77172d1e1d85b8a7277172d0b71881243dd617eb050d827ac3fd60e1b0ba38271c110e3c3b86718238c178609c31f604e0ee2e5a16e30b5187a8c7f813fdb8f8e832743ef137db87418fd6c13053bdb8f8288b6a57b7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96b14c882ccc19e609f3072585b2c2f560a6b3f1082f7c3e0a49212f2098904140269210696820ac3e660873118482004165a73c106368c96412520b29162c893e2d2430a890fb852486100240c106d79a7048c420980bf10c2cb47d0e26f91f3f8298c1bd266218bf68ba3a8c430b2d2e6082004165a482116e3824b410561f3304399a084a8420c6d0f768d21aa8430b2d053487c541bd21f1d04fa5a086ef820800a410c2004165a0d2d041587ccc10e647c106369cf04ef830e210b6855f061122084505c451f06165a17ed0ff6821d4414e1f5eb9e0c2cb415c60a690f8a837a42e421f1d04fa823343e9a17e305228aa1c2f221ec4b4e0c20042dc658c105ef9f3042d8217290694838a42e9e20a7072287d7c1b1a087507218330c3e26171305e285a8cee023426be60c2cb4b9830be91a2c831b415da16ed105387d7c1b1a0874ac60c2cb47d0e26f90531837a42e522e8ea060d2d0471320d2d1463836342ebe1f5f069a8cb1c17be276f183a85d3a9683080105968280410d21ee906f487bb418da089d0f8e836c43dea09f5047c87cd45b8e08b904dc834b410ea082b1efc83052bc83624106d8821a4cc827c4104f959906165a1ee906f487bb418da1f1d047c87ae4117162418fb882a24484d7c4185998ff1ab88308f1049a85d7ccf0216f315b4828cc17e6090b042285d3c1032097d1b0b8e70c3e12177d05fe83714185e38c706d759e0617d20c2931c085d3cd703391b184d836bc138a0c2eb1c0c25f473860999183283862db030bfd0f6c53606126a3dfb0baf556061c4a3fe8b2c0cd5fc1a6a175ebcc0c7fe4414e0daeb4c0c20043da216d105088861ac3030bf50faf9f204a4020d070b8387c1c110e09eb0ff58306c1c360c9b0bfd85e6c17f60a1b1da098802f9033e913580922041b4a2e690ba382b1c13d60e1b069d8266c9c0148819a429dc046b8260818b6382f1c13d60e1b05dd8216c7e0977018ba38231c13d61feb06cd87eec7e096b0184329d40449222e690ba387d1c13d60beb06fd87fecc4017501868387c1c13d60c1b064d85fec17f66200a480cb8143dd617eb050d827ac3fd60e1b0fc38ffe29c0316b1135485dc415f20ab8a300c2ecc10e60a330f99825ac3f162568a900ca9c42e596201860085f0c2d621771045a8228416ea0bc106a05900654361712a200c21343d862ecaac00ca6346e2d68019f74890f290030bb30439828cc3e66096b04158fa125fff23ff1dff8812419bd3bff90248cffa57ff0bfd07414cffe1ade3cda91ffc7bac143609eb070d87e1c2e8e088713d44c7fe180208f1061889aa25dff08f10b7185c34111a17c312e34cbfe16723886917fc30042e5a09e506f282e542f86177b1b548338a41ff2fcb0f744fdfe2f860ce31154825e24eff237f041587ccc10e6357e91bfc24d46dd228c696bfc7a741129357f849a8e4624aff082b14634e5fe148a2d89062a82e2242ff0935143f4f9fe12560a6b103f4d9fe1b36179b042d827ac3fd60e1b0fc385c1c178e3644923fc5fac500a39f0943fced14560a207f9f438398a7f7f17eb14028b1126f7f1fff04ac88efc16b12bbf86008c30411e123bf8b62823f27b7f0c4506de8264a6b7f093506888df62737f0977071c8fafc70be0a769f5fc232465be263f1aef888fc196e097d140f85adc165a3a5905d0830cc1c660d330459828cc12660b33065982ecc1796086b06d98342c2fe60b6b06958298c10320c6d054e89664133a1f5105ac498fe7d0e0d2b0659822cc74b1223f9aef82cb414e23a590bd0830cc1a6608b3051982ccc19660c7304b9821ac16d60d2b07318298c5bbf265f06364d77e74b225df8571830cc1a660a3305998362c1796086b05b58398c42be0a62996fc2cb415c60b39065b87e8474b217a10619834cc11660a330599832cc18e6097306c582f2c10d60b6b06958fa1c1cc60a63132f831b442bf09430bf18ce9c14a60a2c932fc2b8c1a46390905498350c16860c93048882cc41711385f94cf85f6416720d39065b85adc1192276f151782ccc7d0e1fb305058b67e1a560cb304598e67e108a32ae94cfcc7bc1232097d140f85adc3fb2389f04648fc7c12ba0983042382fac3fb60e4504cc4e27e18ca2c01163282662413f0b9117db4fc7e10020b2d05718b22c483e34a705f4837a43f5217a90636828ac1a560a330659825cc1b56086b04598398c13020d29066087d0415860a93064982e22483f08011ef782cb2503f0bfd18b782a0c3f0e084704f582fac1c761fdb0f6c85a9413313def9ad382fa41bd217ed0b9485ea4538531ef865b830e43e923c2f1d778a8bc5cdd3aef84ae8241441de17651da08366c10b609eb070d87e1c178e3fce9077cb6bc2d6e0bfd18b78adba4edf092b1f4388c6a56df3c2f1737825745c321f8704f5838ec525e16a50f6c4c5be174a2c011fdc87b625cdf1f71059682b8c463634a71c8d82ccc47a6098b0bc582dac18da08450515838ac154a0a330499821ac68b60e630bf18bd2c1492259a96d7ca8bc12ba3e870515834ac14660cb305d98202c11661f49195785e14515d32af84008a11c795f0911066885e4414b2310704c04a2be6a5e0ba505e98b0043d8e0beb04dd82d1c108a2847066287adc1b460df89a97ca4bc13d60bbb1b174a4be2d8e3fcf05238306c10f6362f8fb282314108a28469517c7d24785e222f9a538c26a785f0b5d16cb4b0be15c61f4b0f65825ac19ea17e306a187cd27f9f34fb0b714bf3e10f63367060d82374148e3dfa99e7c3704135123cf84a28bc027b9f17e30691831b26b9f1f7b1ca7823ea739f0c010548839343f121fc11d5c4bb3e3e460a629b67c23c42f120d909d67c286c73e20e1b04438f33e2e5a0add19274d33e180208f10b838221c3fd60e1b0bcd8286c6a9d374f8600823c4138e0bc70ff58386c2fd6085b1aa7c350414a21f089ca7c27ac17d60847068385b1c5802172d05418260c2f3a324f85ee87db2449f09490b664f13e1ca2263c9627c300411e216e305a285d143e12) (ReplayFast.packedGroup 6 0xc6d063e8be22cc130b65041982f7c2ebe30c71da29e04418ee2991224882cccde620c8eb604c2004165a08e5067287b9414ce0a57043b829bc193e0a9f04cf8367c18be0a5f065692dc44842091f05a888aacbd624bf0bdf8c221c1c360a1b102452fc699220a65069c82ce43f9e0d4f317887c7cabe22d3b06af557c6eee2093534f888122f3e31713053e87c0ad3e30deb0bf582fac3fd60e270bcd8271c3ffe6cf12ab8828cc1766080b06c5822ac177a6af18422824446e927971055258bc6181a51e13e78c24d487620b1eb678c23c42dc61f1324b88350c131a171305a6836d413fa0acb0499831ac18c60889049187c24104a0cd2bbb8c2b8c414a0bcb0519955c43dc62a30b5b8c7c14a9214b7185698274c1abe1f05048f820f45a755d7185d98362c4a8673510668555c615c6096b18358b50af2e30a590668565c6126a79e10b68525c6131a0d431a18828b2c2e30b2d0571830cc1a6608b3051982ccc1966086b05b5834ac7d0e0e63053185d0c1a863dceb138c5d0c18d942718f748256416320d19230083342e8e3277f049a917841c9d447184e882f5c1c6e175713bf8265ae0e32ae3049a9e782c0e30a8f05c78213c680a45e1048753ec61a0a17c317ff8338c3f4a7410bdd8df844b4224b5114c882cccde6153b198d48bea487630e1539588358440921eeb040d827ac18360d1b0bfd82fec1b2236cf045a8313412e961b185fa8235a83631fd1041885dc2bd632cf516005bac61c6e2d3aa758c2ffcdbc20bceab58cb81c47f566b1869c82ce4165a0ae3069e87cf4bc2172b18b9685b8c1c2a0c0d167a881243dd60a1b04f58386c12f61f7b0fc38221c172a7de1064a85c4c3eda087d1ae15fcc6192a17d4af98c91fc40916f3185029f8829e6308f10b719ccc41d0a098505c28207c1ade17353b885ccc61a6a53318b96924c41ada0b6d06c18245c126e0ddf23708ef745c323ca506579a6041b9d4931860085cb4e8620bc90be487f24101e0a77237085b443da20b910408970c4196e69812518c5adc5c3224051721588c6160a1fe8a118c336cf8220adaae18c25f41b3230a51e525d0c61802172d27e8827943d3e0e5f28185a0c6172a097b3e0882deaa06346e10f68820444ada097d1c3d82d3a9fa341d1066f8d9fc7bf662110fc38291c13d60c1b0b63821ec1ace0d571da09124413be0c8f3c3085fe4140a1ff905ef836bc556e16fd0f518f0dc13863426a0e8c23c4baa272d10b848385c5f0e37871efd988443f0e09eb068385b1ceaa172d1847885b8cd6a2170d0f86832341cfe575104708363cd1a21fb305999f884f6a168d18b6887b44172208112448825f4159e6981069782ff4d1222e18aba8ded44140a08e106c75ed4616fe509110245ad466f0e2048a5a8ce64414d573518f8c82a92a6a308010b6887b443f224e10aea8c38dca4a16d518fa082484130175518600823c440920de105f087f848ca20b172f288239c11c20aa72d289c642bca3172d060683854172a2bb9064a8a9028ca31f0507068f9eab4a317f9050282c5c1c1a353aa928c300411e21fd10418828c41a1208091efd988443f0e08470623827ac17d61feb0b7d8241c1a0e16c7047d87fec1c0e169b237085b443da20b91040882384152e5a9132c8830341c2a32c704ba82dd4166e0a8d07218d8647cfd6591846b926443e0a0e0d28c885dc293230b3738c8cfa1c703551918b968a50472820ce304718af7415aa091504ca87db4106a0aa331f056a462ff20a05059b8383476f55291be4897244b2221756be48d64442ecd5c91ac88820fc992339f110245d2467af220a4aa48c81241c1a31baa248c2b7c1ade0cdf3a885a2467f121fd4a448c260c46320cd4a848c7bac58ce09eb0b7e87e1c1d056f118f9f828345ffd7711a37085b443da20b91040898c442f9e698104a7825f47269631185fe83764480a0e82ae88c21cc3e66082b10525d446822209df228859446759e2088a288c2384d2225911bcf08f622d22351110baf5244611523464b888c244473c95111869a8eb3c5c094111a5b08b002fc2322850515578462d9e761105975384614220980bb08c8b1cd30217b304998302c6e915a119cc8827cad4230c9b0bb8528463f9633c6b908c27ac190d521199e783002c423174704639f04613d61feb0b638311c7f9d74118fa38f2a41af16411844e831b288230c390f745e0462de6481104f95a046a4023644a408c28cc1666096b0fe58a31a80230c330699828cc16660bcb05b58a31aafc30deb0bf582fac3fd6093b06ed892e297c31f4510645cf861ca2095115df58f8611e21ecd11275f786109a0a7d1d5c5b7861c4a0d250f929180470f565e18506924028bc333893cf0c2ecc10e60a330f99825ac4afd51e1840082cb415ca0c9f1d0457b8618ee0adf0baf830bcd1c23918b370c2714420946e185d9821cc14661f3304b5820ac478d52e18619834cc14660b3305e582dacfec14ce18b968220c17b20c7d191c513863f8a0bfd1d1c5638610726580b470c2ecc10e60a330f99825ac10567f61869a8a31c2ebd6f6184438386c14362e04abb0ded84b6c16761851985b1470b17b6184198f012b6c349011e025ad8617ea1f5ea5b0cb8145e8209c6a9b0c7c447f3163618f918991286c30df52e505f5862dc6786104d2829941a720b39061785d3c458e698105d987ecc10e60a33059987ccc12d6276f04158aa2417be74610f89831142e2646010662836bc11121f8d0b51834b41bea08e30ba3827ac43ed7461857185f8c2d8a4461842291802f0c3080105969ca8413a60e2506928aa2417be2b6923008ffa412d60d6b0519824cc3ee60a8b2d50830a47b12175f0f6885b44122208110fa085d3c1302097d3e5085e441c4222870444893e4185e2d051f3c82ff41a6a29570f8e87e1c571e1799067c827ac2e8a21f706d756a863dd208013e5089c62e5436ca106fa97284780942a1842c83062f9432c590400572863e0a6180b650c8a1410020c330b5982c2c19160e8b0fa587b2c1456)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa611138891fa80f32ca907165fee62da23b19117c5bee61b36179b042d827ac3fd60e1b0fc385c1c75c56bb984f59a84297730d1f06ab8377c19be7cb90baf96ae417be08333cdc838941a4a4601143d5e6e61002093521b090044f3c24b893c088ce243da216d10ba783844c19209813eb08248412ba0de8ad5cc274c85723e870515828cc1766287aa15cdaba46b7d7cb9869a980e415a60ba506328259410660bd3160082f7c2d8e1ec704e38371c178e09eb05f587fac18360e1b0bed87cec3f0e093b059d85c1c17b6085b391c85d3c1432276f059987ecc14166dd90478825747d0e0a2b0695828cc196616f304598e67c185e0bfd1f3c87b641bb2299706d4825441ad244110f8482ae418521f31063c5c8e61232097d3e1c825744fe97c39abec830bc17fa17f5281c82fa41bd20c2906d485e6417b2099107488dd3aa07335a71a53580e695d217a304e99a26493b21785072299f62afb317f51f8f59f662e9e276f059987ecc141653d904ae9b762a7b3367f1efd87e1c13d655d936ecc5fd49bb32a2f1e178b9baabb33e870695832cc11665da91957830ba93b35e590ba789dbc16661fb3050585e2c16d64ad91b3f8f7ec76820a47060d821ec120a1f64a56cc5cb412ba6ae90faf82414fab21ffd043e829f46b2e1f9d304082b8c2dc61713042985f8c188a0aa523ac8ed043eca0bbb043d827ac183621630523935628eb30b9b0fcd82fac1836093b05ed85fd414322a2f3bc45f566eab21f651a6b8ed029ab34b2906175d5662e5a17bb043d8aedc17d60c1b042687f1c148e1f93054187f0c2f3a3596af2cc246412fa59e93fcc82574cbd26ae90faf95fa43f0e08470523827ac17d60c1b0f6d838ec3fb6087b1f8285cb4c5320bfd1e2782f641b521f9d06f48d31411da17f51a535fe6648fe3dfb0fc38211c148e09eb05f58306c3db60e3b0b6387f6c10f67d611f8283994c5321f9905fe8f13c17b20da934cc8fa1cd5d227b50faf5a666180208f10515838ac1466093305d985bcc1b661ee9061485e64102209910748833443e120d4104248308418a1629986178386467d20c290bfa8fc7c1aba0b5d105187ba41c0a0ba906d75a26611e208c50b5287a941b4a7ae904be967a4f4323dfb0fc38211c13d60beb0f6d85b1c14b61fdb053d823ec3f8e6919070c82e6413221f09272485bcc14660a2b1f439aba44aa969198b9685b8c17fa1fc515c785c4c132234c71ce78a6343f261799048e8308c16297a198b7182574d5d21f5f32f495fa43f0e084704f582fac3db60a5b0fed823ec3f8e5fe9070c82ff43f8a2b8f0b898264462ca34c7073a92f82bfd308f10b7182e6413222b14abf4c5cb41506374505fe85e74109a34c5060e87f0c3f2617c70613827ac18361edb061d8386467d165e98b9685b1ca3d20dc6acf4c5cb41b361f9b1b3f947a613d60c1b0bed87e1c17b60a8305fe85e741c3234c5060e8cfa2f5d3174f1ce589dbad5d31ff51c0d52ba617be33d717e79e8a42e9e61a93d34919a43d4a64e904ae9ae02c9d33dfb0fc38211c13d60beb069d8341c2d8e0b1b045d829ec11f60e070fe385cb416a232c72734830bc61364d6906d7915a41752087d220887db412520b1d1de1535a611e216e305e28371454ad456986d782ae4175244110614831e414f20cb10f988270c17860b15167b539a611e216e30fe285f1454ad466986828fc12f4d317a50b52996a448fe3dfb0fc38211c13d60beb069d839ec2df60d070b638289c11765da9061794ea411e216e306a2825142e261f0910fb827f4522e0daf055c8e70c17520bc31e0b9104447ce0c2904bc54ea62e5a3701043e88c5c3ed95da9847882ff4558a095104a287c22cb53095d2900837a461360b070b83836a4b0920c2eb0d4c5bcc3de609f30682828cc12660b330619825ac1ae60c0b0fd985e2c55124d2904ae9480413ba08dd068382c1c2e0e09eb05f587fac2fb61f87046d824ec1bb609c7050c8ed0470f65d290bc285a9456d24b29061782ff43db223e91412894dc11d14b29857185b142fc61f13357887af46e895d298fb282314b8814d299efd87e1c13d61edb050c8ed04658e1f5f209487d94108a08c515b4504a6100216a506c68b98c6f2e0b9104c098c442f220c2ebd14c5b8c1232097d14ab95d242de609f3051982ccc17e6090b04b587f2c10322a89068298324768256c91efd8cb1c3f0e08470faf827ac17d60bf50fad838ec144e0a5b053d823ecab9217850b5282d142e8a2b690b89887dc13fa0daf302483314185d55c9847882b8c3eca5801046287c2456d20dc50be2836bc185e0d8d05228ed6c145a09530bf155b2615c6095d29008277411ba0d070b838a09440ea09eb0ff582ff43e2617450be38376c185e17e31a42910042d8a1f4d0faf83634b8820e2cb064c5b1c138e09eb0ff587e1c2e0e52011bed55d26d4921f870423827ac17d61edb068385b1c14b60a7b047d87f1ca4020d050600823c4849216a506d2939243e12298d04c88ee342f3237571d5c85f044b8a2625058a539261b8a17c506d7830bc1c320ba91fa48cfa2d49337db054182774f8921745103a509261c8a3f04be24c2574a4020be90b838a09418521feb05fe8e69467d1584985f587fac12760ddb050c9b602c09308f10fb282d143e120951162782f62ef136d81061755e2612a21f08b3c4cef142e254789859687bb46a0e42a10f7452e26186a0b35068f834d4db11438999429684496a24f30b6c4d6c24d1c252e1063b829dc2ebe660918638ed14f0226b0904ae8240c165a0ae339448f8241cc60a63113482c8c3e460bcb0636828cc12863858b944c2fa41bd20c2906d49bc2417be5201068382c1c2e0e1ed10b688ce2413d60beb0ff5820441722174f0bed824ec1bb62ec6b784c2cb41cc66621053155c26165a1fe50576836d2f6132b45109956c261a725ee0b584c2004165a172d063b912443da216d119c497b84191e0e110ba79f58417fa09810b638271c64b2092104f587fac1bd21f870b8387bb41106) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2530aa8269c613616c5397c8ef0c2fc60b1d357887c4c6e0e1ebd0f818d70c40ea171311039c8442d8d6155869c98c4282ab08f10b71954541d0a098506c287e5c13de0c1f06b7820f41c1a29690fb7981542f9e0d393c2a8389488aa685505b7824d417ea5d10a22acab8cb0a97855a23092152b0ab0b6f342ac5cd4a0a948559c3d830d4a0ab31bb1024581563f32084539ca83894df2b2a8915b48ffa412d60d6b182d828cc1266080b068599792e72b759529cac2a9456d23fe906c58c26c1466090b28b25d656198a16af06c68baa4b38a7315184d92a5418660d33051982ccc17660973397c8b98c4a861751061482e241c620c791dfc87cea952b080105969ec54176617b30519824cc2d660bf306b98302c6f2e47892a328260490ca3bc30f74830842f220e31058e8227418521721063c826c411760beb13b35ec56100268e507148284441fd73158b7987bcc13e60a33049982ccc18660d730fd99e392aa2b08f10b719d8141bbe16df06ab9805412ba5201118d82c1c2e0e0b3305f587fac3f660b6b04ad85e6c138e2a891da092054134a0d3906178c26c108a2b690662836bc6cce54158444824443e261f0906688827c2e254815a5dc838d486c22990b00adc7141bea0a0d0faf907941c4a0d251544918047fd22b6904b5835ac16d60a33049982ccc10160d0b118d8adeccbca4bb9069c830bacbcb0801059693e943f5217a905748ef0c13020ced1a035079697120b5124e292ee41aca09a50fd2834e4185e74710baf986948f4a0daf247285bcc3de609f30519824cc16660c3306b987ecc89cb0d8d3c72c20046f2e68e590c38b98a91cb0ae30b718c26cccca0a3306198242c12d6084528b285b141b1a17e3044487c4c43ee171304f585a8c13fa1f870ba387c0c684e1ebd07218b62411d60aeb049987ccc2f660b8b07059abc2a2cb0801055293e948c023d470bd48316413020a110668599961766080b06c582f2cdb8a0c250b6283634145a0b4d363285e445cc56c658b718e3dc3e267864aa32c7ea410b235071de15e1962e2632970f5e9abc290cb08010619826042f220911066882e246e8617b2a7d2c200484e21ee90bc88bd228f4b080105d483314cb4a0a010bc8836c49b4a0a330fb985bcc540e5d70a6d2c2c2c191608b90bbc5969610026dc50519830cc13020e290f748211456d161a58b6387b1c138e0bc704f582fac3fd60e1b068d82d6c3e760c7b0fbd8281c190e174704dd85fac16761707042d835c411e24a250612833142d8a0daf06c68a20418026325051995c941a8237b715078abdc77f62c1aab92c5cb41682210f04b182f0c17f21f6d06d482c749789632584008300415c61ecd0619825ac2fc60889048887c4c129a662505a08843c178209c104c08390c15aa17910f5e8334413262ee90bd95989618020d411bdb8a83c55ee2cf6a512d0f14844a0ab91f219dd12844b0c012c12835046f6e0c2115078abdc58363bfb051989d0ab04b08010b9682d04421e096305e182fe43eda0da9058e92f1414660c330485826042f22084515b4909c2978b1f730b798a81c7786309aa1e2c26c49b8a0a3336e2c362c5b914dc5847882c2c191608b91d348a2041b5d59c5a3708ca14d30149c5871a95be2e38b50053d429fa142ebe758525c49ce14e2224bb906b2826943f4a0d390617939142e5a08e306718270c178620753722827ac16b61f3b25a287b1c138e0beb0ff587bec167617070fb687a8c14ba0daf055c83314ae8a7745a908831e2ae8b1f3106588dd3c106a31cb05a68f4ca968b08f10b718d4ec2e260b070b8387c1c2d461f5305f587fac1836521104ad85e6c2e760ab9063c87cc419620e710f848d33c2e916e4586838d6ea9c8b0c01047882b8c2e8e1f4704f582fac3dd60d9b072d834ec11761fc737c287cc419621f0906a0829442f6230e70ba487c4c14fa09c305a687e4c151a0a2d05e599d8463956f85860085dc411420d4106e0835e418f209c3055c8222443ed7385860087d7c2d623e91162393ec41aca4d8586e08e6e2eb0b76853eb0838d497721fa505fa87d7ca2f226a9105385d1c7a0a0ab8bf42c24d455c67d613cf09da162d8e09eb0ba3945e4d6c17a858b6987b4c1c4a0d2515448ada47fd2460104b5835ac16d60a33049982ccc18960ccb06d582a2c1a9609cb0b85824ac46366de115718adec105a17cd0fe692ee41aca0d3906178f56c1b5e20a70faf974141c62177104d896412ba0b0b2d32828950c2dda0aed043a5941612520e29060a8f81ab20b080105969f81412520e2906369508413017e058f748d1642f5208951b075d816107a0e0d21fc96814126e7df8ad02c300411e22d3b0fe8820c4a00a177104328359463fe08d722029b784186a56b0a202c2cd4eff2337b049a8a5047bf61756a802c326c133609eb070d8341c2d8e0ac71a9d5dfe697f217571dbd834e4132e22c739fc9a60297f32ae339fcd86c4ba2153f9935487e9457b543f9859a973e2fbf3172d0b718210c9bf320db15025d7e6166a7cf8aafcc7ffc13fe08173cfcc20dc17ee0bef042f821fc3efe0dff0f6f834149df26ef9967a8ee3a9df32d3b3df89ebe2adf30bf5141397444a6a17af98b9685b742fba1f6ca57cc20f414ed72f98bf98282c2f16478905525f3e610666b70ae7cc5cb42dc608bd065e85f5c2dfe08331dee87c0ab1f308331ded5a3e61232097d040c8a0942efa0bfd1c6382ababef31fff04728299c14ae0877053782a7c1b3e1f9f052f9b024123e22c1041e87c1478417d799c34825aabaf30c4d04c882b529af30cc704715d5e612fa3b991ce1595e66d4a0982a2bcc5b8c1c7616c732005a5e6166a2ffea4bccab8c6afe0e4ea8bcc5f0c1a0a0ce2a0bcc318c15da0a62af3cd200415c56e798596828acc8221f4b0f9a886028cf3093520085e9e6165a0ae3059187c8c2fc609430636589e62e5a1edd0fee87db2b8f30ae306968d4441259747986ee82c0c18060e03066e8e70ab0f30a2305ba5a1e61846084d0bba5c1e64092) (ReplayFast.packedGroup 6 0x791d0f5e8e25c55ed791d974b881d477ce37b725d65c47611e20d9b072d87c241b8a368eaf0ec3594df723b40a70ec2004165a1fff0619828ac13020b410714822241b1a093105c4835cc16e61773049982ccc3e6617cb05598382c15560a2d0f6087a64169a17e5040a87af418da0bbd058e87c4c975a09eb06cd8ed041b3630f704d28bada97db0df5280285d7c17ea7384a1f6c24d455c6277f1e348ad242f665aad04e6824cc124a798106b994d843ebd71ed840087ffc16be0b7f058b837fc1c3e16ff059b85ffcb55a0bdf0f9282894124a1ff90fd782d44e35a0d6505b2826943f4a0d39055798db4126a2ae305889f5e44efe0bb30bd9821cc62520a33049987ccc16960d730ba5820ac2f2a536d1e348ad24139a0b89056083952a6db178d203c58db6167e1735048888aac1ac20a61102487bac1bd617eb050d827ac17d61feb070d8346c3ef6095b04e38221c1112172d0b7183644577e72b10fd887afc98da0b9117db85d242e264dad04ea829f42dfa3788a636c200419a20bb30bd9828cc12660c330485835cc18160d8d05c48de5c1c6209812bd685ea42efa1f58abd6c7cec3f0e0e470f8187af45e0a3496a5d6c346c3ef60a07167b58eb62e5a1f6d14cb8341c62221f02a6d6c5b8c3dd617eb04f587fac3f0e09c73cf85a6b62eca24931da05c6b6166a22ab123f8930a835b1fff05fb820cc1c1d6ead8600823c41c8209410fe8820c4a00a1770ad56c30042e5a16e32afc9d134179217c90fe4820a4114e08970bdb833dc13ee0c0f0fc0829b41c1e0a770482820cc107a0e0d2e968369410ca0d651da09dc04fc9a0b9b042d8238c17d60e1b049d82f1c2e262a1b0b519e8b2ba5b16e32d16823142d4a09a513549893412ee17353316957341b36085b04f58386c3f0e3b8305e383a0c14fa08d30b89598b61b8a17c53d16dc9343d6d5a2db5669f934bf9a6ecd3ce687adc1c4a0d2515448ada412d60d6b05b585dac72360a33049982ccc3e66080b054585c2c12561ff3212657f362dc655cd06cd82e6c10b609eb05f58386c19360bbb0ba38226c178e1f6504718338c2e2608790b51831c42ee155cd847887c24128a6f4cbce6dbb343d6e41cd04f5915e4ac9a0cc50b5b507363f0e47a5170c85adadd9b1fb12fa687aec13d60c9b05dd85d1c9c9a1770b566c5b8c3f4a0d390b5b9dbd49a9a6f4d2066827ac3e761747063c829e411c60e7104e196354198a1eb704fc85a8ccf1140cd8f5d9c534be9b1fb104fc5bd3611e216e30f8487cc418f21f3b045d827ac17d61f1b0b6382a6c3e8e177104718338c829a0c70a6a6c366c173609eb05f587cec13760c790738827e4e29b47a50f5b5453614f208e320a6c270c63d17e4d86a28270cee022a04a726c7d9410f20ce2ab26c38ec108a0911230094e5419a224590b5b5c9362d6e76f523d25893688c22ae2a126c22e4750e3d5b1de1830646a0d744d860085cb4ae1a09e506f282f941cce0e57073787a7c2f3e095f05af8347c3e0a0833041e838342dc6598d157185c7c2e6a0b9504bd85dec13d60c1b0b7d85b1c198e08e306718270c2e261f530ba982f52b31b08f1059682ecc2f661fb30519824cc16660bf305858322c14560d730605827cc463608b90422918048f123dc5064e87c7411120911059a88bfc172a089f04bd85dec1b1a09eb060d82e241b361e9b07188ed043e1217710fd8826c411f209aeab86dadd416fe0b17070f85bfc166e17ff05ef82414bd6266f526868bf4449856d0d8b9a8de1a9a1b0d6504d287e941a720aaf3b7a96354184a16c5066287ebc11e20ae30b718930c14c21eeb06f585fac143609eb05f587fac1c360c9b0f9d87e1c12b608db04dd85e6c138e088734069d3541a660b3305b5950542fc5680d847882cb42e5a0ae30b7182ecc2f661fb30519824cc16660bf30515825ac1ae60c0b04f988c6c8f1217e32a328222412220c6d0f8987e343dd21f0905c482c742e260c290fd8838c43ed21f6d06bc85dc417f20a1d06ca85d4c3e0576f5871283494df2966f584ae8377419ba2901118d8341c2e0e0b3304f587fac3f6617f3050585e2c16d61f8704e38ab8c55120b3f0b9a9bdd41a720aaf184d85bcc14660c333a3a5bdd65b9208c5259488f8c18320d451ba487af4442d6b75847885b8c3e0a0833365a85c34191a1ee70f6b85efc12fe0a09066f820f41c1a51b50f9f82d44c2ea0e253f5a585d6b8ea0c33051982ecc10160d8b1571820fc2e6a7cb5357887af41ac220490f75827ac1a361f7b06c883352b8eb4475323a834bce8eb58d506129d352c8eb0d3930da511d6176617b30fd9828cc12660b330b5982fcc14560d730605827cc463671b506b2834e41a5e58d5040082cb4184a47892a32831b41b1a1ee9044e824441c520b8904c0838c42f2217211024826c4d7721eeab8dac2cd4a0a951b58b588bbfac36b2ae3342a820fafd6b0d2515449b7847fd22b6904b5835ac16d60c350519824cc1666080b068588c6ccbca7cb58697972d61a725054b65ac300411e2415505f085f84161217e7048b8359c107a0e0d28029a354da6a0e2506928aa24dbc22b6904b5835ac16d60c350519824cc166656b104058342c46360d3932f28269ada6b53d5229a8ab8c2ece17351dbd514d6176617b30fd9828cc12660b3305f98242c1456096b0539835cc181608eb04f988c6ca46a58d504d382cd4946b337b14a08b862a46b08010596830948f120c6d1a2c832742e3a0e2904c09c0d4183237490f5e82cd466f57035857185b142f2217e305ac824443f1a171905c48264c16620e4304da8a8144efe0b35310885d9aa7ab0801059682b8c1aca0d3904d396354184a16c53a6a82ecc2f661fb30519824cc166616b305f9828ac12d60d730605827cc463617e32a3291e2412221f8d0f74831b417120e29044e838c4130217710bc8826c42e4174d584009ec543de6093306058f2bab1ab084529ca5a35618660d33051982ccc176616f304058362c16d62ae3154485d9c2e6a6dc5057185b8c118a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc35071a824d42ebe3b4132d1c36848b474bb90ffc956f41b5d69a3859c9ea8a93474aa338d1c5f6416721739048f831dc15be096f046f8259c12ae09df06479ea8e2e9e5aa386d09b50ad547080517cb52a8ec0460df5066f8247c1ade0d5706b3831dc15be096f046f8259c12ae09df06d0823c42dc64123061a9a384dd8617052c709c08c185e174f170287bac1bd617eb050d827ac17d61feb070d82eec3f0e093b0bcd8271c110e65231da09448aca4716a505a285d143e12171306fe8254499c151238b71913843ec94123aa118323c1c721f053761838d4126a367f26c092ee42ebe3b410fc38211c3ff209eb05f5836bc2d8e1fc726a1935a4f2b95423a211824d4d2214423b81185d3c7f7e2e04b411dfee410014823954492842e0470a3922485408e12fa4910b011c237ccf860c3506b78337c3e0a09351dbd85d7acf8709df04ab94f0c1aae0cdf06b3835bc920153c3bce182fd412ce091f04b78323c18ee0adf2ae1ce964cb870d331fa38a09af38751c306b78355c1ace0cdf21b05470e123e0adf06b78259c468e6ec384008323c1ace0c77071c98b0c1c4a0d250f928ffa48c027fb925dc58b0e504e5d112d089f84496a23d89399885d7aa98717393261d9444580209c70ff585fac411148c38b7182e5412f60b7b0bbd827ac3fd60c1b0b638311c198e3b3ab3a1d750ce6861f970b87838342e725054b9a1d0d0c2e720a97169d50d0eda1a7d4384708a30aba8708e105535b50e19d26142a6a1c7e9410ca16a53cae5950e15c61f4d0bf18e3dc12d61791051982ecc19a16143860085cb43ffe0a710b5c82414a9060bc90be4820a4114e08970bdb833dc13ee0bf7060787e041c1e41ad053b83834107a5aad0f9287fe43d6e428305bb97e0c17ea0b3535419010e126a538304bb57e0e2dc60da5043283594768265833f268216c1bf20e1b0b5182f1c2e2553838b719860c134a1fa532c197d341bf255cd0b5189a3acb0716e30f5d826ec13d60beb0f9d85d1c3d8e514cb0c1c5b8cc4222a0504718270c2d46171305e38386c10b655cd06e29bb32d5075a11194292d44fc225d113e4150a0e2d623f7ebe41cab8cd30209772998834e42d6d54838b9687ffce3da5f0306b68245c126e09ff04198377c1c1a083d3efc57c0eee0655f8b781dbbe43dbd4f038fff87b7aee07083304889e40c186a0b35068f8337c1ade6de10f689f40c1bea46e0be81c5b7c1aae5aad06b39a384c30217033cc09ad82f207777d05a897bf41a3e0cdf0b6f830041ade43fd046e82774a4020d07058385c1c13d60beb0ff58246c19361787049d85e6c1bb65ffd323e8359c76820a19047896ab4185e1ff9069c836bccdc20ce104e2832c4690a23cf0bb857ff6f7ba5aad06178359c3ff20d391da0836bc138a0bfd1a428e70c1a8a253705be50ff6a3fa0df53dee96ab4185e0d670ffc834e41b5e09c51b3f8ed04f2ba70710baf547f6185e0d3919bd8a50457fd5efd841e83834b55a1ff9287e9cbf485fa08670fcb827bcb96a17ceb97ec7b9c3dae17bf3e5a50bf6b9fa17e72e7c573f6180208f1247e8b4ec17c217e104d38369c1a7209c53188523f6132e0d39251a543f61802172d04f2837941cde1e9f0bcf97772eefb1f9921be8219c3f2e0e6f04f7835bc107a5aad0ffc95b742d5d437d8b96955f412da17e70b6f820f4b9f1557d8b969f2f4107a08dd04ee8347c3eda0d07058385c1c110e09eb05f587fac1c36091b068d8326c16b61f3b063d87dec140e1747046d826ec2f360a1b066f8300416a241dd3c3e991f61702178106705e1f6f77a0df506b19d1c4b55a0d670baf87fe476820daf2ade82694cf7a2cc505fc59ef610e20889192b5eef61ace3b412d5687fe41b5e5211166292af43ebe0bf53a3885d7ccb7a55bd929b8badacb7b08f104d28340c51020c01047885dc413f21f31065885ee46d9e1f0906a082c5472ee0ad5061082d34151a207713a152af62d6217c30bb887d8c2df20978be5ec300411e20b5120ee9e0f4b7ba0a4106f082f843fc217090604982f41c1a0d66b05ec359c2e5a5aad0ffc8369cf87a1fa5209e9d1c42ece739d0ba387d1c13d60beb0b7d837ec1a0e08fb0ffd8381ce27a453d048a826547835453d8b7187b343eaa08d50bc982532e27b16b10be18385441d1413d8b96908f42e8e1f4704f582fac1bf6175b045d87fec435216b10be1835e4a422091d1074508f6a2f221a8be1ecddec66f63b7b14a085d9c4efe2591172d886a2f07b0c010478825043fa20c3105188342410127bdd375694fe41aca337b14a0986c47bf64470bdeec38341aad5bdd860085cb4fdba09e506f287a7cbbba0e0d068f577762dc65aad068f87fe4172a09af04bd85dec13d60c1b0b638331c11c6414d0671507763e4a76f4bf6ed0b74b55a0cdf0ffc82ebcadbb172d07068d1d413d6174704718338c3d460bc33df887db285bb08f1334e83344176617b30439828cc12661f3306198242c14560d730605823ac10562d3b22ce9d1c4b55a175f0512824943ff279812f0e836bc3ebe605d22ae85a94134a0dc505e28d9fc7bf62fcf155b87c243e622896a2aed8574f2bb367f17e78aadc3eca16fd06a28f0dac2bb1fa50444820041802445d06c082d04196209810bd487d642efa525d04f58a23c43ed525d859687e1c2e8e1f030f5e8abdc10fa1e9904b18fedc491d445d86009367413d6091b067087c841842589cb02ed401476f609a50fd29ce742e8e1f4704f582fac3dd60d3b045d9be1419624d9cb9cec238c19c616a30f518270c1786207531d65367618021eeb06a0830849c39459d86fa94014bd3a0da5043283594690a770119bd9da1464095e9db5b0830047d2216b126c293ec2cd3b0b910bc892a745a7643ed394e52a76124a5aacb94ed2fb4b55a175f3cc087fe43ebe0daf270e828cc12e60bcb0fb597874b13b08010571822241b1a0b890516838c412620b4d04c0834cc16660b6b388e827ac3e760c7b0fbd8281c3f0e17471efd826943f4a26810f6687c4c129a) (ReplayFast.packedGroup 6 0x17e30fa482cb4560a3b4511349782c18da17cb0676824cc11d62d88ba45c5f8c113a1f4d10c097c2c2d6a17bd068882d52e1170c63073187c7411ea5709063657c2e145a0cf50be587ad412660d732be051c2e15c60a2b0495828cc16660bcb043582dac145a1f4d0bf1829141a865a0b06315542ea9e60e8d3db98f9fc16660b7306758e5fae2172fc71f439bdcac21708c939795042e1bbe08e106275782e1d1a7b08b705d7ccc2dfd4e0b845882ac4577d560ba33c8e962cc175f33058b5182e166a6a0abd05ce964de615a0b84c69702ad4170da105308812444e24e331fdf82f3af8175f330bff5702e10020b2d06258332c17961f6b1052828b4132608f506da85ed4158209ed042a83052ffe70c010b9687ffc17921fc904148229c112e09f705fb8303c1cda4df306fa85fd41c1e41ad068292be4d8e54df3b2f99a7cc166a0a76b2f9c2b4c13a60e0f2179829dad3e746f3063282594835a08331600828142d8e09eb0f9d8e6fc42fe0e43053c51bce14ee62f30bd182814737e72f3849a919e481e562f3870790bce107a0d052e79c3834d8e56cf3859682b8c3e46346aaa79c3a341a867b72a279c7ffcbee61edeac79c2e345b1168f38fff9b9cc3fcd70f38571821ac730a0a6aa079c38e474b27bb0afb9d7ccc17bd6f739da28a1fc44d20a6305e58a484f4f17b738571955cc2fc64b73859187d34145a0bcb0fe5828cc16660a2b05358fa1c14c5557384b582dac14660b330435824acc2e63e871767545ce15e21f70b0b9c2cb4125662711f3f579ce140a4e72b739d7ccc1a2d4e73871c82b44ace70bb30fd9821cc14660b330f99828ac12d60a6b1f3f820ac7d0e5c73ae3c8298ad8e717a33d59906cc1802172d2d5998acc2d920bc90be487f242e4e171705db821dc11ee1ef7040782324bb6673b30ff487cdc1b424e333959832dae7670adb0b6d87fac183669b326bc576ce12ee09352008996cc11c21f36b2d9c38e474b2277f2359965c2d36716e306238271c1d06277b04c1506ce1802172d046497ccc179208292b59c2fd485060b76a359c2e4494617ab3859a96ace14ee62b2b559c38d4ab867cb2b959c391412fa6578b159c2324be6542b38f82972caf96749332289572ce3ffe1edf102487bac2fd60a1b04f587fac1c36174704e38221cf5f2353ab059de04c3f0a0a291fa257cce1802172d0419958cc11ca09e506f28319c18ae1fb70637839bc2d3e1e9f05cf85e7c1cbe095f2c9985f641672173905a79d8cc111d5933a89982cd41a3d49338f9282294a4255133af19834141a3e0e0d2461578ce107a0d1eb719c2a7411f94e33861c9544aec670da12a89558ced46617e72d19820f42dbd5a33a1fc85b7ad4674c13041e94f4c121a0ae70f7382b5c3dae1f77047782a7c177e0e7f04bf87c141c1a77d32be983684409208e118dd8363c2e6a0e393ac9820faefa76bd32be9c5f6416721739056796a8c1b1d6bd3b9e9832d47d5173d3859a9bc42a7a7172d0b719d74c10860917049b838349bf175d3a0e9827441a4e0b972ca95e74e2f6a0bb504618305293a70b2d0b7a8b5fc15e961d3849a82d5a83a708010fb89634c15c216e10f7085fc43fe209270bd38279c182e1f0507069a54cb1f2791305b387d9c194e093505fa838e415a20bb3108c979e2b1a775530b7385b5c2eee0cef064f87c141c1a69532c7c9e44c3fbe2c050b9f8263c17ea2f4705e5820ac14661f330619821cc74b22ae3066782ce4ebf1755391a39254c3e4e1f1706db9654e3e0a2d3ab4a9c5cd4af254953859683684e4a60bad05f382f5c3dde1f0507069e44c171e0e39059a95e4cf9f20c3f049a99ac2e4a767930f829814cb8a67c53847085c3ab8a75453070b8213c1c1a7912aa29d614c2fb25d433c29c2cd4be615853aea19014c1c1a79132c7c83a3ac0a708e1054b5014eef260e0d3c8982a3c17ea7592bbc9c5cd4ce85579387069b24acf270ce9071c9964c10ce1f9705378207ccfc61f05070682ce4ab260bf52c2a9d64e126a5910aac9da5e43edd6593a54983834e3260e17071b963e4157d7193859a99a4cdd2608d7264987c1465fd6e93b5499544cb5260b3935b859a4e11ce1f05197f9044ab52758f904675aa4eb1f21f1ea549c32d4a1260a65059c9044cdd624c93169d5b24ee9262048a649c295cf42574938f758286c594209eb070d936b43f0e174704438ed22a1270c01047896c4c1bc20be10ff08385c43521f05070682cd4ea26217aad89dd7e414ae0e3730d89e84c3e0a0e0d059a9d44c2eae097d19bd5d44e3f2a6512aa89c2464da856513849a94a428a277491144d5e44e2e724900ac89c5f2c105609330f99835cc10e65c12a089c7c9c14ce16e705f38385cc28616a6ab09c22dc79f221e915715e84eda860e96ad09c27ac17d61f870f638d912a4270e2506928ffa48c026822ae09c84e4a6c22838a609d998c8fc60df538d18355cdfc57813857187e14d5460a291b3482ee4158a0c190bf18224c438d6fe386b78377c19be0d672e5059f8eda86094ea3f1d378cb7c57be385b59208ab7c70d6f1f048377c1aae0d67066f87d7c191e173932f05b78e1072357ea6f1c33a415be096f066f831dc8ec60d6f06ab8247c1bbe0d670faf8237c12ce095704ef9c58c1b420e3906829238c3ff20daf05069e18c1c8a20a729008341c3e0e08871a42827ac18360e1b06d28326c2ff60bfb050d9880291c74bb915a387b442da21f911c4c8ec6410021f7104c0886441d125580a3b1c30d41ade0d6706ab8259c12ae091f06ef87d7c11be09df38b1824d41c720e350baf9458c76821f05196382374cb4571638bec9a68aa2c70d9b0bcd8216c13d61feb070d87e1c2e0e0bc734085998e1bbe49a3061e82374a40217070ff585e6c12de09df066f8255c12ce0adf3231838e47c116463864782fd4b0c57863b0a185d3ab0c708df06828247c1ade0d5706b3831dcd3465da332e18e964d7460e25069287c948c02682325dc5ae8eba2216d11ec48ed042ebe7491069a9168abb47)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x413b868385c1c13d61feb0fc38271c58023dfab31dc33a4b135463b86a58272c182a08953e1d82b8c18c6087505918ea02f8770ae306a187e8c2fc61f4d04fa550ee91566d2ab21dc38e4ffd640f30619834cc11660a330599832cc17960b6b06958fa1c88354fdbb69582d5aefb70857064f9626acfb70da134ed51f6e3ffe09d105cb82b5c1bae1fd7051b9866c147a0956beedc336c6b324230b6edc336c15b609eb0ff585b1c188e2c01069a8ff3ad3b70ae30fff99b6c1b060de305f18305c1c2e0e37067f87bfc2e72649ab36dc7ffc96b617e9216d87e9c2f2e16ef06f787fbc843542db8fff9836c13fe0817041b87dfc9e0620891800989e2f1b770db0b5282d14e7c20bd8b86dd4e6c873623f8b06dc28f41ace775b04938379c142e421abbadc355c8eb5575b84be82ff45049475b86ef9ad6c1b7e421ab5add526cc9354b5b8fff9be6ce0b6665b3aad85e5c1bde1fef0b9c9296aeab7695b0f8b8295c2dae0bd73c4d85d5ad2b708e10bfa8259c11be51e1322d85ce494b608ff0ffb829fcda560d3eb32dc22141b6e0a6f067787bbc89354a5b847085fd412de51e104b38237cc8b6685b049e85bdce9960a3eb22dc7ffc1bee177f3a65838fad0b70967046f9626ae0b71f270fd38299c2dce0be73c4d85d9adf37652b0fff9ce6c15c2092705738379c3fce0a170b9c9866ae7376d9b1a1c54e6e11e25d9b0f8450e6e12a273e12ecdd382c62c96d9b8b9c98a6cd3365a9b048685b9c2dae0a7f30cd5a66e3f4e1797047787fbcc3372e050f7585fac143609eb0ff58386c3f0e09c704438b00461d15a9ba54d823841acd4a9b84708355c1bbe649ab14dc5f9c2fae2e050f75827ac3f0e0d3515225526e147a16deb24dd94acb135449b85b79e26e2fea6d2aac4dd54ac9135689b8b7e82f529137080105969dc6c15ca091f051e93c6c160a3c20a78dc36847411771ba38d837d411c2601aa38ddfcacd63609d3258d5ac6e86364b1bb70d913cae63717f9059282494e3d5431bba8d82bdc18ee3609288d9186aea370b2d05719846c1a7a1f3d056f92fac147a0c3f288dc5cd4cc35611bb6959f86a8237380536865f86eec36175f370dc28f4166a661abb0dde86c2e6a64c2b30dc91fc4111461ba455839daf4370b0520889c06cf836421b051c9408c2e9d421bb7b08f33af837501b063b9e06ad8370ae30fff82a6411320e9305de5106eb8e60e62bc0dc368418c227393f0890e22e03709d322795406e1bea601b979c95d82803728330b675ffae10d6295925a85bfae10025d1114138e964b42216d10f68837a4daa20be8a5f5c2324d3d679eb0bec82ce41a7216cf0597824d4ec223a590619828cc4ec579eb856f967ae45567852b4f5c2e3c11c20adeb8f5c29c41802172d0fff9f5ac1bea4aeb05e4820a417ee17f50707906b414ee083d2b5952bae3ffe5ceb3a7582fbc2fea7cebaf998387ab9d71fff040b85fd4cc1574eb8fff963ac3fae1fbf233598eaab1d717f52fe599cace35668f33e059b82cdf965f33069b8357c16be0b3705bf82fd4a356636b067482ce4179e0da130a158dae17be460b3d555f5ae10021f710fff985ac15020e8106f882fc42e2e1fd7061b945ace2d75f33069b545ae126a6d2ab0b5c7ffcccd608f70fdf97f2c140a098f04708237accd709352935519ae3ffe1eff0ff3837dc1bde1f9f3a65549ae1802172d22559d0acce5671ab3ed598eacf7560bc90be487f2410521727044b85edc10ee0cf704fb8203c181e0e6d26f99e78416720d392b05925e2f75768f337e597ccc80220d5f29d5ce964eb2563ab8fff827fcf3f17dab8fff996ac3dfe1fe70fcf9a32ca35565abad559a3ccdf965f3328d58357cd19571ab8fff970aaa3571fff3d55827fc106e0bf705f78217c10fe1f7f06ff9e0ac3f1d7aabba5596aae2f6e0cf704fb8303c1c1e0a770f9b906b4187a6cab870685ce4d8e574abaf99913cc11c20a4ea255c2814e15609b70bfb922aef0224b2ab855d3cacbe566d2b04279fcae11c209deaf95c247c11c21f0ea795c2c3c11c2096eab95d7ccc1abd672b8fff85b241bee5f3305075acae7bd60ae2a595d4cac140a632aa995df4acc65717370470831dafa570ce906d0890f2da57692b2c95914aaea5708e106ab554ae11c20cdeb295c23841add452b84708259ce995592b84708255ad2574a2b38798ae1482560b253c65504aede960c971f438398c14c67a79059182dac43360e39059983684de614a2b840087dc42dc21ee12f398329af8570d430631570ae176e0def2f998287ae8570c010fff83104cc160816bc15c7ffc197e0a0d215992d84771d502b8bfa824d49995402b87469ee2c97955fcbaf99835fadf975f3305ff53f2ebe660afebbe5d8acc16fd57cbaf9982dfacf975f330b9c8293af797610b055356f2e628a0ae2b5e5c221c52014bcb840082cb415c60e8d2a85985c4aae654f33db991c2c96e60e631f3f93e2c43360c6b0599828cc12660b730fe5826ac19d60b2b047982b2c145a58f31edf83a4c10aa09bd2265836d418da5361069887dd413021f2928255332e140a684aba65d032c164a17253c655132ed8960b2cbc65c5fd41b427592b465c3a34126a22693ac983444b22540cb8bfa9bd2afe970a633d3c8398ade970801057187ffc9096093527459a12c3e922b051da29284444d20b3305e585f2c1c9608cb06e587cac146609330f9a82d2c2e96664b05318318ce8961f5d373c85e34c6c21ee3044985e547d123e5ab325c2cb415c60b230f919e9e42fc60c6d073182e3419da16ed1c1382952d8971f232a25831b2e897417905965512e15c60b233d3c85f8c137a2af8b425c7d24e215484b8746824d4b715504b8fff8fa1c14d209e905ce87f6419f94f8b85968332c1796086b3845828b2f717470b1f4356e2e165a0ae30fff93a2c3e922b051da29284444d25e0b059982f2c2f960dcb0519824cc2e960cab3f459e9e415da0d433a45831b2fd170c63059187c8c8d154e8b84b5828cc17961f49113451a2e15c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57cb227982cd42daa4496ba4bd9f2cc9360a4eb24bc5c9cd1e54497848296c5c9f966e0b347997cccae56797b05af91c5c149e44f335059dc5e16720bcf06d0938ca8e2f17393261913cab62f0c010b9682f242f9208290b938225c10ee1ef704fb87e041c1e41ad3df39245c2e720c3d3eed87fa2922f0b2d057187ffc3e6e497b071c8359416720d39053b832dc2d6e083d27198e96418660e33069985ccc504e0e0d0519824cc16661f330fa88202c11160d8b068582a2c3d5617f305b587c2c8fce08b9202187adc198a0ba91a8087de418a66e32a3f3c34c4c1657be784bb829dc107a6cab0f9b925ec2fb20b39069c9582ce8e16de7859682b8c3ffe17a337d382eb4127a0d3d059e87cf413ce0be705eb87bdc3dde0b9f05df85dfc3e5a4beb061f94b9c19d217393b8d830d4c9860adea973c2e3cbf4e17d906b282d94134a1fa5053287ce416720d390b6782cbc15be17352db38257480363a5937f5830cc1c6608d10fa8828cc1266080b068589722b6cf172d06b08298440921eeb06f585fac10360a1b04f582fac3fd60c1b070d8346c16b61f3b04bd87dec140e1f87072385f1c12b60e270bcd8271c2e76088731338bc141006087d26d687db4135223a1160d5899e11e2172d0b7187c0c6b8616fd0b8987db4122a23c3072687c241b22453d0f6a8375413aa0b9504b885d22bf4f5c47056f5be9ea2e61fff35d387e7c123e0da1047088cc4d8116ba7bed38d0e4c2e20e391d2c90a1c472d7da7a6939ff1ce14e49a734d39169ce50e0a8ea2d3c34d4e38e72870b875a69ee50e178ea4d3c33a4c34e51a7847085b7ac34f08f135539da9ce54e0b09362385d9aed4f0c35069a820fc16de17670bab9226ad54f0e6f325385c7ae54f16e326539926c894e0c3505899b11c107d4ca78478824242eae64a7869a9f71a894f649b061a994acd88e64c30baf5c29e1802172d05e485f242f6e0cf704fb825dcf64e4727051e829da8e4f6ddb31185ec9e1802172d05e485f243f92082904538225c2f6e0cf704fb9b9ea9a4f17d90b9c82ce41a726926a293c2d3cca76082eac93c5cd4191d692786d09ca1c1a1e090f3fdd830cc1a6608b3051982ccc19660ccb05e5821ac16d60d2b323d5a89e2e5a16e30fff835b416da0d8304218310c142e0917049b87fdc14be08ff04ff9f02c878e0c4f2fe3834fc99960a3520155ff1e126a543aafe3d0f1c189e74bb294385afc1bbe0e150606881243dd609eb0bfd85ac416e963c785029042a878f08e106ef5f71ecb8e1f270f8b87edc3eee55c7ae23831dacb8f71c704728299c14ae0a9f2e238247ae38f0c010b969f91c13ca0de505f28399c1cae1e9f068f8368411c2088f071c82814e9765287044f83034b98e09052c635731e2eca08651da09a0c412ba4dd905a7825f469ad58c7844f830348e8e16c704f5825ec172a095d26ec82d3c7e3e097d041782ff4ea8d4747960085ac4d062095d26ec82d3c7e3e082f0b71825f41c8a3aa515db8eb12ea8f08f10b6387b1c178e09eb05f58386c3ef61efb042d975e4af1217d4bf23db11c140a52472a958300411e24a4706f082f843fc2478706b35291eea5664c334235491e154e0a9706c78323cb88f4d8710245b11eb90e0da132c39811c1ace0d572423833a4d08f373922835211e191e16d5071c92ee2c08f0c0104789361cfb0e0de105f087f848f0e7287055351e1e2e5a0a3d209d9f01c870e1f6d043e82454d80d43878b7e9fcc2fb0f20492543833a4fa854d87850d9046c1c366bcab2c3c23c42dc6170d0f86832343dce1ed705048337cd50e172d10449421c1bd60a1b048a82fac1c361efb04439f21ad50f728706c752a1e152e7287b0b894a1e1c723a593e5d50a1e1b1a7b8abe43dc21c3ed95c87847885b8cba0e170d064687b9c3dae0a090f9f8337c1c2a4706b843c3254d1355087904487d8416c21eeb04f58346c3ef617550faa825f41b2147078bb083004507a17550faa825f413820d911dfc8346afa0f17fb107c5741e980e51073c838323c1aae421b2283c91fc5c097907a48382a5c45567106a483c28f4e20f411b3ea15441e180208f106f082f843fc20aa704738359c1c2a0a3d3603821f414fa172d209d881d43eda0c950bea9f01e2df65a130f7d5b01e6b9e08d4a603c300411e20ce93f7d825748ff60de10ff08239c1ace2901070a8341c13d61f7b046a825f42d4e0c3936bd937628ff70e393c7d9d2ec74b24bb914808377419ba7479068385c1c110e09eb0ff58386c2f8e09c7050d937647e3e61fb10249d5e41d2d61fb846795d6c1c5d7efb9c5c99bec1ace0e393c7d9b5ec977166fba08d8300411e2172d2c7d837843fc208e7070a83034172a413b064a979443eda0bd30fe9821f46cf178fb871a944eab1f70c01047885cb4827620490fe8828c411ae0e15060682e54192a0e390fb69d2ec10fa2d83051183a5c16ea653b0ffd8265c17d608471f3c5b5eee9763a58a6bdc38e4799228471dc38a5641b15797baf9982cdab2f7172d05b69f02a92f70c010b9682f242f921fc904148303cdcf70e6d309d539ee18660d330459828cc16660cb3043582dac1a567f4ab93dc2f2c3f960a330599828ac12d60a6b30b98fa1cb795547bba5d994eac8f70b2d05719acac1b1a0a2d38dd87d3418da17e30f919f0aaff7762bb059985b2c3e560a6b35dd8398c14c6174306a19b3cad7770b2d0fff83634e3761f5d0f91822742e3a0c6306a1916ec108a091132a1516ee145a0bcb05198b0bc2d8a21c2b8ddc2cb415c6744b0ba185bb419da0b2306da823d4145a0bcb0be5828cc1266096b047585f8c188a0992b15dc7ecc16e644e4be5ddc6441b1a470ab65dc233cca760e2eba5dc30cc1a6608b3051982ccc1966086b05b5834ac7d0e7f4ab05dc2cb42e1e094f0be782814ca760c330699822cc14660b330659831cc12e6086b05b5834ac7d0e4dd912ef8398c14c61fa10bd08b77aca773a5926ec89dbc16661fb305058e67ae2770a3d16bc544ee140a643ab09dd37cc3e6d) (ReplayFast.packedGroup 6 0xd270b8b82e5c18ae0ad706eb87f5c146e1f5724d78325ce35e17d905b287ce4167217f525d7541be126a0b11059690f3c55c60bb30fd9828cc16660a2b04f98fa1c6ab22d9b06f452ebed45e0b5736d7830d412ae0c0d115590ec2db5f43cf04e98255c2e6a22ab06d0959cc3da208113958526be2e7271af84ab90f3c2fea5c47351782d5abd5f5caf05378317c1b4208c92e2390f3c13a60b1f398d90f3c13a6093534fb87c3c1c725f78ae57d32bc19de59eaa657d7cbc103e5c47049f82324879e09d3398d90f3c126a17f521e78274c768a2724af97dd8bc3f2a0e150b9a91cbcf8a65c46a397c33a4119208f10b7190f3cb88e0e85071c830342fea172d2fa790f3c13a62049115587bac143609eb070d825ec3f0e088705ca832543eda087d1c7a8f9e4c175762f859a82324f85e722f351782384151d6a2fa1e78274ca2d5722fa1e78274cc2160b6f383c5f0be2fea43ceae17c23c42dc65f4f048685c34111a1ee70f6b87ddc19ee08ef054f87a7c177e0e7f0f9f8337c181a08e106c79ef3c1c2a3bf93e835ef3e879e09d32815820fa979f5f4f21e78274c2e6a5c86a1e7d3d3c3ffe5f4f2f67827fc102e083705fb82fbc10be087f0fbf832fc1bfe0a0d378190aca839f0c0120d8823c2bd9f54cf3be598acc143e17ff06bf82ffc1a6e0aff0b7f8357c1c3e0b5f059b82f7c162e0a0f0464931dcee2e460aaa67c30042e5a5f4f05e4820a41c1e0b7720d6829dc181a083d0f8290a0abe9f0cb505fa95d3a9e9f172704649a3caae9f1fff2a8782b4c13a60e25069287c94114a0ca53a1599cacc92e71ab332785c5c112e17b7043b823dc19ee1ef704fb82fdc101e0c0f07078ffa4b26e497b0b82830f4d8e60e0d053b5993e3ffe768f352793f2c2efd6a4fbec79ae3cb2f6716b2f9997f2caf96797b37e595caccb860b5f15b4918045512749704b5828cc89e67f8f059c8e9649d617f8f840096e3c2e6a3a592b5887b4412ba0be911438c61ab71f53ab059f5ae3e3ffe09ff041b82fbc10be087f3d475f63e3ffe0c3524c787bfc13fe1fd7041b82fbc3f3e085f043f99a3a931f597b38b597cccaf96797b37e595cacf9d60b5f35475da3e3ffe6e0b0fbf59a3e3ffe6a8f3d47c37fc872e42b2b547d7cccbf962b691ff48aa241ad6176b049987ccc1a161ff33c478293ca9860bdebc47c2f7c6192508f059c944dc179d508f9d2c95ac49c66095d14808377419ba0bcf05f48341c2e0e69ad347c825f4185209eb0ff587ebc442e17db05dd8376c1c0a174531c05543e3ee20ae30fff9103c110a0c85054282e9c3f4e0d970bcb826dc176e086f0637823bc15de16ef06f785fbc3fde640f04649b03c186a096f2a6182c3c140a4d7ab607dd03c9af6540eba07c2814a81f67db05875903e119271aaa207c7dc415c61fff2f7b824341a1a0b0d067385b9c19ae16d70bbb823dc19de0c9f0b4f826fc1b7e1fbf063f829fc1b4208c92fe5828b417961fcb051982ccc18660a2b04f9829ac93ee41f734fbc33a4cdb549f7861a907dc2e7264c3046f507de131e3f793d0557bde3ffe61370bfc82c942e4a0925397b8205cc7566af785028d0e295ef08e127815cbde2e5a7cf705b698f1cf8157cf78b719dddc16260ae70f7382b5c3dae0cf70f4f82efc2f7e0e7f2be59cc6c140a083f06c785ce4c9360c353ee35dddee96e7cb726bb824f413ce0be704eb82f5c3dde0b9f057f82814171e17392ddb9926a9aef731b32bb834dc92ed65778502925dc1a4e0c572ceb82d5a92ef0b513f3b9f3ac140a652b0b875f9dec8ee0bff3a1599cacc92e16ff06af82d7c166e4c77067482014180a44f3059a9a82c16720bcf06d09c7b298ef0a4f3a4b830d48e2d6477859682814df6e1fad060b8385c1c6e0e5f067f8213c2e725bb73b8d5beded76e0ae1063395ede1bce0ca70b9c99f6cb76f0c3525235aedee76e51a70bc75cedec36e0c3526db85ce43e1e543b2c9382a3a9b6f79b704728299c14ae77db0f875e6dea8760d35382d85c7c151e17573f0d586dee56e0d6505b2826943f4a1739059c8223c152e0aa706478368445565b6730385cadefb8e71eb0547823842ebd7cb78707828143e6e08e1053b5d2de1802172d0bd1820cce856672b324b97ccc179217c9041485c5c112e17b7043b87bdc13ee080f0fc0829dc107a4b370b9a9ccda966f71eb04bb5ccde8a6e093504bb994dc1aca17390f9b87fe43d6e0e0d29c1594dec52e497aa29bd970cb9e659378b9c82ce43e6e0cb7289bce9649c6561378464820043ee21fff3f6b82a041d0209d106e882f442fa20d270b8b82e5c18ae0ad704eb8375c3fae0c37051b824042e02716b22eb830d4c3a61f95301b8325c2e7264c304ab580de1c6a557329eb9acac10d60c6b0519824cc12961ecb052582b2c93a60dcd3ce99edcaa7af0d5d1f4382d7414560e2b0519824cc18960ccb0435918ea8baf4fdb24eb9675e192e173923ed5275ee4f60d2d049682634aae630a6bf6bc2cb415c61fff35139e55c3f5a086d05c185e0c3f060c17070b838dc101e081f072f833fc115a1ead0f7f9bf2c4e4a086b0635829ac146609330599830cc12961ecb052582b2ce6ae47572bab85ce4cead5757b31d99d5e74b2084ea3abd2d5ccc76084f071c8a64296af17d925a85cd5e126a0801071a9b55c14020c1518515b55e10020981044a833d41b9a09310bda5e55e10020b2d0fff92e5c2d921ec904e483724164e1f270f8b836dc3f6e1f77057b85bdc1bee0aad06d699cacd8ae17370b9c9626c126a55c7073b5b15e19d20da13dcb830d41c720935071a890f41cee7dc70b7987bcc16720d390519824cc116e0ab72dcb8302c19561751360d5ee5ed0027be2adcbc242c2d5637bea5cbdb79ce85664973ecb98eaa872f0e0d27815f65e1802172d214b82f242f9208970bdb821dc19ee1ef704fb8383c835a7697053b820f4dd2e0a653df35ba5e92f6170536555da5e1a6a6a970674925ec2fb26ab3224b5aa5e3e6e1739061e85c14c52f42310ff450a5ef9d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x453f2fef87e5c3ede0d6f2f97838e416720d39305d514fe11e27a9f05848359cdc7e4bcf0bec82ce41a7216a7292f8269adc7f43cf04e99ef2c2ecd563f84789ea7ce87e1739311f82c241ace4bcf351785d9ac47f5f4f3d4f97f7c3f2e1f6f2f97835bae87f5f4f3d4f8323c154e170f054b9f87c1d1d483f8b7187ffc14260e13048b827fcbfbf0c010b969777c2f9257df853b96f7c11c27ff30f9b56f7e879e17d90b9c82ce41a721f37065b91d7c2d6d5ddf8b9685b8cff3e6edf04218310cfdbe0ddf047090f3c13a67a9f0627828142fea5fc6bf6fd0f3c9cde0d3eb76fc5cb42dc643cf2daf822f42d7a40df256f939bc147d4adf8b6f90f3c13a67a9f389d8b5e42f1e095d050285fd49cf60e391d2c940e49bb20be90f67830a41c8a2c7519f45037e879e17d90b9c82ce41a72178f0f6785cbc8ebf0a050bfa9497ab6bf5d5f2fa790f3c13a67a9f3a6585f7cd63e175eaeafd7d3c879e09d33d4f9b97cd63e17352f2f83a3c140a0e393e1792f3ce9760b39069c9b2eabcbf7a9f2a615b97e84be17d90b9c82ce41a720c8f21e7828142e9e0c2f3e179497e879e09d32a3d5097e879e585f050290f3c13a6445f061a9f0bcc875445fa1e78274c80bd585fa1e78274cf53e0c8f331d830d480bf17f53ee35fe7e180208f12fa787f442fae093705c08235cd73e752b054b5ae7e879e7a9f0674828141aae0c0d2b4f85cd4833e0d650fd282994167241cf064d82a6c13d60beb0f7585d6c117626c2a0cfd7d3c879e17a304e99ea7c63524c06ab4fd0f3c13a6502b0bab5ea7e2e5a1fff047285db418ce0c570fdb831bc2d3e0b9f0bcf8217c1cbe095f046490f3c9e3e17d90b9c82ce41a72088f050285fd4879e09d33a5d9149a9e3f0d1f338f82384111d671fa1e78274cf85e610b35535ac7e3ee20ae33f0f83214150a0ba706cb826dc10de0aef0bf79147c1192691ea28fd0f3c140a08e105875a47e879e17f521e78274c11c24d7b05875f87e879e0c0d2cf585f6416ca0a650b9c87ce416720d3911559e5bc983e1737046482814dcde0e7706d09584a983f1f71057190f3c13a64bef068682c3419ce0cd7064f831fc199e098f049782324140a6bef0b9a836844ede0b330fe5999bc14596befb2f787f7a97df08010fb890f3c9dde0c810b7087b84182e0ca70464828148bdd65ef86d0941ba8bdf43cf04e98368419a20bb30fd9828cc16660a2b04f9829acf85e7e20a777c2cb4879e64ef0fd6830dc109e08af046482814c5de6e6f049f58bbe879e09d306d09b78c3f660b33053585fd44e4964ef840082cb4a1de0ae5059a9f3c478424f1aa877d0f3cdede0c97046482814f4dd6f6f86d082324166a43cf04e99adbc876274cb05475adbe879e0a0521e78274c876240cb0fa7828bc4ede0b330fd98282cecde17f515175e5be165a0ae305d685eb41a7a1f3d04f38275c97d60c3f3737c5cd487614e6f8bfa9a8baecdf43cf16cf8fa1accdf43cf0bd194ec2f4df1fff2fa790f3c13a2) (ReplayFast.packedGroup 4 0x17172bef6100611921fff2fa79e9bd00020ae1049385c9c2f4e0ae706f387f9c142e1f6704b3b0006f53e7e1ec000c7ffc907e67ff045385edc19ee5fdf05fb59ffe3ffe5f4f21e78274cf53e4f3f040b820dc17de087f0fbf832fc3dbe5f7f0bec87e9414ca4af70fc783034c8b60e15307f8368440921eeb040d8286c13d60c1b070d9d2ec3e76097b0bfd82fec110e50ff04ae940e417d20c293a7f8273c7e3e09390f975d3fe879e09d31e178c86c14560a330b58835e410d63ad6a87fc5ac4c8fd60ffa1e78274c186a643aafbfd2bdc3ffe1f8f0606941fc1c2a707f04e7830e415c616e30fff90f3c13a67a9f06d0881244ede3c2f0f7585fac10360a1b0599990ec13d61feb060d8386c2f160b6b061a825ec2ff609c705fd8221c2d6268790b898214c2fc60c45055282314c8fe095d281c837a4445e0da90f9785ff4afc1647f8b969ea7c172a0c95045a961e43ed9707f848c981faa0ff1fff2fdf581fe3ffe0c0d37df97efed45e0e3eb7dfc38542e5a16e30fff90f3c13a67a9f06d08812414c20d610f75837ac2fd60a1b071c990ec13d60beb0ff58386c186a0c5b0bed825ec3ef617fb06438256c1276179b04e38221c768250bf04ae940e41bd20be91f8f836a418521f2f3c6d85e742ffa1f6d0b89835f4103a084d0ba2826642eea175529cd90e6c19b20e711c1e542fe2e5a7a9f05ca832543eda0d7d123a53cfe2dc65c2f3d9f8344c2fce5fdebd9fd58fc19d25f4f21e78274cf53e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f4f7d80822143f4e179705db823bc2dde0def0ff785dbcf53e6b1f04b77ec063ffe43cf458087bfc3f7e177f357ba100316035f4f2e17b7404127a0be705eb87bdc3dde08ff045fb000415bddd01afa7b94041b060e17071b8203c103e0cff055fb000413bde501afa7b24042dce16d7047b833bc1b7e0a7f0b9fb000411bdc901cb0097d3c879e8e010bd382e5c3f2e17b704f78307c3ede8401050285c3c2e727a9f2f57835bb1c03c601050b828dc11925fdecb00c23c4161209176300c3004879e09d3420085c94140a731b61008310415c20d270bf382a9c2ece1739069a9c71b8403080121e78274cf53ed401560082204af6dac01bd4f97f7c13a20dd724d78325ba8030c010b9685f242e4e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f4f744085b243e4e1f1704db836dc3eee16f706fb87fdc1aeec001063b7a2063ffe5f4f6f808299c14ae08770437829bc153e0d9f0fcf8297c3e3ec001048f77c063ffe) (ReplayFast.packedGroup 0 0x21e785fd43ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b14 : f 14 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 29, 65, 72, 87, 97, 137, 153, 181, 193, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 29 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 137 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h29 : (2 ^ 29 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h29, h65, h72, h87, h97, h137, h153, h181, h193, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 29/2=14 by decide, show 29%2=1 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b14 b32 b36 b43 b48 b68 b76 b90 b96 b103 b107
