import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939883651))) (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110511187370119))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221748859011) (leaf 42333143932933))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 1171471) (leaf 87420906365063))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 120295719893927177397289094)) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 86321931657349))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 87421443301511) (leaf 100615582834823))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 48930482233365) (leaf 48930482233353))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (.fork (leaf 12550643867) (leaf 10671579283)) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (.fork (leaf 14698111123) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (leaf 52231030431771))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 1335331) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 1351717)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668)))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128154696961127348041973896))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 131403384971431) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 65424633258007) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311901))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362477601)) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (leaf 55531042086981))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 117111478853765)) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630687899719)) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 113812943986823)) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (leaf 100344827939109294114947140)))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 44535523139655) (leaf 52232238784587))) (.fork (.fork (leaf 61028331806795) (leaf 44535523139599)) (.fork (leaf 44535523106831) (leaf 43435743043599))))) (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 131406606491847)) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 44535523156041)) (.fork (leaf 101553901350691461298454544) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327135158341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237829)) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 65426781003799)) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622493385) (leaf 123709622493337)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 142662397308512430458568856) (leaf 67626206978075)) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 16309346531)) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 130307766132963) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65427854876711) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 1925227)) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (.fork (leaf 132507192107241) (leaf 132507057856721)) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873384112)))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 66528306077785)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (leaf 122)))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (leaf 8389615675))) (.fork (.fork (leaf 8523833459) (leaf 8255332459)) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 70926889607261))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 2089087) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224686273))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303419248833)) (.fork (leaf 4235779) (leaf 4268551))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4366867) (leaf 4227353)))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4292893))) (.fork (.fork (leaf 4325661) (leaf 4210975)) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (.fork (leaf 4325683) (leaf 4358451)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4211015)) (.fork (leaf 4227401) (leaf 4309321))) (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (.fork (leaf 4309325) (leaf 4227409)) (.fork (leaf 4260177) (leaf 4292945))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4342099) (leaf 4227413))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4342101) (leaf 4211031))) (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4227433))) (.fork (.fork (leaf 4260201) (leaf 4309353)) (.fork (leaf 4227437) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (leaf 4211071))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (.fork (leaf 4440477) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4456871))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4407723))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4407731) (leaf 4473267))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (.fork (leaf 4473273) (leaf 4440509)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4407763)))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473305)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (leaf 4424161))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4424173)))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4555259))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11677319179))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 1531915) (leaf 1597451))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 1794059) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (leaf 1925259))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (leaf 131951059927056)))) (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11543085075)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 1531923)))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13825630286)) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (.fork (leaf 16107331696) (leaf 1990675)) (.fork (leaf 1204339) (leaf 1990803))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 13087473688))) (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (.fork (leaf 16308699160) (leaf 11275624488)) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (leaf 1925283))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (leaf 13087604776))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (.fork (leaf 16308830248) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 13087637548))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 131952938975276) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (leaf 131953475846196))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 12214558774))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (leaf 1531971))) (.fork (.fork (leaf 1597627) (leaf 14227767355)) (.fork (leaf 14228611156) (leaf 1531995)))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (leaf 1597531)))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (leaf 1925187))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (leaf 16107724912)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (leaf 13825368142))) (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (leaf 16107044955))))) (.fork (.fork (.fork (.fork (leaf 16107921520) (leaf 1990747)) (.fork (leaf 1794163) (leaf 15033262176))) (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe2faa42a281518228a9cdb57cf2131454882fb502cd872483ff0bea90a8a054608a2a736d5f3c84c515220b7800b361daa5b9cadd403ff03ff81ffe2fa317c7073497d0815e16b3cb0a11ffc2f7a0fef0ffe17cc01fd00fee1cdb16142d6796ef0b9205ef42f8d17c4a15085b9c857803ff03ffc0aee1cde0ffc0fff03efab780397c1ff81ffe2f80039301cb40e660736039babd7170bc1ff85bc0078503e781fe45ee4bdda0ffc0fff03feab78039cc1ff81ffe2e97170b873783ff011b45ed6ade003fe81e140fbeba5e0ffc0fff039301cb40e5e0733039b01cdd0e72065117ae215080a262dce555816a89722015dc5b6c84e502738bc285e382f324200a16e10c50856609e521ab50d5e86b1435a21ab80d6006b2035a835fc0dbe06e4037781bec527a86fa036281c080dec047e52db018c44bba0419081b018190c068b7f02ef015482b0416e10c5088fe46bfa1b050d84aac516fe21ab80d6406b3031881bcc0df206f0037e81b984b6c1036092da18190bbc180e5d862e990200abc5c2d02122a080286c34362a1ab80d640d7f037201bd411fe9036092da1591084e49a609042ee157618b9390d5c06ad037081bcc08029036177d023fd22e4845b0378289a4207c10050b70862842b301b010d8286c2556281ac00d6406b3037c01bc00dfa06e602db216d524b6908442d48109c0ab4864805bf817e83034bb150d5c06ad0379816e10c50856609e5023f90d8086c143612ab140d6006b2035981be00de006fd0373016d90b6aaddb42d481920206c05644e90060686bf81bbcb7bc100508f2042202bb816e10c50856616db2150009ce2e9a4356a1abd0d6286b4574ca1ab80d6006b2035a812085bee86e4037781bdc0df606e2036281c080dec108442d4816d54bba0648081b018190bf48b7f02e9015682b04486c200c1ab525d21ac60ffc2de003f80b9105c98ae3d4272015e0086e2e681737aba0d0d5a86b1435701ac81afe06ef03628aa142dac10055ce0048a4361a1b110d5c06b006bf81b900dde06b7047fa16d528b6840142040106c089285720ac31681080308fe46bfa1b050d5c06b2036181bc09c6c100509042e4e435701ab40d6c2e54047f21b010d84aac5035801acc0dc006e60224a1098081005b842b3139c8200ab941558a042408930401552a08ff86bf81bbc8b941ff80ed4ab0242742c1383ff03ffc0eb0ade00e4707fe1713ab7805c78076a5581213a1614415e16e74b8d51afe86c1435701ac80de005783a37040157178421c11fe88fe422f145b8356a1ac50d5c06b2037781b140e04057840a7062843ff03ffc0e6eae175709a15dc5bec863116f4a16a05bf82e0b09e5040d957c6b7721ffe072455e8213a5614418a10aee2df643188b7a50b502dfc1701a1ab50d6286ae035901bbc0d8a05b542d9048a89e5023fd5bb885870361a15910d5c1b921afe86c1435701ac820d459ea0d8e12460c50ade942d3818e50e0087024381a1ab80d6406b506bf81ac40d8cb7860b6c86ef437821ab80d6406ad036181b042794b77209d4057a5b9d1cce0b9d2dce8afa04018241016cd2dbe86ec42d481ab80dde16da0ffc0ffe07ff81fe50fe8857a0e6d05b843ff03ff81ffe2db642e10170c0b88071b03ab01fe50fe8873643288128c211686fb435701ab456460795552201da5210e41f21ffc0fff16ce2151c54302da403fb81d4c0f0007c903ed01fac0e68ad6752bc258f5093a049f57c907fe07ff8128c5566872f039ba1ce45646af4259482d4916b3ab5305aa2ad5c03288b6145b20877903e20acb43c743ffc5b162d8843a60b608397c3ffc0e7c2d820e4d2b2d1591239f96c143bf80fb02b2d0f25040156b8ab5e5081c059b021b8b5e95866acd655fab56e080285b856ba215280a96abfa565a2c2d02cdac2c96af8ac395488078f12f0240d90dec86b5035a055116b34af396a84b5305aa2ad5c1587219445488078f5abb076d5522075c8854a95296aa04018200a11b45aa0ad4c16a8a19445a9a840b02060acb4386c1ff96a743ff80f00a9aa0f0ab15e0b36b0da0b7085c502e32b2e82628b5110e2a074c03f12c138e3e81ff81ffe2cb5165c2b4f458fe1cde0b70862843ff0b2e50b8c060a0307818400c220637031c01c7c0eb2075b03c301f440fc007f103fd017000b820632031a81ff559daad17021c017b00b36059603b621fa50a182cfe4288014380f6aa1710f812c2903b62144c086c059703f4a153459fc85e0082481ab45a048507028481f010f6aacf1422e812d009f096f30dab0401555a847d039be1f92206686ae0356811290d7286ba435e21ac00d6406b5037c01b381bfc45ae080286ad036b045b4207cb1dc0ed8ac29021c017b020d81033428601ab80d5a06f90854016d90b6a907c03042b30114fe0510028701ed50f80906242b3016a0089487e9435ca1ae957be06b0035901e7d0da006e0036701b940ac6856442b8815490c0684b30265a137826b411290d7286ba435801ac80df006ce22d72b23575d0ffe03fb81d4d609c3ff81ffe101355e681c010e0486ae035901ae00d622ca703a981e002e861cd20ffc065103ac2c138200a1ff80b1e2c6456392b265081c070b03c2a1e200ca2ac8e0ffc0fff164681ff40e3a075803e781f7c0fe007374bbd0164c3b5410050b7086511641215280a96071503a601f100fb007e257cb1c7d07ff8b1f80e72ac8e0c50ab23431b818e00eb62c7702c9876c8289810d85600139908362a6b87ff03ffc0fee071803a981e000f9207da03f581cd12ef40767546b816495eb4b12858c22bce54d50fff162ba194458b68715162a072f87ff8acb40e4e870d589907fe03fe81f7d583410050b70ac4c42a50152c0f1eaa44157f0763959681e61619410050ffc0ffe07ff810380e16073e03bc83bf80f00878543c401c990eda8651152201d71086e2c35159a8abf084ec143c223a848256a12c2d1596839f8585805930ebb2b2d0f1b14ce0a9d214243c5c14315e4416e10ffc0ffe07ff8b0790b86071b03fca1fd158281cda080287fe07ff03ffc38fa2c13420681d4d0eb087234328abd782ad81ff81ffc0fff160001fd50f0007da039a2af590af2043802a20151c2026919f038121ac80d625d0e0ffc0fff15faa151c20268651038021cdd0d5c043802bc103383ff03ffc57e207df57c52bef02bbab238200a16e11ffe054a02a581cbd0af404a302f6010e1149c17b14cec12292bca1bd60e6e84a302bc2bae822c018600a3e22874f06a1270359a9be937a90578564707fe07ff03ffc0fea873442bca2fd87ff8a910393c3ff95e4c1ff81ffc07fd432887f79522079395e28a9100f2e930609d2059515d903ffc576624c0430501c800eb4078703f901fec0e70abb103f1a15d42e9c85e0381b07d2498107e14981174f0e8307440ba1c1ff81ffe07fc038e01c740eae075803c201e140f9c07cf03ef01fbc0fe007f8039baac19098a177a03b52ad9d0b1e2b924282893000ffc059615aa87e78286010e0498007fe02cb01f9d56f485e003ff040cd0d5c044a435d245840d640f7e43670187808d01b510266a133109721dda56d52b7842f59654822521ff80d7086ba48b081ab80d640f7e43670187808d004cd4266278840f6684b5025a161583ff0156c0870106c0819aa3340d5c07e74380042a00b6c85b552ee816440a182b5508312406939bc1ff80a20050e03d9a85c47bf4100556708788020481db55488075c4288810dc092a044a435c21ae50d7486bb435701ac00d6406b3035f01b040de2047d4e8e0462959681e60506697820b708fff1595217140b8c0739559581e6154882af35575043824b907fe07ff8ac7c0e4c072f039baac890ab68bf61ffe072755222b03824c016d50dde86f1435701acc0d5a06f3035d873e056142b1055812a9100edaa72e561a1399155d075d83b6aa910560e1d720f1eaa4403b1a10dd57fc1ff80f2cab021576aaba83ff0a9103cb410d8092a45ba086e44360a1e4476215caaf44360aab140d6406dc037809cdc2db442a08b9418a155da8637031c01c840eb6aac238fa07fe07ff8ab8920268651038021d600e6e86ae0b60103383ff03ffc55982ac8428a81d240f9e84840396aab54299c153a428407ac8b5b851a50db486dd435701acc0d5a06bb0843920987ff81d440e6693992caf0fff155f01c8d558435fd0d8286ae035901b0c0e0006f04bbb2ab043ff01d204bd81d620ecc076203b181c200e76aac20b6eaa500c4f0fff02510128c39241ff81ffe2aa803b521db00e48865102bba83483ff03ffc55060722039601cc80e6a0737439c81c100ca2057702cd89f314d56287642f001bcd0dea86ae03590142c1afe06ef0362816d90b6a85ac1542a143c0a2216b74395a1ca909164fce22e412e411fd07fe02bc0a9d40ffa043702cd845e854f01399083605290a334143c2d6ea5d4276f065102cd8a9c10a1e14572d6f1399021b845b920d804950a52048a83ff03ff81ffe07f543fb81c600ea607c903ed01fac0e68876742508a94d20268700438121ab80d6406b10843815e4819c116ca2dc15e44af08437215306824341a19480caa0697035201a8838d017044312a48740c2c59c60ffc0ffe07ff814285428854702a28a860545407f403faa1fdc0ea6078003e481f680fd60734424e8127c091486c5435901bd40af210364af107fe07ff8128c093c04a0039181c980e5a072f039981cd80e6e8739024521b150d6406f502bba87687ff03ffc0e0a84a30e311c7d020021ff81ffc0fff14fe21018080e0704438301c240e240713038b01c5d0e34071c438f813a80ca2057a13e1240d9511ca27a0ffc0ffe07ff8a7540fe607f403faa1fd80fee075203a983bfc0f0007c803e481f640fb407ea03f581cd139b6057902150164c1ffc1cc512fd073ec0f7895fb52d72143409c604e203cea1e950a48052f146ba7d483ff03ffc53928efe03ec01fc10e66865102bd013a8b8845510206c99ea080285b843ff03ffc5312854902a50152c0e94074c03bd01f080f8807d703ee01f740fbe87e103f101cbd0ca2057a0275010a8535a858f02cb0977c3eaca6750bc028d003eaa164c4bf428dc0e6281ee10f5aa5ae42868138c09c4079b549507a38314215810dc886e5435701ac80d860700037801bf40b6c85b55029897d14bba06084304a19040c9004822dbf062843ff03ffc52a0851503a381d240eee077903e181f1c0f9807cd03e7a1f480fa60486031b01cb539ac065102bd0a5bd0b1e059613a707c694b1210a852b629524aa221ab50d5e86ae035801bbc0dda05b542ba05b382150a56c0c1086fb435701ab40de6a5520bc010364379a1ab84bf428dc036d17028aa2040d80802a57947df07fe07ff8a4890948073c039f01de00ef6077e03c101e0c0f0a878703c401c9939a4065102bd010a949cc15980dd406ef02d585b692fd0164c4e9c07754e6281df539f628dc12d721dcd09c604e2028681dbd0ee285240297815210db486de435701ad40de474720ffc0fff14802112c0e7a074803a581d400eaa075603ac21d680eb607234328815e809d427cc42f00164c085425fa146e073140e8c874452d72a1d90a1a04e3027101bcd0e80a8de0e8507fe07ff8a3680e440725039601cb80e640735039b01cdd0e7007390328810a84cb80fff146e01ca90aee0fff12fd0164c0e569cc50286896b909c004e302710a1d90e5087294379a14900a5e5a160b262767507f05781467a151820268700438121ab80d6406b80358970682ca274e94650164d462c40cd0d5c10a83a3907fe03c081e110f0c04ea5069042a03ff0a2a50bc028bd427501ff00eaea2e60ffc28ad0e068a2d40f9c07de03f781fe12dbca2c10fa207e003f881fe92dbc9f314602a88e2a8907fe03aa01d5d0eb29f32504684ea145221d500eb2a0d2514287db03f02834944ea18280ff6a0d22a88412a50cc288e0aa20a25c512c87ed512907cb5129289342f68412943b410054c6a287502080a21c207c1ab50d6886ae035a81bec0dec108b50ed040042170a1680b70862848250a1d90be005f10845a1ef90f4c86fb42978130c0d5c06d109bf10364f990400424025b2c501e96a3023ba11e12bf00464027e8105c090284ca432e214e8b4e416e10c508610030881f440fe207fa02e08a1454c6a04005429213882daa0478420b813290cd08652032e16f5822207a98200a98d40820040f4357a1ac00d9606d7141e81ea5507e07b552fd01f015058852f02868118c280c11584c3411e209b216d50b660131008ee87c04231814090a7c14124f9890364379a1bd90d5c06b5035c01ad0b83498d408eea61a1413a138cb89c1ea50f3e87c053fd07b583ff01ff00eae07ce03ef01fbc0ff02635140581ff8501e0f7e532a01ff84fa204c942642138c09c404ad4ffb04004b6585a8c2e4413224fd627f7023ba11e108d007fe07bf21ff8398a25ae42700138c09c4045603cf21e9d0f6685240297814353ea416dd0cae865b4b5185b540ca40656033301a900d46097e42ed17048200216dd0ffc04bb025f0107c399207a74c92811dd1efc84e4029782df90cb4a61a032a81ecd0cd6050d0aff01e790a4805484d2a2643c36d41ff809c004e60265212ac3cf43ffc4f8c27c2438501cf44f701c961ffe071403a589ee039743ffc4f7a843a038221c193dc43ffc4f6e872003ad01ce1094697821ffe266c039101c8c0e580732039a81c140a160fff13c201ca1497625e513d3212780940122a1ffe27a342c7a75887ff89e2c0e48859302dc23ffc4e9c0731538b8814d4cf68609430421c09085205f80359073140dea1cfb12d72171d09c406000e53046d13c289de81ffe07315355a73287ffa77b87ff8134009c62756424d09dbd0b1e2779039229dc14d5699ee2ee284730238811c80cb8a5be0329073ec0cd057ae0b201cc64eb20fff13b081cc54ece07245355899e939945dc50cbc8654034c810a839f698d61ffe267e133da9aac0e489771531aa975832f43ffc4ea205960e630fff138e81cc54e9a858f07ff8166c0e48842a4bbf2708139d816401ffe25df039229aac4e88267a3ac10fff0287814440e56872a4b77212a80a3e271239f7042902c8099e808549cca0c50848202d48124020f05b7e1ffe072447ff875812d6e850f0288812080916072b439521878284486180e7da1a5d0d328652032a01a800d4c825a4d7c858f1384099ed1ffe05934d5906fb437f21ab80d6606f13a390697434ca19480ca806680337819b4098c84ba02671a718200a3ffc14fc054102a1812780940048a4361a1b110d8a86c6435701ac00d6406b5036481b500dc806f7037d81b5c0df406b1036981bd40e06060943042483c2ab605f20b67855610e529661021489afc4db2072a522ba13d9083204ee4207a1088084691260954051f1365873ec0994a58e4334219a90a580652032a01a900d001c680a790697434ca19480ca806680337833fc0d4c04c64269271a009b414f24cfe10064d509cfb434ba16580ca40657135b210a533e43ffc4d5e8543025109a600e4895650e550fff133da73140e48938049e5212089e3c3ffc4cfc17130b7701cad2df6072a4286816584d3017ba133da4f280e4884774232a5808200a3ffc0a8204a2024f012800e48848a423c21b0d0d8a8452035701ac80d9206d4037201bdc0df606f50304a18212d9e1558427d21068e6f410a40b2c2671107421bbd0de086f1435701ac80d6606f3037281bf8f67412780940048a4361a7b4c362c100509461c7d12f02112c089e045103a401d400eaa25ec4285010a84c4a0744532d273ed0b2673160b2626350200210084c8626524334272f8335c13290990853a1324811dd08d016f54e4da1870b4ec16dd0cb696a3032b0723d0d46560a080084a902558105c0e808478429205a8c2daa074643a1214340a5e167809eb05b7429d814e42ee29e07432e219790ca40654033401a800d3204ca4264a18910b9a5bea4bf4260b022b0164c3a021abd02760986808f08537025684f082dba189d0cae865b4329019580d2e06a40351871a02bb817044312a18c10c32447a39f68697434ca1a690ca40654032a8195c0cf4065e033c05dc409d80456023c21884095a13ce0b2604680e62873ec4b5c96a32cf3062842b3018250c10864112f4a16ad4b5e1c020e76859b12f3148e8314216d920fc16d60a1054ea0dde86f1435701acc0dfc938233d89762398a1cfb3a31062842db216d50b6205b02071060952e98608832a01a64e7dc1209258495ed2a888433021701ab50d6286b44e88068600d5c06b2035a81ba80dde0702037b0556c2c4a862842b3012091f8c1a5d0d328652032a0195c0cbc177108e91cc539f7062842b3016d90b6a864102d5a41a90d5c1baa0b6ea59c0b7aa195d0cb4865b4329019540cac06a4033581a8c38d004c94b82243e40c4a85da40a305b7432e219810ca40656033401a800d4e04c94b82243fd38d005da088186258240212a80a3e159549c6219a10cd296db03290194c0902866c033801104b00c12012e2604ab0afc049902654100546928408489107fe07ff03ffc0fe607f403faa1fd80e2e071803a901d4c1dfe07c803ec81fa80e68a51a424d029f80a820543025081274093e0767424521b0d0d8886c54363292ec0d5c06b0035901ad40f3a86cc036a01b900dee06fb036b81be80d6206d3037a81c0c0a18060943042483c2ab616cf03d2a598409c2251b03c9a55102ab0858f1294273ed0d2e8652032b819a008540477423c257dc08c6045203d8a13e909ee84a90277213190972140e085405b847ff057ed2ddc1713023ba11e10f78846302290140d3ad813ea2a7e75be1ffc24c84241094454a28050c0ecf0ffe0bbd0142c3c9c10050c508ffe02b30938c0ece977a127888ea90810045b0ad3011290d7086b9435d21af10d5c06b0035901ad40dc20700037581b941bfc0609485f2166423e41127432085aa82160421d2b4c06ad4357a1ac53a2006ae035801ac80df606b70381091283044933049bc8592397f06f3038024b2917e893350866042e0aa221ab50d6286b44e8801ab80d6406b5037d81c080dec06084aad9625820823aa87ff010ac45fa042a0f270ffe125f81e4d2ef40767428608bf50b2a042b397f04014262892bd08428e7e0d8686c5436321ab80d6406b5037d81bd40e0606094ece86088b5b91f6828583ff8495007674b5b810dc23ec929a4940041047df2292424521b0d0d5c06fb10bb2454821489154492e8492024521b0d0d5c06fb122a060887ff0919c2a8886ad4357a1ac50d6886ae035801ac80d6a06fb036b81b140e0406f60304a18212ab6048a42f9076740bf607a543cea138808840497024a8164c09008ffe0220012ac2e620481432e219750ca406530334019bc0ce804c64ab104948097224580f6315444356a1abd0d6286b4435701ac00d6406b5037d81be80e0406f603042556cb30c91243de413e547e413ea3a205512091486c44362a1b190d6006b2035a81adc0dea07030aad84498286850382dc290a933d8060842ef08a3d0908243b42cb015440ac886e442b9a28a82b9815690dc286e3435701ac80dd406ef0377018a10acc0486031a018d80b5605b442b905b38b2ea10050b70862842b3011290d7086b9435d21aed0d7886ae035801ac80d6606b5036901b580dd806f3038001b400daa06f8036c01b940dba06f106ff0158d0ac4860842cd816680ba4041c020d8171d17fe171802ee88ff50a34051d031a153c831426da82e3696cf0b2d8849d0c82053e02da2449d092c8c1a0a1a13ba093021340b690401431423ff84754851b028e01ddc0f8607c943e601f480c6c078e4b2ea8f510b2c22680207a8f540ac686e5435901bf40c10844202fda3ce8213040191d7818210bf60401422104845080285b7421301114088804240212874a90f4486ae027101b580df206034b30817540a0807b74283012e80a5404dc4339a19d10ca40653033401a6016fc84af0e7d84c78200a1bed475286ae035692ba91a4a39e82dc215980df886fd435801ac80dc006e502b1217482a94110c84ec41f00c12860851a52110c213a8445082481b480dac06e1037381bcc0df2070002be076742ab616610225210050b708628435ca1ae90d7686b0035901acc0d7c06c8036501b540dc006e8037581be00d8206d8037281ba41bfe06dd0e6f05b3c2ab0a35102b121778084e042802e3a180d0bee064911b0015212212049002470162008f816720acc0a7f11ab88d640b5410dd0230849182cc81661181c14340a24051102770167108c013e60b70856602e9015492cb6058502c31127890884018200a16e1467a040f4356a1abd3a2006ae035801bec3a5486e2248b044a435c21ae50d7486bb435e26b283a0c06ae035801ac80d6606b5036901b580dd806f3037c81c000d9406d5037c01b600dca06dd0378837f80c1286084e6f05b3c2ab615584b308166c0b3404430200a16e10c508566084ea48600b68849003208123c0c7285fa4324817480a9085624213810a04606850d027704f9828a213b428243ff80fe8908b4251907c82dc23ff81ffe04c502f608bc90b88075603fa21cd9094671b20802862847ff03ffc455422a4428a814680a36071203a381d240ef207c703e4a1f300fa40484031a01cb509460438091c81d89246285050287014400f6e87ac5166a10200b260468030f01129455c4d5e0802a2c1435701b900df61d2a4304215cc084c10e64207a157d13441bcc089486ba435e2467d0d6406b50287014400dca0dfe03dba1eb10c12860842c9811a00c3c155842cb01f1908b0061841550ffe07ff83bf80fd687334251971087ff03ffc44c2075303c001cd10870229642a181274093e048a4361a8858362c45e50a200410451110b20ac50608437da1ab8ad6c16e10bbc044a435c274180d5c06e10ab510b244fd051f0f06a6f5108c81edc504fa194809f8067a36d3107c0304a18212092040142dc21ab40de607000207a7674089486b9435d21ac00d6406ca03670557d2c2a842823d10427253906ad435a21ab80d6a06e4037d81bd8f67410050b708fff112ba129c095007264251810e02200132e08028fff10b72112c089e0450022881c180e7a074803a581d400eaa075a0241812140e4684a3021c088fd0a180509039da166ca474766c44768593111ca211839da166ca9d4189d0a26050e028801ced0e8c874450ba811a00c3c074f42cb016d90b6a85a702d6088744446864403182185408ac82aa0c5096df431ca74250e009cdc38ed06a543532194c0ca806940346815ec2c641ab80d6406cc037d81bd5089c18a14406074f42cb016d90b6a85a7110421920ad5c18a12dbe9690431ca427037dc15f443268612030b018500c301efa03a2286dd0ca40657033081a6c0d4021df10f90115c23ac16dd0c4e87fe029d85dc50c48865d4330217950bb00653032b01a500d5806a702c7218c10b5a219e0e9b05b74313a1ff808ca0468102b01d19438a105f432ea198124488653032b018800bca85d6035601a9c0c60a19e03a6a16b40c8a85290296a1a38200212700b4804784208812350a3c0522027ba1d010daa84b2035801b34266c16dd0c4e8693034b81a900d560b7e4e34018c1433c074d42d6815580bf8058e4322a11a00a52052d03a321d0912fe04cc428025bd8366411200e84852d02fe819150b5805b44e78a73a40df8971509ef04804313a85dd08ca205610bf812050b482180432901a9040da9c6803482819d0ca6052303508624431841a3cc49419710cc08652032b01a3c0d4006a710342096822ba0ca8e83044a8287014400e8c874442340186008b0832a42be849e02500150c091486c34362a1ab80d6406cc037d81ac40dea06094e8f9d6f87ff87578423e8429021c8747d087006ad4357a1ac50d688722039281cb00e5c0732039a81ce00e080724435701ac00d6406b5036d01bbc0dee06fb037681be80d8a0702037b018250c10955b1029876740e62872842860165039d484ce0c8216ae0b7086284e8c274b8424e8b7f0301a19200c9205b442a421240b5a418a10acc05fa4b2d819040a9085b4424c921887ff875a83b361d5a1074083480e580732039c01c910e62859142251d6f0c13062743ff03ffc41a0a0d2039101c940e5c0735038201cc10e62a0951074a18580c281efa022b86f0441e804754bb8a19750cc092244329819580bca86940353a0ec8313a1ff80cae9d164329017950d2606a402ab018c10b5a163a08ae836e0b2c1d1c42db216d50d5c05a8037201bec0c128608493c255612d1a80da1ffe20ca105521cc50c3c072b428705a302458814e3586850e41970fff039227c89358684fb02881ecc82dba189d378220aa430e0186841708652032e01a5c0d48177105bf218c108ea854f02d1859cc32c416dd0c4e87fe032b81a3c08ea97714f03a19810bca865602e581a9c22501612414a0475429d85dc52d48188a0cae865b4329019580d4806a3412d048050338120540da86604329019580d4006a70e34062287ff8118c3f54208e4f6ca144035867b5a0800848047ff873283dbe9f224d6181cad0e54968c09160119440a60731502b07ffc40b220671034081b50ca40657033081a800c44853b0e34211e10d4e8411032b06d480cc012060900865c0240a15400b4816120b1281760900868f4348a19480ca8065c0331812052ee2043f36a5058342c12153c0b467bea0c2c06140f7d204b8237011bc08aa603a0b2c20362dfb05b74313a1a5c0d480b7e430986308240216dd0c4e8fff1019219480cb80697035201aac09029c68024581229406c0731430b0185016fc863042fe20068314216580b6c94590b6b0400424023ffc0cae0661034d81a80404404814bb8811e108221b520246a1cc50b44741e0b6e862743ff03ffc0cba865e43302194c0ca80656034a01ab00d1a06a70e3405c110b9405e542ab01758400c0630430a015ec0e62858a42cb016b02dac3ffc0c8805ad0322a14a40a5a16700e53048042dba189d0ffc051e029b814e00a641fdf431e87f940902865c432ea19810ca40653032b01a6c0d4006ac0353843fd0c60861f02e51f5a87ff8122c0a44048a4394214c0b02c100109008fff0fe3018890d4086a14351a19480ca60656032e01a400cb60481423c2122c091804140245216100a60073142a425a10e8e412010c4e861c030d07ef10ca4065c0352012050a4618c2080087fe07ff8195c0d1e069b0350011e10c4a841402f2a104034a205c8081181cc5099891fb3a3904ef0f6c87b7d3e4484804313a119408ac1f7c430e018683f2e1f9542900148409028630433021958353c185c0c2a7bea090085b74313a7e090ca4065c033a81a5c0d480481427602df938d006304279217cc0b4a067c4a9d8c7e8200219e809e484f442762104cd5ec7dc03ee286180fab819e80d4004f24311213b138d096370cef1f233eb304804313a1ff80a7005320290014840902865c432ea19810ca40653032b01a6c0d4006ac0353818892e088630430b85a0c2f2c7d183ea08652033a81a9009d81c680279247e8311416dd0cf406a0027a213c90c44862342e6013b10c987c36080087fe07ff0185c0c2a1f0d0f89a13b00ca40657033d01a180d2a069b034f013c10bec0416020c0104c2dea95f80b9b25c810cba865e42d3017950ca6065402b4215580d28068d02b590ac828f9f1f87ff81c9135361d8208801ee20f7c2185c0c2a1efa0f86813b03e268652033d012c0278416dd0c4e868c034981a5c0d487bfe0b6e8627433b219dd0cf086794329819500caa0656034a01a980d34068e031822df90af605ad02ab058a82dba453c313c1ff83d5a86520336019d40d4804ec0e34012c009e4867b433e2194c0ca8069c0350819c40c4486254b00a18700be817960c301edc43291ead87ff81cc135361ee60cb8177102581be687ff813ec3daa04680e49177a0f661ac3835701ac80dc806fb037a818252ab0182209009a180f4301ce80ed0070703b281dac0ec2075f43b221d810c300590030f06da80ebc851f0f56211a408b41ead4329019700d4804814e34015400c4492434bf686a1833d1e948220012013d3a8534029a814ac0c4486a04350a19480ca6065c03310120508b26d4a08b41e93432901a9038d006224350a194c0cf604b009e905b743ff019e80d3606a0027a2188d0c4484b10e34217950d4a85d935ad107c0314218250c1085f202fd840cd0d5c1e7942c7816d90b6a8641345306f303800556c3b3a1e5b0f0e079c03cde9e500e9d1e430fcb1e6c4f1aa79a43db41f140fd007e63c0904804313a78d50a2e051803e081f280fa01a280d55811a00c3c0623484689fe8200212010876043c021e81c390e2087114387a147c0a546a6608008480422601134089c0e7f43a0a1d0d0e8a852a030f0147c0c3068de0900862742ce816780b3e1c3b4d67a11600c300468030f016090b1890f70d1f05b743ff078a508d01e274e06878110b7405bc03d92179508b06f060f7a0f7f3c090468030f078840f6407b40eed9d18822c018603c0e06234e3d04758200216dd094a04a603be21dc10edc877243ba211a008b0051f0295013f9346a6da6080096a30f03811e108ea841337cd053b0bb8a5a90312c776c3bea07d403ce21eb90f749cc5028f811a03bf016a3022b04768cdb2127008a86b823bd807aa43cca11600c30051f0d5e8740409d813ca08d0061e0da8811dd0cae865b4329019580cea067e035201a8c38d006224da2a18600a541e8237d4775208b004754dea2195d0a640652263b040042402104808220413020a076e03b8692240921074582ee204754232811a0090292430f55079c43d721ee90f4884e1028f8135508d0169b0337a5dc823ac76b80f3887ae43dd21e9109c2051f0e25011a02ee26b823b5407aa43cca147ce33c11a036a21b68423aa14e00a640657432da19480cac0675033f01a8cda2c16e124ac18a20dde86f04378a1ab80d6406b3037981b380dca06bb037f018250c10955842c78166c0b2c1d6f42870144008940fff039101c940e580732039a81ce00e0807244398a1cad0e548468030f0186008b01d424da886f5108ea8538032da71e4311416e1099884cd4b8c0174c2e3c3ffc0a0a1d644b3f871f00a0e1cae1ffe1d600d61814303924166c2a1c753a2d2e1d100e8f874d8eac4166c2a1c75423a7886fc437ea1ac00d6406e0036701b94ea64144c0b361172097188fe8200a16e10acc04100207a15640ac4855242ea01094265c3ffc0a20072a49120745808b06eee38f086ae020801005081e85593a5505960e8e216d90b6a86ae02d4016c40df649e21ffe050e0c8f211a0395c16e10acc06df037201bec0ac485634304a17480b2c154a0ba417ea080284350218040f82cb016d90b6a85a8249d12240b7aa195d0cb68652032b01a900d46487a0d5a86b1435a21ab80d6406b5037d97798314216c0e7bc16582db41ae10d7886ae035a837f8e3c419e90cf686520329819700cb06ab20b6e85e202f20b7e821c044a831ca1c010d5c06f7037d815d0b78c18a10acc1c784304a1ab80c8206ea0b570522359b062842b3014f40c8616b442d5a1ab80dd69c78435806fc8222921b82dc2174c25bc1ab837dc1ff81ffc0fff03faa13a839a41ff81ffe07cf4275072d83ff03ffc0f0a84ea0e4d07fe07ff81c1509d41c762d54731e08cc16a308ef078c4286878b834ba1a650ca40654032b81978b7ac721ce5d419480caa065c032d16f582dba153822a285550e55a19480cb80697035202df938d016f5432da19580d467272090085b7432b81a802bf015840240a19790cc08654032b01a640d4e0b7e4e340596087fc1201391e15f80ac2012050cb8865d4b6d819480ca6066803339c88832ba19692daa0652032a819980cd6097e099104804ba821a5d0d32992543290195008ca0657032f1680821f04018377a5d003784196d0cac1a8e0de60700241f05b84314218250c1085f902fc0180417fe06394b4685c782dc218a10bde174a0f2b123c0c4f04004240216dd0c4e9c09421e817b8384e1c3d42378104408261c530267219b10cdc8652032a819840cbe6f7209c21c4a083e018250be404d54339219540cc86f720cb8865d432f219810ca40653032a019580cde0674034c81a9c385413560800841238751bfe0f2304004e13811d50cae865843290194c0cd80673034b81a900ce004ce4270870a8082270520c4e85f50ad49c13829a014e42ee2865c432ea19790cbe86520329819500caa066f033a01a640cdc04ce4e09810010880041309ab05b742e482df90bac05d9022104dc82dba189d0b7c062d309704804313a6fbd0b3a059f03eb01fb00f22842b0da086ff433ee1ebe0b6e8458030c06ee90b048652034921a4c0d2e06560cb4019f416fc85cc09e91bd84238011bc366c842b37bf04050801040042098186009e8867a433e219480ca8065c03319bdc82002101c0e326d0608ca04804240a1100da946e6108b0042b0dcc816dd0ffc1bc1030c06ee90ca4065c033a85dc408ea86584329819ec36d284f4427621730375c85d90bcb069b434ea19480caa065c032d05dc423ac16dd0ffc0657033d01a6c0d400475427a214ec0b98062242eb85e582dba1ff80cae8658432d2196d0ca40653032a819580cfc067b034e81a8c0c3004f442e6017950bae09ff429a86228201840082002156c080a1b8b0dc801e500e181b6837151ac3428805aa90f64071036d104120801040042dba189d082204130db7219480cb80697035201aac2ee204754d99219610ca606700d18213450b9205f5029d014cc16fc863042eb817580b5e19160cae066f023aa14e4268c6b282254186027941001090086274da8811d50cae8658432da19480ca60656032e019d40cfc06a4033101a8c08221b520240a14ac24786d160b4812360a7605340bb8a19710cba865e43290194c0ca806a0067f019dc0c3c062244ff21860275c11c008de1b350d9d86ce108d06cd20f22917942341acf823401194d9941194d78c101020041c3135361c460800848042dba189d0ffc1af10b2ea17c835f88652032e019cc0cea068403520120509d80414021f8104c0b48048d43312198d0cc88653032a019540d14069c033e01a440d1004f00d7a016110ad098f342b4a1e2d0f12878c42e5015b00ada050d02920179534a805d9030a01e290c60852d09bb0400433d0104c35e8078c4d622143435e41e2e358696aa430c04f4822006bb90be45976080084804d71219480cb8048142098169009a8848d433921954332410010cde68ba0b6e8475432ba19610ca406530d6aa19ec0b9805ca09e9124f13ff05b7434601a4c0d2e0b7e42bd996883c8a14383ddc110409380455358505b8431421ae10d7886ae035a9aaf8d5b844a821c117982d2011e1091a865843298662833aa19dd0ca40654032b81978d56416e10c5086b8435e2467c0d5c06b503c4a1bcc0e000dfe24b1177108f104804313a14580a2e0518028c81dd80c5607c542860690d08d007b64d2306a580f1a843802871179827084249217e134e0c5087fe0d27817900bc4103b434ba19480cae066f034781a780d400410022b8154008f0853b029c869450c3007ab4d3881e690bec05240d37a55110d5a86b1435701ac80db406fb038101521337618260956044009a305b842b3069480f3485240d2a011290d7086b9435d21af10d5c06b0035901ad40d9e06f3036801b800dca0dfe026784c700c1085c742a9017782b1440680a5e15220880134e0c4485890b07050d03d5a186008b004f242f2017880cf49219207704290d18a1438d19468b508521a340d18a10a80f1a8510028701ead0f6c8458030f013c913fc908c0cf51a314d14010a83c6c10a8d12c10010ce0041309a905b74d022175c3434689e0c9041c20a2041d6344805e208bc878d82f101e350a20050e03d5a1ed908b009fe423b257f033f410e00bc41e360c5085960c98216a00b4e19b94d04a55110d5a86b1435701ac80dde0702083305b58314242a0088e05b542d9171482dba67d408ee8657432901a5c207685cc02e5067400f5685e403c6a10e00a2045e60b6e853b029c8679816fc869743290195c08ae11da0df68dfe435701ad40d5a06bc2e0d05b742dc217200b9205cc02e5067350ca406730ce801ead0bc8078d421c014402e84060842fd8110809b607a148251318822c013c52a8211da0cde067a03500134809e2079a43d5a18a10c4485e4030f01e352d5407b6421c0583d2e94968c0298817e431cc4f1c0914954420d9048042dba189d0c508ffe0cb3811dd0cae8658432ca196d0ca40653032a019580cb80665034201a300d2606a4033d81a1c0d2c06a9034581a8c0902857b0cb402df90b9605c902e60172832ee197e42d1016990c7c063b0c98218e809e8059602f2018890c3c07904b5501ee9087017420b46059fc326442aa0c4e98f342d70162d31ee856e02b785678200265bc0b1699720c9418f38313a3ff832d4169a0c4e85ae02d7863cd0c60863e031d99498ca585b782dba14ec0a6e1771432e219750cbc865f4330219480ca60654032a819580cae0686034481a540d4006a8034a01a340d0a06a7023b215ec32920b7e42eb817602c6c16dd0c508ffe02e5817240b94192f42d1016990c74193042cb017900c44861e03c821ee90870050e0ba105a302cfe0608431ca19202da45c302db410010c4e98f3463f018c10b5a058b420a815a50ad415a20d2e86994329019500cae065e0bb8847782dba624131ae85b902e5817240b94190d023ba11d92ee28afe032e219480d1e63920d5c06ad2a890480432ba19610cb286520329819500cb80665034081a100d2606a4035581a1c0d20068b0bb88120531c218ef4c7818e4824a214c80a6a052e2cb907fe07ff03ffcc71c61d4313c10010c4e858e4c722168c0c60852e024a210780ab085702c9b04570b09057602b285678313a1ff81ffc0fff02d7016bc0aec056503182168c2b3c12010b6e862743ff03ff81ffe18b442bf0160015fe0476432ba19610cb286520329819500cb80684034981a5c0d48068703458120516fc85d702ec016390b5c05af02bb015940c60863c0acf05b74c53811dd0a761771432e219790ca40654035001a6416fc85d70c45048042dba189d0cae865843290194c0cb80693034b81a900d20048145bf2175c0bb0058e42d7818c10b46045702a80584830d062282dba61cd0bae1886432ba19480d2e0b7e42e581728bb8416dd0c4e84774bb8a19710cbc86604329019500cac068f034c81a9c16fc85cb02e5016050b46061a0c6105b74c30811dd0a761771432e219750cbc86520329819500d400694034c816350bb00b7e42e506228240216dd0c4e8657432c219480ca6065c034981a5c0d4806900240a16350b1885d802d782df90c6085cb02e50168c2c0c12010b6e862743ff03ff81ffe060a0305818300c1a060e0317018bc0e3c072003ad01e1c0fa407e103f901fec0b7605bd031601ff10fec873843288128c09d4057a02ad85df10a1817640bd705f4d0b2c07e84c04860302fb8980e023ba195d0cb68652032b019700ce60681034981a7c0d46048142c6a5cd50b5c0493029d05f102ac4120108ca5f6a08aa05a40bf7847883ff05ffd08de17e442d2016090d208653034e010a82f2c10012fe417ec4bf3810010900865c034081a4c0902858d42d7010742ac411540b48047542c1219610ca61a42080097dc4bf2016310d268652032b8104823ac120108ca046f0240a19710ca4068f02a80583824025f5c0902865c4329171d8ac2211940cae90f70b1906284bdd05510209410a802daa16d920f806094304219040c901558431ca4270372410010ffc046702c6a155c083c042003f1a17f809b85c160d5a86b149e3a1ab80d6406da037781bec0e0405b54304a46a030441ff82f348657432d2196d0ca40655032b019f80d3a06a302f2a5cd5085405350bb081ed10a1a0f7f423409fe83ff05e080f2e85e54288014380d36869c434ea1ed11efe86520329819540cb8067e033d81a882ef09735429a814e013fc846f09e5042a023ba5d840f68850d02340f7f83b5a166ca94410d890d41c08b5ac12012ee20478423ba115008c81206242416ff0901045702c1a1a410ca606580afc0120108ae047842c1a126c2c441a3e0900849b024e1753822b05d5d0cb0865b4329819580cf606a30279214e03114120108f095f8024d814ec090296a42e6b10f60b6f16ac2c9d05b74313a182c0c185c860c1286fb46ff21ab80d6a06ad035e054fc22541bed0dfa86ae035901ab40de606ce0a9f916483ff03ffc0e0a857a0e3b0ffe2c9905b74313a182c0c18188a0b6e8627429105c9c09aa84d44270817b8099c97240cd90670432981960afc419480cae57e2082e11e22c52188e0cae06a009170478832b8115c23c418a10c728bfe2de305b842ee0177c30441ac036ac41d031cc19690caa066b2bd70fff03a881ccd2cae86ef4378a1ab80d6606ad035d85510225411203d44189d247818920f589469428687b7824d81270240c16d90b50122a2df2189e0bb42dfa2aa686292ddb117108fd06ae0dad04804ac21680835801ae42254422c0b708566214f16cb2bd905b74acaa554d0cd0866b4a19a192c0ca40655030b81a5c0d440b7e430c86248314216cd0c7296260ddb065c432f219480ca80668034c967d832ba19690ca40655034b819acb3ec16e10c50856621e915e34313a19a10cd68652032a81a5c0d4806a20af5018c10c36496a0ffc0fff0809a19440e04873743b521ac80d62421e0a1e0511272706f6241f062842b301b680dd406fb02a4216ad0c8418262a7e901d2219050e028807aa83ff03ffc0e4e857a0f2d12080cb9065b4b10a19580c96061b03518624832e248203124196d2c428656035190f98377a1bc50d5c06b3037981c000dfc48b60c5086394903a496438141c010e0486ae035901b300d6206f522b50548435706da82fe016b4322c11a890dc57e0240c1bbd22be1bc20b6e956402711675837805b5829c847782a421b550d601b6e099484af16fd0653034805848ad00b7e8314225fc099886cc436721ab80d6406d2036b01c000db80500431ca15210a4c13b60b708628432301774301c41f0304c31f8318418a10acc06420bf506130c4b062842d0016842da416e10c50964342f7859250c0a104a2219064b0c8b0686034a816982b4c1ff81ffc07f542dc215e00bd041e62c5e86ae037981c002026163903ff03ff80fe8110c0feb05b84b1b1624832a06a682dc218a10ffc05f003fca15e820f8181e0d7007fe07ff017b00fea8578089506a2432a81a0cb11c1ac0380c5864200c17a02e3c10ac9c0c1948926c189d0cae865b4329019580d2e06a4035195ed8207a11250d5e86b00d6f040142dc21ab40de6040f426105c78292012c80a9086da436e21ab80d6406ad0367054fc266c12c80a9084cd483b86dc826aa135109c2133a09c604ac099506520caf0ffe03d8a1420af7c12708a9455b50938045408f108ff447f2117008bc15e409150ffe0af087b18af506308271812ac265416dd0c9806244312a1874881c1ac8362c11a8207c1388097413261ffc159f03b3a12840af2576a0c9806150c4b15ae4ae8a404d0e008702435701ac80d621087206715a60ae684290206c1822086e107c02dc218a11ffc044a435c21ae50d5c06b0038001b402b72079d492ba16e10bb6060402e3a1740ab04147c09c604aa0acaa19a50ca606700220013550be410360c1304372b5507000809841f030444124ad4414b431841c0020264c0e0de686f6435701ad40d7006b4213d06190c611593422a0127008f08657432d219480caa0697033595918271812a8265455c82ada05b74ac2a12b80994853a029b0185c0c4a86a14329819ec08ac13d22b022dfa0936046508ef05da0c4904ad022b0132909908539029b012f408f08657432c219480ca60675033d813b0278419a10cd68652032a81158aabc1a5d0d328652032a0195c0cbc1017424d8115823c41388097813260a3e04aa09ab052709b105b84304a132d0ba612e20c50926203010639885c05b8832e01968202e849b08f10627428f8138c095404ca4334219a50ca40653033a81a900cf604ec031821854278c1005085c0433081f06584329867b8200a10b40864103e09ac17ea0ca81aaa2a68150d43aa81f300fdc14ce29bd062842f0054a10912051a028d81d24090814ce021b850dd0a1e4d920c509463031425450299c14d84843a1ab50d6286ae035901bbc0df605b542db2422c0c1094dd43240120884241005089e045003ab05438086e11f6289418a2080294d40a732113c08a004510243812200eac040a024281d190a1e047e46bfa1b050d5c06b2035b01b580e0006dc037801bf40b6a85b64a76818a10a02854843238190c31cc18a10c94052f031ca11250c8205740c0f06284a670536c29bc851a028d81edd0a1e50da086e53622946850f2727062842d004e642db44c552732145a428794a4827d851a8291c14ce03d801eb0a2c418a10acc051109cc816d50b6c85a10a5ba12100c681469436d21b6d0db886ae035801ac80d5a06eb03608421c0b56845f11ff06284a51a4e640a4a05b542db216a4294890874356a1ac50d5c06b2036d01bec0e04054848458192831cc45208b9450c80b6a85b64a4e8421c20d8519a0c5086ad4358a1ab80d6406da037d81b140e04108b0245216c809320639432185488200a18a1089e045002288121c09100756024281d110a22047e46bfa1b010d8286ae035801ac80dd80700036a81be00db806f0037e816d50b6c946d031ca19280b6005484292121883142190c0c8013de09de51960c50851a028d854888fb048a8314251550b4005a103a8816d90dde86ae03568421c85741090207c120888ec169c8334515909044ee2086e4932080286284a1705109089e0450024381d58086e10a9023ea35fd0d8286ae035901c000de006fd084085b58a1e050c80b6a938008328422c977c18a10a34051b09c984e00203415220a9086da49cb86dd8a1506278377a1ab80d5a108725ef0482024181210091650720cd0866b4329019540d4806a203182192c312c50751ffe072c421b8166c88ec166c0b708fff09dc01c880e640736039c81c10278e13ca0a02016d50dde86f04378a1ab80d6406b3037981b940dfc10360304242e0304c18a10b5813f302db21bbd0de286ae035981bcc0df20700037f040d80c10920f032404a9831cc3ffc0b44048f02d401cc50c30061e02c804890227613dd49ec241710de086ae023481ac80de6058e4372840d80aa6158e27b086ae0379841850a984c5e0acc0d7f036f81b9008fa8463030f044ec0b1c855302b1a15850bd204100aa504014217810d0207c18a10d5a86b1435a21ab80d6406b5037781bec0dec05b542db240d8210886480c110437223b040142dc21ff81ffe0566039ba10dc0b3610a802db2123c0b501033422521ab80d7286ba46bf01ac00d6410b2037001b0408fa846c4213810200ac6856142e785528377a1bc50d5c06b3035681aec84f41ff81ffe1364423d84e00086e1cde20c416d60a3e04e30255013290cd0866943290194c0cd80670026704d282a7055e8200a18a11ffc0fff021b810bc0868072d039a21cd80e72040f4356a1ac50d6886ae035901ad40dde06fb036281c080dec05b542db21229206c05b224d5062843ff03ff81ffe131543e4a1f340f9e87d30243018d80e5a859b2691040142b301ae10d7286ba435da1ab80d6006b2035981ab40dd606e5037884d1c207c4cd09a2416d90ac885510b5713384857244f5080285740819a1ab80d5a06f30207a40d80836499624bc90334357035f823641129080286b8435ca1ae90d7686bc435701ac00d6406b3035a81bcc0dd606c1037281bc41bfc103602db2158d24fc042708fb067e13ff05b842fc018250ba0135e0c00171e2484045a0b09062843ff03ff80acc130343fca18cc0fe8908b437e21bf920ca06b0035981bac0de205b5485685b483ff03ff81ffe12fd03faa4be039bc3ff81ffe12f343fba1ce50b3649760dde86ae03618497024543ff81ffe124c039a2166c259a92e3481b21bcd0dea86ae035901bbc0d8a05b5424b048a896e012290d8686ae037781bec24f016d60b70846a024b016d50dde86f04378a1ab80d6406b3037081bcc0e0006e5037f12688200a4a6d0d5c06ad036181bcc0df2048a481b04ae40b6a86f0435901b040dca047d42b1a159108360426081f04014835216c40b6412a6437e21bf50dfc9058435801ac80d6606be036081bc408fa85b6420d8169c231416e10c5086084304a49880c82060342db217780de090af0ac70401431421af41afe06e4037501bbc0df6047d42daa16d924f085b102d9049f9206c85e6037a21bd50d6006b2037101c080c7285a70231210200836055a0ac3062842b3018250ac8864102c385ab8314212290d8886c5436321ac00d6406b5037681bd40e06103603042483c812441ac304c106c207c158d0c10920f24a110580c1104814909066882dc218210c1286002203114808fb109d424c10ae881b056383258624835906f58304218250bf205f8031ca2ff82e3c12e80a5413720bbc156a0ca633fa0b4e41aa0cb81206206686ae035681b0c091484014221921b82ad217783044169091dc1a3d0d208652032981a900d42487a0c9645be0c3004590b09062847ff814680a3607d30396a1e390a260548436d245d836e414ec31244430907c1b0d0d8a86ae035901b300d6206f50886115a832e219810ca40656035001a9c21fe864c030a06258208040f828991a38329069782dc218a10acc05b3431881920853c194832e4103d20921ab60b7086284304a182117fe06012205059b23f306520d4105b84314244300c12860845ff8171d0bee05d3031ca13350e0086ae0d99111f0cf70ffe07ff8112839a41208092a479e0aea05540ab905b84314218250c108642031ca180417fc05c742ad017482b141ff81ffc11e308c907f5831421598239a86510819a45b90b2e06ae08ce01260088e044a435ca1aed0d7886b0035981ad40dd606f106ff0426c2da43ff80fe810490200a16e10c5086ad037981c002026044a435ca1ae90d7686bc435801ac80d6606b5036c81b040dba0dfe023e240d80c12860842218125c081e8548422e819080c72852845ff017e02e3c18a10932064802a42190831cc1ff81ffc118b48ce9191835c245c08bc412548c9418cc211686fc437f241940d6006b3037581bc40b5616d20b3645ba0fe807f54819a1ab80e00101322f307fe07ff041b82026118403fa045e43fac41b00914844a435d21aed0d6406b3036081bc40b3645ca20dc404e089486b8435d21ab80d6406f303671164847fa123c2db44270809c19303184452047f411ac0980140a080285660266213350c1285fa42599149888601331206413360d7086ba435701ac80d5a06f30367010050b7084cc4266a1304098005c7425b040f822984788899810ac2aec18680c38063045bf21a990ca81a66084a103e089486c1435906ba83ff0450509d004ea0f2d07fe07ff81cdd09d21c9e0b6690490dd90693434a219480ca606a00352843fd0c9818920b6e8627434121a0d0ca40655034b81a900d4410ff4315110782d18630822521ae10d7286ae035801b0c0d900491091506530d43061716fd044a4200a1ae10d7486bb435701ac80d660d7e036181b040de2048a42db2123c216811f60b3642ce0b7085e702f505c782dc243c8314419300c488625430e0184c5bf418e50bee171e21621b3a0b6e8627487c818c10c16060c0c47064b030d06248329069382f08178c5bf431fc0ba217ea21d805c742ee82ff80c4c8c7f0c7305b84314217440bee0626432306398200a16e10c10856242ef01098081e855a485586af8200a16e10c508566022521ae50d7486bb435801ac80d6606c8037581b040dca06dd02b1217780ab4842702e3a17dc0c7285aa03248430409228a7f08f9047a02470548883b066f82dc21bcc206c06094304242c80ac8856342e9017782e3c1090236415850dca86b2035d044a835906e5885405b582cb85ab82bd858a835806e283042412881b44064378c181d0c1085ce0bf506fb46ff21ab80d6a06ad035e0421c225441b024541ab8380416e10c50856602d5a18c40c8206094303a176c848c138426dc1b0c0df2048a4223060383502194833f416e10c5085ef02f806078200a10b00862103e0c5086c50381103882db218250c1086410324063986ff21ad40d78112a2094171e0c9415220d641b3a0ca419ce0c301eae0e0286b00376812602d9c18a10c72844a480d8700882486c383208639831421b0c0e00048a42d90639837da1ab80d86049809151048481b1058824021d200ea0120609008fff039601cc8240c10051ffe06fb437ea1ab80d6406ad037281591086e042f021a01c8c0e0a103e0de686ae2067062842cd840d80ac885b542db218250c1086e44324019040d5c07000c7305b743e501f405bf418e50b52122a0b7085e902f305c7835c044a8200a16e10d5a06f308128103d096c044a42e3a1af10bbe06b506ff060882128401832405b38200a16e1098004c10207a171d0d6886b50ded06ae0d7106dd435981aec225412011ffc07c803f50481831421ff81ffc100803fa01fd50fee07c903f5819340c9e18e60c5087fe0327019400ca207fd03e781fc00ff218e6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 8129 12224 == neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 8129 12224 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pinC 12 0 (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩, ⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 57] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 45, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨⟨(m.sepC 62 (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 13 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 3 (by decide)), (m.bitC 14 0 0 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩, ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 24 0 4 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 4 (by decide))⟩, ⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 31 0 2 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 3 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 3 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 4 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩, ⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 1 (by decide)), (m.bitC 51 0 3 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩, ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 61 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 1 (by decide)), (m.bitC 17 1 0 (by decide))⟩, ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 2 (by decide))⟩, ⟨(m.bitC 35 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩, ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩, ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩, ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩, ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 121, 140, 143, 155, 193, 201, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b2 b32 b38 b43 b60 b70 b71 b77 b96 b100 b107
