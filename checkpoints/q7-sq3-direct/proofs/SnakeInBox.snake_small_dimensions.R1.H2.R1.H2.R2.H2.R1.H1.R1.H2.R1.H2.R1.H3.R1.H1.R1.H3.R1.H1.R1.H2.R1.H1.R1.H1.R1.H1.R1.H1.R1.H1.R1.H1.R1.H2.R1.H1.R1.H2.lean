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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 8246941245443) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180))) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 1171471))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 114910844559503)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528357404677)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 56628003282983)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 103915996881045)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 125908377182341) (leaf 136616439954784637960077444)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56630687948871) (.fork (leaf 127007486173319) (leaf 137220976660575446774595718)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 44535120453701) (leaf 57729259986953))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 58829174317131)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 44535388921925) (.fork (leaf 51132727140365) (leaf 59928820162573))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61029271330891))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237829) (leaf 134705007239381)))))) (.fork (.fork (.fork (.fork (leaf 121510599237781) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 65427317907539) (.fork (leaf 65426781003799) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930329) (.fork (leaf 142662397308512430458568904) (leaf 142662397276985583665217688))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 141302345441489))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 7181475939) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 147498100659037338361987240) (.fork (leaf 1925227) (leaf 67627280851043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 149311194236051052899713198) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449))))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 141303419347153)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975031351) (.fork (leaf 140204444672183) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8255332459)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084829))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455))) (.fork (leaf 4292929) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4276583)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4309353) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4424101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4440499) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4555199) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4456921))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4538847) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4555247) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13825064971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))))) (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 11543207980) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 131953073193006)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825957966) (leaf 14227767355)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116562057658446)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffe60fe44d785b15c2200e5e039a039ac0e720e77073d239ec1374073170808e6e83ff183f9135e16c55de035f8009b80ffa03c201f201f5e0fe603fd03ce90fc2850202eb0d14abf2c1ff8c11857c542b215f2cafb460be44fb8299814ce5c47457d18388ada4cede26bc2c345618a0585055d067d15602d7e007fd01e100f900faf03fd5f3887ff1822809680509306a81fe01c8e0eab03c003e1c0fa807ee27e7076a83ff0c345618a60c75580b5f801ff4072803ad01e100f900faf03fd16e3c3b643ffcc1140e5a072f01cd01cd60e7b038713f3839741ff81ffc0fff304518238c1480e5a072f01cd01cd60739073b239e91cf6070e2bc71726d0acc0afa3053b62b1c114608ebe73608c276f15f326bc41ff8c114608c30471824cada4d78e18628ac05afc05c9b47fd01e100f900faf03fd02beaf9c58228c118608e025a1718704443ff8b2b21d5a1ffc5f320f030ffe2db987f987ff030d8be8ecec92bf002b3c0ff00e47075581e001f0e07c403ea01fb81fbc0fbe47e5b6f0d10ae0aff2e3197e28bf9e604c42e8817e8549285f805db0176017de2d27037821bc50de48de6557f01a881a8e06a506a7035fc1b0c06c906d3036b81ab60d6b0361036680da40e0706bb8363c0e120d9e025caaf29b8c608ee57e30ffe2e31980cd202685f90707a1c291c2cae9e0351035380d500f6f46c301b240d900d7a2ff017f5008fc8f5b6deba2898a0b02813678b04016e319711dbff8ad460e7197d28bffc88ee14208235d107e0b0e42083805412eea64f06c32361d0d440d4706ad01aa8110c841a4257028f8150c05364517600c82d13718c094c09463006212c4095c0b6a53342bcd82d13718c12ec8d864351035680d8c06cc03780221912f60b6a451f017c84d7411f9117d7fb61ffc0f6f6ff083d6dbfd68d864362a1a881a9c06ba035c83738bfc0047e448b0235db8c6649212ee89766ff321a881b957e96b8c65bd74513141605a5ccf16bfbe88feb7af5fd446c321b150d440d4e035d01ae41b9c047e4587222ba45f41005b8c6097744bb21290b754168918ac8ffe05559718c0d428d4643522353d0d440d47035281aa01b0c0dae06e501be01bf40daa06fb81c241bce10130b051711d12ee89766fce83dbdbf4a0f5b42528128816d4895f05cd82fd957e80bd7429b218d01234291e0c5485461690230ac161cb8eb4b6602b5a828c168918ac8ffe2e318ba9c096204ae07ada2da916d605be04a382fd9678a8beb4322018d00a40272a50670ffe2e31813f80a000f6f47adab51839c65f7a4350a353d0d4406a806c30379c2c14ba9eb8c65f5e42e8817e8549285f805db02fbc0de086f143792abf80d440d470352835fc1b0c06c906d3036b81ab60d6b06cd0363c0e1204b94811aa1015e55718c5d3c2ea748098361d0d888d47035281af80da006d82fa6a28ac08a805364242b22d846bd718c08fca8404ca15c6306e52b5106e741ff81ffc0ffa039401d680f0807c807d783f981fdeab016e4db71a515f40585be5d07fe26b1135e11e5485852ce707ec83ff03ffc0f0ad7e01cbf07fe07ff812d02d8a57c542b215f2c61a2b0c5059d82ce80b380aba2f8f21e150ad0397e18ac8fff2e31976999d920568072d039780e680e6a073581ce81cf6070e073721ce10a7c5ede44230c8b108500469221ea1a851a8c86a446a7a33b90d440d47035281aa00ca40d7b06c301b241bf40d5b06cd0386c1aee0d8f03848379c1a36160a1c7587cb109fc05000733a3999bdbe047e645ea28fcb01805160220a25ec18ee84ae05f389ae8515848587ff9718cbcd288fe2f5921a851a9e86a20354036181bce160a04bba25d9126e5eca427f014001cceaea71ccd05a247ff9718c37d8b8eb468da1a391a3c8d1f432903298194e0654033801a2019760cdf0839373201cce84e01753812c4b9a2399a08008fff2e3197a0c37d885d102ea0e3ad1a36868e468f2347d0ca40ca606538195019dc0685034c819d00d100cbb069d8337c887a90725d37173201cce84e016a317a301ccc8609061fafda90b1c04120add04016e318115014565ddd446ba22fcbcde84a40821040147ff9718c09fc05000733a39995a8c045405158235d117e04104252179bc12ee84b94b05227a85d2a1bc21b0e86c446a381a940da006d892190fff2e319773cbca284fe0733ab51839c6047e42430b6a1117c38eb461d8235d1a368d1e444b81948194e0685065d815b9163c41cabc9e85d137d90fff2e31978c408fc86ba4e7181a881cce8d861690230ac71d696cc068da1a391a3c8d1f6be801948194c0ca7032a01a140ce80cbb066f841c93b280e6644dfdddd8200a3ffcb8c6048616d42e3ad1a36868e468f2347d0ca40ca60653819500cd00685034c819d019760ccf069d8337c20e4ba6e0eca03999137e5ddd46c32361d0d8886c543510351c0d4a0d4e06cd81b441c1e06d0038601b600dfc06b92ef7977ed117c0a3f14200235d0a6c841044e7010804f7418a918ac8fff0733a138818560c3f43020181813ae8c67428b5b298200a3159b8c609370252012880820b3c5422f0289c10d42633446ba179009d404e905fb2321cadcc10051ffe5c6304bba25d95d4e04a402550399d08208c2b04af0277d146c1cca0b448fff2e3181a850d488d4f435101a940d500d8606fd035dc1bce047e4b05012185b50897744bb2e3ad126e0d1b468f21948194e06680342832ec199e10724eca03999094a04a205b52cf1517360a270435098cd0bc82fda11bc85a243ff03ffcb8c60ffa039401d680f0807c803e483ebc1fce07fa073d21f850fd8885702a3014f829145d0e2e918a2650ba238eb468da1a391a3c8d1f432903298194e0654034281a640ce80cbb069d8337c74dc5d624350a1a911a9e86a2035281aa01b0c0d7706f3825dd12ec847e42550121808ec9d9407afa26fc5d4e04a503dca2da91856095f04efa28d83d2d75650d4406ba2e9ea11f90d728d4e0362975104bbc18a90ffc5c6306c3025dd12ec84aa2ea2011f91aee86a5037905fd00f728c2b061fa18240c0c09bf0633a14704efc23790ffc5c6302430bb5408ec9d941ebf08de43ff1718c0d740d9b023f2121808ec9d9407afb3b410ffc5c6306c3a351c0da02ed52e920235d117c04e203dca276918560604187f5c63ba2307fe2e31813f80a0007b947afb74405d4e8d864362a1a881a9c06a1035d01ae408fc88be046ba22ad3285718c0ba2ba4e0b4487fe2e31823f8b9f684fe028001ee51ebe84540515973f05d4e85d1173722dd80b78550f09731a641b0f08de42d121ff8b8c6289942e88175071d68d1b4347234791a3e865206530329c0ca80670034281a640d100cbb069d8337c08ecba6e0597173200f7284e02e6621a851a9e86a20354036181bce097744bb2ba9c126e04b107afa2da90c1204e444a3814499e2d718cb98e8d6e676906b98615d7d083ff172c10d440e0f070d172ed08b408d7444b8115073cc86091ebf0c5643ff05b592ecc06111fb521ee50c780c7742900468464bc10050ffc5c6306c3025dd12ec89372de50235d08b404220b6b25d9808208c37027001290128c0f5f59e2a144827241ff81ffe5c632e23a299c14d41013432895f151c1e87084384a38591ff4072803ad01e100f0a07c803e483ebc1fcc0fe703fd03fd81cf486a206a381a940d502b01456701aa41adc0d8606ad81a900de40d7a2e34a480c15fe046e446db6d541e54d97a42e88cd58b34011fa0ffc076c676f22818160e04b49f9d0ffe2dc70faa83ff03ffcb8acdb73049501250618a0e5a072f01cd01cd76d9e1ffc0fff03fc01fe41c8e0eab03c003e1c0fa807ee073b35b4955fe8927025a5bc383ff03ff81ffe5bb803fb03fb81fde87f803fc8391c0e480eab03ab01e000f020f8703e201f501f5407ee07ef039d9778056d2557fb5f1509680564056783f2db7805bc3442b9707509fc050007b7a3d6d5b9c2d460e718a46c23f56fbcb26c05a2462b36ff11adc8d6f435c21ae55a6e06a206a381a941a9c06ba03780369c0db006fe0362811f92c14097744bb299415daa04a605b5224681736053645fb2190828cc11b911b68aff2dfa165e91b0c86a2035d1e1087ff01744b1720fd6429f5aa98477023f8b7ba85d11524a17e0176c0bef03782379d55fc2d27035101aa008dc8d8606a796f2825cc3ff8b79086a2035096f581ede8affb7a3040156a3011b911b688a7459508de5690230ac9da896cc068f35f40de5c1005114e5baa1adc046e446da229c120d6d721ffc076a450357dc87ff027dc0a120504050701da91edece1c1eb757de2cac96dccb71c5b8a44fb814c8af8ad7cb18628c345b73e0fff072d039780e680e6b073b839ec0e1c0e6e6dd001cb99d9d3b7a08c56d0e0ffc57e01580a3fe80e50075a03c201e140f9007c907d781fe8b71e076c428496d30795538866b141ff81ffe07d86bf0073683ff03ffcb6f20e5a072f0397c0e680e6a073581ce40e740e77039e039e91cf6070e2d9458ac83ff15f800f0a07c907fb16d92db7c1ff81ffe0ffb6bf0073e83ff03ffcb6ba0e5a072f01cd01cd60739073d239ec0e1d62b20ffc04622da1b5f801ff6078503ec030dacf7c10051b0c0dae04bb214d9107e04d45199040143ff16d3113f409fe03dca3d7d117e08ab082105d6061b16d1914d457c54f0ab0d1acf7a14c8b19b5f160ffc0fff072d039781cbe07340735039ac0e6c0739039d039dc0e780e7a473d81cf80e1c06512d94227dc0a6405092be2ac32561a2ccf092a3064418ef0fff061b165540e70db1b2bd025b15137405020398a3ffc1cdc85d6afcd0c5647ff8159061a285660737216080a7c59ce0b6281cc1b50e88ee2d6596bfd645886a146a321a881a8e0d6e06d7037680dd408da4483824182dd8167a08028c5647ff8236d1adc8d6f435c21ae55a6e2d4603510351c0d4a0d4e0398a399d0d4206d4037801af80df206d8037701bf80d8a04fe0b05025ddb5b6059e6d68a229c120c0410429b23258d0bc168918ac8aab090022c9809080536432502fd90b7c2f5e1ffe0b370242a1444145650581ccd04016d4216aa0b56486a206b501ba40de0160a2d5e011b90d72ad4606a701b14bc042418b2f486c44362a1a941a9c06d8037701ae4afaa14da1ffe0d6e06c3011b95236597a4733217440a004964331505a2462b21a851a8c86a446a7a1a881a8e06a50354035b81b0c0dae06ed037e81b54070906f3811b92c1409070483025d90b3c8536464b027a8148e8c7744af826a816d48bcf17ed5a62422d16a0d108d68bab4ee047e435d235dd0d4406a506b7036180d4806f202372582acbd418a91ffe048617782b73871d68e67468da347909fc0546061581948194e1766434c834ec0b2c3a6e0633a181861fd692c11b68d6e46b7a1ae10d72ad3703510351c0d4a0d4e035081ae80de00df6037c81b600ddc06fe03628582812ecd87a12ef0fff04230c8b110ac06a1435221a880d4a0d6706b70373c1bb40d7703848236908fc84596d19122f41cce84fe221eab48119dc9bcc71d70c5666b40145820f6167a08028fff0465820ecb3f885641868a15981cdc8582029f167382d8a0730591621a851a8c86a443510351c0d4a0d9f06d70373c1bb406ea06bb81c24b41a047e448b81230afa214da1ffe08ee2d01213f80a000e674733228ac0a6cc8b602902a7cacff8e3ac92c82a9a1a3686520677443dabd021378b3e086a1435221a880d4a0dda06bb81c240afc41a233e91c0b080307fe2bf003fe80e50075a03c201f201f5e0fe607f381fe8b2aa07ec6cb0367612d8a84dc028103ce90fc2858202eb1157242841ff8af8a85641868a2b3856028582029f167301e54850202eb57cd8200a1689096808572cc5a23b8b37086a14351035b81b0c0dae02372236d120c08a7029b220fc519884d4b245040142d1366391adc8d6f435ca1a881a8e0d4e06ad01bc00d5406c52cd3825d912ee9024b323040142d1217445cdc85bc025ca4092ccc410050b44d99642e88b9b90b7804b9421101041114e5e4e080285a244bb225dd0844041042530b4304434100508dcc8cb11b7040142d1364d8b2ea047e435d21a881adc0d8602372236db2f485d11737216f0097284223817040144bb225dd08440419082107fe02430bbc10ba238eb468da34790ca40ca70342832ec24969d9407afb65890d728d4e03628bb544bbc236d0918b78a0ffc076c66b122818160c04b404ddcfc783ff03ffc1d6cd7e01cb707fe2c63b5f801ff4072803ad01e100f900faf07f301fe8b282076c66b122818096809bb27e735f15160eac06b1ca84b404dd8215c736485641868a2b385602d9012c97a1a850d4886a20352835b81aee1e1011b7040142d136478afb6846e446da2bfc0d7484560351010411b0c042204bb212e50ba205bc5cdd0c5646b7235bd0d7086b943510351c0d4a0d4e035d0383c1b4e06d8037701b1408fc8486048d816790b220c774523014d9b20885d1057faece84bb225dd5daabd160b448c564477016481154046e46b7235bd0d7086a206a381a940dc206e9037201c040db006ee02cf216690c680c96029b215a814564ca24573a2df860f41ff81e5485022c6da35b90d7086a2035281bb8b19afcde0802d8d50901811b911b6845643ad06a1435221a880d4a0dda06bb81c24b196b0d166782b0183ff106881f9eccf00fc307fe07ff839681cbc0734073581ce41cee0e7a473d81c38b158d8a56bf7a13782c14d7c543792379d17de05f8035281aa05a4e0d7706a78c8b2bedc3ffc0e5ccee04503012d009bc437e9f9d0fff2bf821378af8a85641868a15981cdcd87246b7235bd0d7086b943510351c0d4a0d4e035081ae80de00df6035f01be40db006ee037f01b14645817f404bb225dd5a6e0e674398a13f8b0f485920455012150a220a2b073322bfe82c4168908fcadf016f88167916d4d21605cd8bf68200b619c6458046e446db5f6d08ac06ba420821a880844feae1ffe06a146a321a910d4c8d4f43510351c0d4a0d4e0354036180d920d9f06d3036b81b6c0dc706ed037e80dd40df7070d835dc1b1e070906cf037181bce5842023f360dd09fc05000733a3999117d5f5a18ac88ee02c9022a80b3c846e42cd219240ad40bf661cdcca2862b211f9affe88562c1822918091d5f620b448c5647ff82aac0a6c85112c0601cc5b02c0c7742c8819080c80051605fb239990ad40aff02b9341600a8885c00733a2d5c097484ae17d70c56431a099990a328c1b04570129411b489da445f04e282d123159145e0c7742cc96008192e8bf642f401321eff416890be02e0aafaf05a2462b211b911b6897744570245c0918053657070146518ee894705b5217c139dc3ffc0e6085022bf215e811374073147ff839b9759a455c057fc85087ff8c3451cdcbacd3c9909be02b457c59ddd8e066be2c16027e749890200c3ff870321c923bc2167a17dc9aa6115c236a18ac846e448385bac2cf535a02cf41518165c08ba15ef49643bb1058533e907fe07ff03ffc1fec8fee42b4073c82d1231590ffc0ffe07ff95e810b6005b102d902ef80c740c7603930393c1d5e0759078301f180fac07f007fb23fb90e788651049504a591bf486a2035095e8c0f28c826076ba480c8ee4e6c81daed0e10fc10ffe07ff95df914d647ef2bc701fe40eac078103e203ea81fbc0e766b69302755492849002494f0883ff03ffc1254049424aa239681cbc0734073581ce41cf48e7b0387039b9160e0a069dc7537b2b3715b49ace256b86b6181944aece5772477703dec9bfe3c6a1ffe576d2bb521d38aec81cda1ffe0e862bb20e5fa6ff937090e895d921dfe0fa726ff87928200b5b4daec0881face9040142d123159ace88a6e053b029dc0a780a7a071d03a681dde07bc07d303eb81f6c081b05ad02d780f1c8f9b6b77a2118adf857002b81216180b0a046903e8214080bac4964029f0764c3b981dd847cf32140859e079843d4a28a8ae1ed726435101ae80d8c0dbf07079261c158e905245f30376d18ee8d4705931a6386bd8367c1b5c0deb06fd01c0008780485429b22eec1e7e886b0593014680bf884d90307017b013b6893704b72331d0ca4eb5208fc86ba46bd21a880d500dcf06ed037ac1bf40e1605dd929490bd22fea99de16319abd09f7046b133bc99ef357a090c08ee2b7b9484da609357a11bc858503e8214080bac16aa029f071b2b7142379adba56d16909a12180b0a07d04281017582d54053e0e360109408ecafd342288219c0a9070ce13ee0505050781ed10f5285d628cf938481e7e843c1f3d56c5ad994ed7ad450ffe2b6115b14ad984ed70ed556712b5c35b0c9af08651241301e3ab3a43b79904c3afaad761006080284622b51359c4ad7086512b5ba1038103c4dff1c5707fead3b56a3453703bbc0f780fa607d701e391f36d6a003d4a27f826dccceb42c281f410a7c05d60b550764c859e7762ace938ea1ffc0781a66707fe2b3895a700f0b4c96080285a26b3a229b814ee053c071d03bbc0f780fa607d703ed80f1c8f9b6b3ba28a826dccceb422a016140888967643e82357d0d648b360281017580d440d4e24b201ae81b7e0e0f06ef0773020a43e7a0f3084da02814124a97401de89bfe3c7a0b448b6605b3ce008200a16890ffc0ffe07ff812d0a9f48a6e02da038e80e3c0e9a03a703bbc0f780f7b07d303e9c1f548fae03ec23ed81f6e0817040d82d6816bc07364328953f4a9fc885707cdb55410ba20bb72af5358580f6884fe0b551590dabf13582ac6284a20515158d008fc86ba46bb21a881a8e0d8606d701b0809728536426a0967a675a11500b0b580a26dc8a2b2675a11500b0a07d0429f066281f3cd6172b10814d908780a476b0da4772525436b90db086a20352835a80d70a24618ac863405978d07059f441b436a557e511dc0a2b022a011111abe86b04358a1ac90d440d470352835381c1e06d0035c01b6411ae8536645b16768251011112cec86b045930351c0da00701030709dbaafa0444843b816141f3c998b0fa10d5f435821ac90d440d4706a701ae80dd006d906ef4c1183d4a1400aaa855e548ee55a183da3572d99d6858503e8218243bc68c2b0310222e8146e069943290339c09e284aa2ae6011110d6086b146a381a940d8006c4025484b9aae00444823f21ae91aec86a206a38359c1adc0d6b0230860e9319e235e18ac8d5f435821ac50d6486a206a381a941a9c0d6a035d0383c0e02070c035c0377808fccceb4517016140fa08c1f0230814f892c808d74cc50241c1f3c8b3e45979921862b3563108888d5f435821ac90d440d4706a701ae80d8c0e0f036501b6408fc8a2e029b21480147c0c77425f51b083cc2144808888d5f435821ac50d6486a206a381a941a9c06ba070781b000df20701038601ae00d8806d9023f212a4097284ae2ab92136079fc315999d6858503e82307c0a7c060924b20764c9e1e198a07cf32928a43e0c77431e01460a33405364643a27a80bc808d7444b815b90940098e556a22ab80a905ae6090c4d604ef1816143e854bd50b0a058603e8214f8aa5a07a942800182423b80c5645fd217f12a9805e402f6025d912ee84aa049b840c90d440e0f2a9881e61099005e90222231dd0d64864a5a0d05121d4086bf49e1eab52aa4a11dc02fe2553012ec906d0360826ac4b3c477017f485fc4aa6025d912ee84ae02510ff38aa1e136e4819222f8147e06a2043b81b441bec2d15048d813e132a8a27a145604542a81814d91b5e86d846a381a940da006b80276213d046bc27a809e408d742762d6ec6b7d4df0765c27dc0a124fce1d973ae703ff03ffc1556539b29d6350001cb40e5b072f0397c0e680e6a073581ce40e740e77073d239ec0e7c070e073735010a80cd4261916152ad0ba205d80b052cd580de086f14379337580d440d4703528357c1adc0d7b06d701be01bf40d6b06dd01b800dd40d77036f10e8508fc8aaa02c286dbd0e708466029f152d41cded0e90cc522cf92858c9644242013f80a6c85201ccf54ac445f81530a95e8be605978ac79797248000a30121628c01006080285a247ff95174a9108dfa437f21a880d4a0d6a037801ae00d880b6a4bfa025d912ee84b20733a99910948041904a30399908dc88d74398a13f00a240585039c21185090c08ee1d40b04185fd217f1a8d286a206af836181b5c0dda037c025d97e9086f143792351c0d4a0daa06bb81c248d5cce4e5d659487c0be82bf4290b014d9167c848e023f2291d13d46dbe0dd206f01d67900b87e908d8743622351c0d4a4dd6037c81b61fd44168916ae542b435101bc01bec0e0f2a2a1375aa20410051bf686fe46ffa351c0d4a06a8035a01ae00d880d6604bb225dd094c04a502082108811b688d74dfa18cf862b22aac17f485fc5d6791ab97e908bcf123002fad0b0a0d874362219240c940d47035282cf90dd006d827138b2a82d1236181bf4097742df0bfa82d1231590d428d4643522353d0d440d47035281aa01b5c0dda037c037e80dd40df703848379c2c143f22210302fe90bf8a4601fd422d5c17d68649032502cf90a6c8484383b0fff2870872e87ff827dc0a124e660e5d05a2462b21ff8a7768b6705fd818040c040c07031c018e41cac075c075d83c381f2c07da07f503fdc0b580c6a07fdb4ef91f8cd0e1076da142410ae058507eda14f8a79e85d1083681a84a7a684fe028003dd90f62d3c244558129013b4b3060da1040164b2066287a2c1fa6206486a20350811110d6086b146b32351c0d4a06a8037c81b101bfe605a080286a103688606020854d281db6d0e11f8d4e3a697403eec1c7c077903df03a780fc40f9a074f81f781efc077a1cd914df03b343ff81ffe07f803fc8391c1d56075603c001e041f0e07c403ea01fb81fbc0e765cd914df03b543ff81ffe101367430383d0e1286a203528357c0d48538d03ab01e0470da39da0ffc0fff032883fe80e50075a075b01e100f0a07c803e483ebc1fcc0fe7073d2e6c80ed88a069f8f040143ff03ffc15f4533769a234db9103e071403c2a1e201cbe8651a68b07fe07ff94d881ff60729075b01f240fb00fe7073d2e6c80b021db21ffe065129aa21c780e9c0f7b07d383edc0e6c8f9b69ab01600765c142410af4bd675ce0fff21bfa3159a68a8638031c83aeca69405811db70509042b935803f9810ae928752e8a5dd0ffe07ff81fe40e48075603c081f101f540fde073b2e6c80ed4858055ff0ffe298094cc89dae48f71e4d0fff2992a1944a652871e03a703dec1f4e53220e6d0fff26ff81cc11c574c0e0ffc0ffb03ec4d668200a1689a6068a6e053b029dc0a780a7a071d03a681dde07bc07d303eb81f6c0fb7040d82d6816bc078e641303b2d99de0f9b66af237690d4406ba023f3484d13ef33de9bfe0796a5e7040143ff03ff81ffe081f038a01e050f0a8788072fa1944a5d01deaa4264ceb26dd52d526ff81d10a27405811d7f0f7e03ef03a7c0ef439b202c08766846f218a9a57c8a17050d0286c0e320749074b03ba80eec0f7703e101f140f9452d55cd914b51160e3b1e9bfe1e3273640ec74503138f41efed2c9274b94b280888884675e5312f0889050403d9314dd19ce867443290329808480cee03470e3ae2bd410010b42d24e4537814e00a72053a02d501c700e980e9b03bc03de80fa207d207d581f64080c05a62927a12d074e48a060583938f40f9c8aca2941228380a0807a847b3b4a31116c0a37048f030ac165c4eea4344a1a291a2c8ca7032a032a80cc00cc606759197412b413c608b80c2b057b2343d0d10865206530196419743fb9206d386a1d6e13a5c9e6e0f2f5b9494989a4de387442fe217900bd8527302ac22c6e05ac19f10ca40cfe04358abf831521744176c312f054f2abf819dcacfb4435819480bcc2ade434e35baa92f011f99e828592167d0c56692a86f1d0b3486f8432481a880bf886f02c1506e9437521a881a8e0d4612201032a6ff8f1b820022379a4648408022282238111e08e703a081d281d4e0eae075b948cd73640e7e4583828189c7a07505c7e22118311885040747a15181856ecde9bfe3a1e080285a268cba24ac09300499024d024d81c4c0e86077703bf81dfe0f0707878206816b60b5f057fd21c862b218d017cccaa2a33a0ede641303af9a35e8846a4230c564555819045ebc121811dd383e186c050202eb1483063ec3bde18acd1c528fd237690ddc86a203528383c1bdc0bbb05fd217f117cc05f4063ba1dc90bd204d9a34b0c564b55121400ee0d1eb435d235e90d4406a806f58385817760bfa42fe217a589cc3159155651d745dda37ad0dec86a206a381b701b760dbf070781b280a980aaa0829221dc165e047e68d80c77862b22fe90bf885e905f3017d018ee877243843467c1a8e077443690381c0a0a0619027ca233a727c31591bf48dfb46ff21a881a8e0d4e035d01b701c1e06ca06ef015302d5408771d68a11f9165e4850063ba1dc10bd3141e23b80c36028101758a33c0bbb05fd217f166d28be6a349349e0ee10c564b55121400ee085e921630425645b144e1bdd519842848215caf6c19a136e619a6a1c23afa080088de68a32203810be04300219023a81c3e071a039101c940e545147425a0e9c1160e0a0628aaa28380a080e2f68b7ac4bc4880cf010350a1a911a9e86a2035281aa01bf4070906f382fe90bf885e402f609181fb1cabd874403faa071fa2b2823b80bfa42fe217900bd83f63443b1458481541c860a7c060902ad219f119f4865206530346c0d38069a1c758e9b83114ee1070d44e97071fa2b28088888461897817f10bd81f2c42a30e3ad23742afe9bfe38aaa1c04dff079381db80f220792078d01d10a26e8afa289d016026bc4892c9c2085001e2d50e2423114394a24489f7052f014c00a0a31f56708223b811fc24b9046b0233c37e89beb5f88a477094864a4a94975108611d3443d2406884e0350a35190d4886a206a381a941af60dda06fd036e80dc00d77036f01c2482ecb600a1f4906e02c2841b40d74490343c750f916c004770a1f48585125c943ec2d6e05fc49b7240c90d440e0f2b854a9095d94ceb443712034350a35190d4886a206a381a941b5c0dda037c037e80dd40d77099b3245511dc0c564de3a1669145c46a660f8311d0901ca30a6bc2281a733410010b4284b4284221258125c092f03a103bac0efc4e3d1c3c8168918accf01076fb426ca15a386a1d6e0e1d10bf8844442f2017b0a00024404350a35190d488d4f43510351c0d4a06a806d701be01bee070906f38fea148c00b5703b8a2fad09b0064a029b2144410d62b0f130f0a0e028203b991dce85120222291010d4286a446a7a1a880d4a06a806fd01c241bce0bfa684605fc86afa35999d2e86a20354028380a0806f00707837fc1dcc8ee745fd217f10a2405e402f6091800ee284d8051b0261d28d2133a15fe507d283aa3a5c1f0c21a4281c876482c403aa80fe22b055d6e227dc0a124e600ed3506a43aa03f7c0fe83a6d5cd9028189c7a3879278081091ca3d3f807364387927809410d13ee0a0e028213b581db40ed603b023b190ec48512271e03b391594062a42a3030ac5a4096cc1c75aea041a368d1e468fa1948194e0654034c834ec0d083a6e02b4830fd0af08c0e6b75386a1d6e13a5c766c38745b94817f10bc805ec281c2281a762c3b681dac0760476722b280a8c50000222223790b44862a442309101109e06a146a321a911a9e86a206a381a940d500d8606d701be01ab606c206fb81c241bce3fa8523002d5c0b7c076145f5a12e909b0088643220259d090c08ee27fca14906496b8eb468da34790ca40ca7033e032ec1a76047653240c678374a1ba90d440d4706d7139391a8c910208fc8a3f0222221184880842a06a32351c0da40df7043586fdc122c2d1503b0a13e9095404d04336233690ca40ca6067701a3871d6154a08028448022481d609f9e0e7f42848215c23b808d746b721ae50d440d4e037801b142c14fe82140d3a529f98cedd0fc10ffe1d7393f1d0eaccee61d3f0ffe27e1b3b980fed37e655fe87fe07ff93ed914d6101343288383d0ff40e7a435113890560240ca0ffc0fff27d901f6278343ffc1f360f7e03ef13eb1560239ba080085a142d1231591ffe077a07df839b912544e3d03ee33cd475b8386a274b93cdc0f32cf41456b13d7508b80f6a421a01111108c312f12202eed470e885fc677401a851a8c8d4f42f2017b00d440d470354036181b5c06f80375037dc1bce3fa8523002d5c16d605be03d022fad16ac84ba426c019280c28054a0255014d90a22086b27b2a19480cb2066804c7220a81194b9f0029284d0832e13cf57eeab9a319aa211300cb4b9fa86d7044442d0a2118625e24405dda8e77c70e886a146a3215a40d440d4706d701be00dd43fa845b582d590c28054a057b2343d0d1086520653019641974cd520888b12f1c3a33be42fe423790cb806820687811d90ad33baa9e02b12f588b0a0e028201ea91ed4845c061593ca80f32cf0142e88fd6279053c0c0a2405a143ff13c81089c3a481fcfae8750c10e84e60924f19434ca19480cb839a3022708c6846f2d2010c42869e5fd92296819540b2e046321979cb94346d1a3c8652065381a641a7625bb29a3047e52f586f2873d224a8560338ea113e06099dff3a206103244082890ff097ea6891f1d03ae9a5d2dc9101109e06a146a321a911a9e86a206a381a940d500dcf06ad81c241bce410e7fa30b2e045b85798384adc9d74f41ff89dc607fa9bf30fff276b039de6fcc3ffc904c1cc2904cc3260ffc0ffe07ff83fd91fdcced60e790ffe9cf3092a02b44ec587ff01fd9c75c1a881a9cb84212eece2612ed0fff0507014101cccce1c1ccf0ffe07ff81fd90ad039de0b4287fe07ff03ffc9d288b4f05df039380eb00f0707c703eb80fe207fa47fb81fd91cee89be032893a55160e4e3d03f333a81141c050403d721ee108b80c2b02a3010909c7cb9df029f015a485f22bda9d2e4e9d44230444a12a115e90ba20444522030819cb0c357d776e6462904c3c9e0ffc0ffe2738a29a820268e0f4384a1a880d4a0d5f035213a091f5486510fb107fe07ff03fed0ca21fe61ffc0fff273c219440e48075603c0839d970da48261e4d07fe07ff81ca41d6c0785073d2e1b66b141ff81ffc0fff273303fec0fb00ff607f7a39e99ac489bb9c754e63241303cae01241378160e4e5007ff9394480468bfb072b83ae81e1e0feb03fe039ed9c7a07e845650e1e10ba2e9ae1f2f008e1f6d008e158c2cfe0b448c5646c301be012eebf4842df01bc50de48d47035281ba80e123fa842f481320adcd095221ece1e47e223f2270db07fe07ff83fe80e50072903ad03ad80f08078503e401f241f5e0fe607f381fe81cf4cd665cd91388c3b64121029b41294094899920ffd35ea0ffc4e110fc307fe0507014101ebe87b945838c25171d68d1b468f21948194e0659065d81091cd4c1094fd242c1e6fcc11891a5416891ffe4df845b302d9c17f60e5603ae03c381f2c07da07f503fdc0e7ccdfd03cb32098987325f29ac00edb42c083f19140d008e0ffc0fff26df839681cbc0e5f039a039ac0e6c0e77073d239ec0e1c4dc266eb01681167ea21a02cc012301cde8e6e457f93771645808db57782174517d43ffc0e5c8a0607ff839b90848ee4e1ffe0dda4377237790d4406a506a701a840de006c406ff0582817f4bf4844230c8b00e5c8e6e450302c1ddc9c3ffc0e60c8269ac7091b059fa37690ddc8dde435101a941a9c06a1036201ac89b324da026d1a11889ac4c826050303b781c540f27074381e300edc0f1b078f22c1c0848eebe9b4288779aef1fcc9af10a6e077781ef01f4c0fae043b935a87cf535809b168a6e071d03a681dde07bc07d303eb81f6c0ecb450301111108d1b86080285a25c36a24ac09300499071301d040eec0778077f03c1c1e1e0ebe425ca2818108d1aaa108c3b380fc3497c1d7f092b03bb01de01dfc0f07077ba3b79904c0502075f3357d108c40080ef5078e42814cf1862b22aaccc041ff81e54cd6225ebc97c83ff120987954215c122c60ea0b408b3f458d82cac9a2005d6268b83e7915940502048d811f90d748d7646bd21a881a8e06a806b7036b81b9e0deb037c037e80e0a0d5b06cd01ba81c2c46ae45dda31590a8c059a4de3a595d0c8825ea03248323c25ec8846029b22fdd8ce20c4f456b0263c0f528571046d221ac110c845a04cd026b909544d2143290331c093c25ae0b4287fe067f01a081a1e0d2e02b0a15a417be85c60af90598023f21ae9970406a22077837e9169c27dc0a0a0a0f050b01ed10f5285d60fe301f410b22107f461582bfc0d441e5d5915810941bd60dfa02a30971417760f9e479fa17d02fe437690d4406ba023f221dc1f3c8f9b42eb1e4c84771338899d685052cd114376671a1ae196b206a5036c01bb8870c168227d661de108c0f9b4281132e90a0a0a0f050b01ed10f5285d60f9b03e7999a205a0458d816483f8c1f4218ac8dda46eda1bb91bbc86a206a381a941a9c0e0f0372037b81bfc0bbb02fe22fe90be80be6079fa31dd645ac6d002c107d0a63e237691bb686ee46ef2377d0d440d470352835380d500d5a036301b501b7e0e0f035f01b000d9406b806ff01b680bac0aff994308aa15cd0c566641b3255165e0c77421e02b181e7e8bf7426c817a4693c1e6218ac8ac7421e02f98097c0c77459301460090a8536444b81150148ea5c903d4a13b8099243150f310c565a03228b8110c853642910ca6863bc1681167e8b1b02c90241c09080b2603e8214f898d486a2035d0383c83440f9e457d82b280a8c57b208008c5646b7036b81bd60dfa0382823690a6c8c96063ba48010e1086a506a381ad80dd40df7261d817f117eec6c242e882eed0bc8059a455d010f008c28f3f5d4922bec09ec04d9049b8313d12dc86040663a19910ca40ca6067b033e80d0c05541da3856e8563013585f5c168918ac87fe07ff92f5d17f6060103010301c0c700639039603aec1e1c0f9603ed03fa81fee05ac02d7031a81ff6873e64a8a194497e44c10660e27f30905c8324167e85021ff19304d240686a44352835dc83b442b83c7860ea39a011fa1fb6853e2605083248d649078167f1fcc02d022cfd1636137a028112fd4444292034350a1a881bd60705062782eec0bac058202fe3259033140ac60fd30a0f03d8a1758fe342be80b0a0fdb429f014080bac49640ec9866283bb087e96167921400f62879e4507828a897b0845402762367d0da086a206a381a840d604dd29104702a75ce07fe07ff92f31202686510707a3ad81cf486a2190f903283ff03ffc975a4ba9450b83a5c1dd607c9423c039a9977c224b11a5227f87a7c100515f4058507bf214087fc6041110f3236b90db286a206a701a840d6412030208220fcec6c3ffc1d54073a4fe62b0583ff03ffc95fa0e5a072d839780e680e6b039c839dc1cf48e7b038712545897a85d125bf216149700cb81457f81408084a4b8225c7011f99706cd5a1154059202d0237691bb686a206a381b840d7c056a1d6ba1019ff1c3a2a27e0c56857fcb0187ff922fc737c3ffc0e70853e057d92c05961c050224b20c91866ac4b5225b88d3ac737c3ffc3b261dd8420890b3c1ccc8a0f051512d6411b6a91b2596a11f90d4406bc4364837681bf40d4e207781b2017ee899742fa04be86b721ae10d4406a5035d0383c0ddd068a08028fff0cfa2764c5fa69dd8420890b3c0a8a0e664507828a896248454259d92cd90de08de7435101aa01abe0d4f10eb1b6886fd237fd0d4406a82596a5778200b2cad364ecb2d43510385c9622883f125087098200a1a850eb452e836d0cb2246ed2376d0d440d471f9fa1c31adfc1689167c8b261f9fa1a880d920d9f06d701c004aca053645fba16e80c1c146844f304eca5309c65862b22cbc166d210a0b0c0a160a772b73067d031fc59c901bc10b4086a206b71253987590ec21ffe0731426d01409a4f5273892a2ca262518128d9897a85d1252c92a4c92fc8afa02c292b9d141e198d08ee092e4920614bb50f1a1ae9952e35da95ae050220ab8ff8c497c847e48ee01a881aec8d77437c0351c0d4a06ea037906f1ca5dc23b827d624b92481a27dc0a6005050467811a894981bf446afa1ac10d648d6643510351c1a9c06a8037481be40db20dff0de3859d916360b2608592ca990bec0be7043592a7595484aa90dc312a7d0e240efb077b21df13bc68aca02a304e10165c539a080085a1453783e7d0c12700611bc862a450d0143825681f068f5c422682b507ae077301eb01e9c07a80717c15a83510351c0df006ea378f4a6c2548216164bec168918acca6d4477028b808888d5f435821ac91acc86a206a3835380d5006f00707838680d7c06ca036c837fc4aca0bf742dd017a416d48c7745cb129c82cac52ea13ee0a5e12f7a51ac2f06325e7fc8886e141e224b45150663423b805852488a115049721676459b14bb8200a11f9917a06ba420821a88117e0d5f3b1b11dc08370140882ae25ef42c29293c9b74315915560b2a921d4a4325251292e481c77ec3d8414c0b47c2c98088890b2435822f981a8e06f9654d040142d12315908888a2e06afa1a880db83c24431a02cbc7e7e8b97794d07fe03c201f201f5e0fe603fd4a2e82c30285a4a4c10050ffc050202eb02bfc2d541dcc0f410fcf862b21ff815560846021482138240686a146a321a910d4c8d4f43510351c0d4a0d4e0354035ec1b5c0dda037c037e81b7406e00375035dc0dbc070906e30379c1554056a24f383fe80f0807c807d783f980ff4050202eb02bfc2d541dcc07e7b214083448f3a42c2811a411ac07ec61d1214f811dc0a2e02a8a14d9090a8545059b048010c942b1e897a905d0a7701744266c850224ef223b87fc7245618ac847e4de3a1669145c0634064b014d90a0a0a0f046b011a04694a10d03e0a2bfced9c10050b4487fe02240112408940e1f03a103a581d36075403ac03ad91d74040c2179b0b310ba20afa02c28161885960e9f475321d450a7c050224b20764c3bb0afd3421290b3c90a00545074721d15141e0a2a24ce21a881b3e0deb06fd01c0009d88b7605dda18390bd2d70218ac8aab036081b180da20dbb06df838181c1e0aaa24c38fcfd08780ac7431a01d190be2322d04b30186409f21d2218ac8b2f063ba17a408780ac6025f02fdd7518265e44960502453707fe07ff81d780ed8876903b203b2c1db60eca076d03b1c1cfc0ed603b401c441cfe072e43880194492a28568225ea17447517258a0b42c84f0c55106e0a770140892b888ee057fc95a857f8cd589b745aa83b984850076721d81145cf0c61ffe04940495072e83b323ffc929839ba30ee1e3c11b707fe1580925183f0c7f30215c222143c7065103bc925024a14888423f41ef81f8d0aee37920586071f01ef81f7e07e207cd03f180a04424e42e89244d2406884e046b011a40d428d46435221a881a8e06a506bd836b81b9e0dda037c037e81ab60dba037001ba81bee0d77036f01c2420ba1306459b1245511dc1bc745170485823f212398fdd055c9214047e435d296b86bbc31dd165e2cfa0a6c89e613ad08fe125c9240d0a0a0a0f07b5280203d54168918ac91dc081921a880dd2345c0a5da16690c920bf742dd165783ff03ff81ffe07f607f7a1fe00ff20e47039203aac0eac078007c381f100fa80faa03f703f781cec876a44939231514ce10134707a1c250d4406a502810357c1adc06a409018af8c1f968fbe42eb1234115f4b8120802846e446da2bfc919488a743ad0ffe1276a1590159e2d201f970ffe245922b3c1f7c8fcb42eb01408f264245846bc1a850d4886a20352836b81aee3a830a6d0c5642900279843d431de813a85d10281122b11ffc04251f7d0ffe07df23ff890fc8afa131722718141e4886447701150145616aa22bd1214042740f37429b321059126920352ed219100a40260e1edf04444b3b2357d0d608adf03510351c0d740d9b070781b400e184708541d0ffe24418c7d87e5c886d240686a44352835dcee6c3ff890e23fe3110da480d0d4886a506bb82bfc08fc96aa22bd021dc7e5c31591ffc08ee047f1210d141e045405158974415fe16aa109d014d990a00f3752fca1a850d488d4f435101a940d500d5f06b7037e80e120de70222223694aca04290a342e7845fbc1369a1bc33b90cf28652032a0346c0d380d361d370d2010c449c150607ad2887ff40588f9a0c77862b22aac08a824b9241a01111240686a14351035ec0d920dcf06fd482a862b22aac0d608d6646a381aa00d7c06ca0374037fc090aa56502ca219045fbc1ff81ffc0fff0231014048fd68a6b029a120240fec0fef43fc01fe41c8e0eab03c001e041f0e07c403ea03ea80fdc0fde073b32028813a85d123f80fbe87ff470d83ff03ffc12540e5a072f0397c0e680e6a073581cd80e72073a073b81cf01cf48e7b039f01c388fe88e6e4213468387ff912f50ba20e6e4213450487ff03ffc1c3c892a0e493ae70200223790ffc0ffe07ff91c59101c080f042f810c008640474047501c391c3e0e26038d038e80e440e47439281c980e50872a072b026f80ca20568222aa17448f9484261c7d47b14297038f9160e47ae4517028bc886685a2462b22aac10ee047e46bb21af11af48d4706a701aa01b7406e0070d836f81c2c0aaa78b54766457d11eb4885a38fa8f36862602c2038f95b9807215e76014f81c7ec57a4565033b919de86520653033f819f4443c888716aa071f315e81c7ec77e443b8f0c578984789435101a840d7406c6023f2fc0d8efe8d9746a70d7e86bd81b240878477f023f21af11a9c06c8025f11b16282ceb5e282c2aac0e428b0f429f037291b9686e642a8a1a881a8e06a502a281a840d7406c606dd836fc1c1e06ca035881bb815543f0342cc1052a393038f9160e442d63b011d0c390c14f818ac96aa0cc5038fd10ee3c315e2611cc88e740b3f60d122cbc0d748d77435e231dd0d4406a506a7035580d920dc706e5037e80dc406f20364015a9e29c31592d54457a071fa21dc7862bc4c2399113d91bb48ddb43510351c0d4206ba036301b29f81c383d0e12870a470b21a880d4a0d4e035401b240d4806c806bd3f038a77238f90de086f242c001a880d4a0dda06bb81c24167ec1a20595838fd888690b48af50ffe238001fd80ff00eab03c003e1c0fa807ee8e030564056783ef91f9684268cdf0c564290028fc18ee847e42f482c9c643c211e01ed1bd50b100ea703bf01f080fa407f107f591bd9084c1f7a80781f7a080287fe07ff91b3514dc0e9a03a703bbc0f780f7b07d303eb80fb08fb6040b8206c0e6c856804df0211e370500f07cdc3e6d11bc85802343109508af40f9e635621a880d74043c043b83cfd08fcb257192eba9d862b2164418fc15ca8d828a1703a503bac1ef40f8607c703e5e362497b8200c211c80783dfa0df11ae28d4e892b03a081dd80ef00efe078383c3c108f1aaa18ac8dda06fd0168117ee8641654d0aab06e7837681654168217f4c2c70bf90d56042d903282c08eed47e181dea0ffc0fff2348a11140e840e96074d81d500eb00759075b23ae81d760e5b4328815a0137c44bd42e881604108e3b301d3f0fff233f839681cbc0734073581ce41cee0e7b042390d9a342c160201d43ffc8a0839ba1ffe05641868b19bc73741ff88cdc85641580ac31461a28568021303fe80eb4078403e403ebc0ff519be0a10060c189f058085ef07fe2330a19441ff4075a03c201f201f5e0fe603fd01ff80fc284268a0d463103bc81604108f196a147408b7021b048a83ff119050ba2465344df03fe80eb5193e0ffc46451d359192c0f900faf07f301fea078519191f2c07da07f503fde07841f8225ec1ff81d5e075a43ae44bda319226f81d3c0f9a03f101ef81f760fbf231b2cf3408721e82080284110208300b0dcfc1ff83f0c1ff8084c462244db026f81ff4075a03c201f201f5e0fe603fd01e950b00403a679b040042d0a1ff88bb884960497024bc0e800eea077d81e081e0c078443c303c38080a0b4e225ea174412d68cc74665a19990ca406540655032bc0cb8066c069701a70196c0d36033d0e68c0b0008de462b21ff81ffe08ca4232315e84924045c077b211d910de0ee7447f022681dccb4805f932534529960a2a0503818440c780bde22ef814d91b5c86a2070783869810c1468147c04d10ee304006281a10100b42862a62e522fec0bfc0bfe03000317c0c600631075b81ff0897a85d102c03cc882d0a18a98af88bbe05df817800bc205e20319031981d5c0ff705a30169018b444bd42e8810050b00425422bd01f997df03cf057e9a15248afe8659432d232d9196e865206530195019540caf032e019840cd80cfa034c0332c1a6e0411053f91641090c4596424f01eb9145440397863096b44b7214b009b206214615895b846f23ffc10de0476626b2219c093c0ab7458f018280c4486204293014b01856099f04ad84b6853f8cd51378314aa080088078af30aca6953456842e88eb7d1a368d1e43290329c0cb20cbb02c0023794924456a446f811c19aa44a6820850de211bc862a628c223ac14340a1b046f811c40c5c05801239029fe2adc1369a29410018a548652032e0198419ce0cf6068d914dc8a7a2fd3433ca19e90ca80caa065b034d80ccc2dc122a1023291054096e5d9f214b1586c296814ae0621425b218504adc15180a9005540833224fc760b14d608b80c2b09e10ffe1d9f2ed690cc88ccb4653019500d180d3602c82303e28dc10010cb20cc7067701a640aa2c51f04b7220a86ce68aef118f0a5702960119115de18860c4086224577bada846f218a98a08858902c502c58162e0472062d831780b003ac144bf010010804420c1dbf07e4851709978583bb95821d402c82c03b3083ff03fe80eb407c807d783f980ff513d20d748d7a435101aa01bb40e1602d02f99859fd13550b00403a2271b132d0ca406590677010010b428a7f0415024fc0aa288ca42e40fd95cd1c10010b4287fe0201029fc84a8198a02a8a3f3d0b903b1143ff0255a2614219db01513050b0044cb432901964198e403a0200212d914aeda3a0cb80d1b1d6f81ff884a833544ee60c95c1f9e843c0f4b05801dda8eb7c86bc25ae080085a147ff9123c88aa8496049701c481c4e074003a103979125407794281112ad15f405808935449b6254112643af508a084740585076fa3bd90ef884da0565015180bac053e04b526f0054f5126485701d7a084c40e6077b22b280bac096b4333232a80a8c067a0aa5040042d0a3ffc14de0538029c81c701c76074c074d83ddc0fa20fab0735a24a81f34850202eb111e888ac8b0788d90afa223603b298474058503e723e7d33148cee433ca19480ca8069c069b1c66846f2109881cc055143e7233b919de8679456501948194c0654032e033f819f40cb61cd18d328119484764240012042acc8d28765423791ffe4429442f011d011d4070e470f81c940e54092a071f311080a04444442c0110f846941c42159442b615f40502221601c41084d10e61594dbde0ab28b2b058d8b3e82eb110b5803e42061d10310c863ec38fe75968dfa46fda1a881a8ef36277821c5a84500716426d414d82d0a18a91ffe440642ff02ff80c000c5f0318018c41cae0eb7075d039ed125407e26207a2be874d60502220883b6984741e4b0fd1046202133cc8a203a1404084c05801d35903980fd08aca84ad42b81db50fff21bc039681cb60734039c839dc1c3c050207ff90e700e62c01f21031088c87e884910493047ea1e322be81ffe0e6e61ec81ce10a7c43c703972eb3433e896aa0ec98eb2d3bb08dfb61678351c1ccc86be051510f75166d0f5a167c8598023f21150242c3ffc0b0a43c70e5d0fff039c214f8759a19f44b550eb2d084a05514208837e90a8a06a21f9fa2c98e1a41099dcac3ffc45f405a0459fa2c6c8776072e42c083ffc1cdc84267e590fff023110e00875e85920737211f97fc6048c046daeb34108d0e8a1ffe073861d58e6e847743968200aeb34873e43a1442310e89120e08da441d9c0b991d047e99ab061dc23f43ffc141e1fc61ccd04da8703040142d122aac16f604180a890401423f2241c09084386446d214d98344883b038421c251a8e06a506b58977909ec118618ac88ee0593012102352c9c286fa8fff057f8e6e85838e6e87ff90de9759a39ba1ffe34ab1cdd040144950eb9c858884450224011281d2c075403ac10bcd0a02084786d3086a058f8482a19783a3986c8befb42c0bbb582c090cfc0800840221a690d71198ebb351997096e44b5a14b086a60464422e0cd5176228614609705a1465bac18419543b05469ba4908200224dc1274082a03a2a232914543061192b81d210e8c8a07051f0b5f84eb4168514b40a571cd1afd350cb88cbb43290329c198e0699068f025b9096c862142dc33cba17f90c40089c05811f808e7e409c043240465214a0093c271e0b42862a432ca32dd0ca40caa068d81a701a6e3a6e12dd8d2010c448c674309166d9252a12700a240cc7524286649f7da346d1a3c8d1f43290329c0ca806590338032ec19be39a302700113811948c3a024f09cb82c081170776a3efb206aac1856c0c343d7e861a22776a425402a30eb7c2a9439fd85988afa02c30161485960ea6474fa1d450a0405d6029f05aa83b260425055330b3c1d1c8a0f216f105603a2c168975968a2a06fd237ed0d440d47036301b280da0070102762275916fe3e6b0c1d06090e09a2298dd0d0a89105c2be81d3e850202eb1e4b862b2168123d02cfe85428afa215fa14040b01093a11bcc2ba4473039f90a048d2a85700502850d08de6114108e844960502118a08d29453688df023883dfd1e5c8f4e44230480d494a86a14663a1a880ca40dda032e132984ff234a82d0a18a984e64283028110939850cc228211d10a1d177e05e1063301f990f38a34a4565016141fae85d6029f0662919de8ca6067d010d02ad5092a11c43b1c1dac0768840108de44730239c1d3c8eae073f308e80ea08aca028108d290b0a075242eb014f80a8c615a080088de42d0a11880a02424e42131039884ba8446044703ab80ea088c7456501965196c8652032a0346c0cf23adf4b73062a6129218c818cc07e64565017580a8c055246772ecd433cd08e1849eba8b74413f271e5d07be074f03eec1f7f08021d8ec22807972136884740f7f43df308f84628224b19b22211914dc16140bac07c15a29198b9f910480dfd5423790c54c20042c481628162e0472062d83178844a076851a522be81f7685d621132e881840c480e82b03cda843c85801f770dda46ef21a881a9c0dfe805d07fe2102225f87440884607ddb03980fc88aca18552eb7d17560d1b4329019f01a560bce053f855885650c2a975be8d1b4329033b9ca441a85779104f61e6c84da07dda1759a7fd06011bf48dfb437f237f91bfe86a206a381a941a9c06a80350835680d7406c6036e01ba40de00dea0707838680d7c06ca037401b980db20dde06b3106b908c441dd48ee30689108c0afa81cd41bb02d022cfd23b8884620e80246c08fc859220e7900ec1f74bbb58379091b839b0580057f0fba8200a168918ac847e4517016690c920c8f041d01041152e08864417906c1099285e8026925ec9f7dbf34857d01111108c40a960c8303c4776a3efb206aa136410ec1e820802882f099911dc44230480c0eccc19d60d122be8834a88ee7e373f0303b02136a092431590b408b3f42cc02cbc826c3b391594419102d022cfd1236047e42c903b3d0a8c0afb029f15ec857d413e8200a315908fc8a2e193a220e8164c0b3602c90221918ee8be7029104bd9192e8625161f0bfa42fe3055908c4234a457d0161482d692034350a35197e44413d03510351c1b9e0dda037c01ba8821c1bc7266d08de5d100fea882ae136e447f105680fb88fba60ae011d919769c6c465383479f7dc2cb82d6e590a0bac3378426d349e84774014a088104dd10ee414c1d1001d810ecc84da057f81759a55c2118828041412071a37690d4406f00707891800ecc8aff6bbf40e5805d0afa03b3217598fbc1a911a9e86a5035401c241bcf005a825c85f41d65903f50ec28760457d01d9909b304921d9cc12320850e8800ec087666055013681d9e858202eb349e857d10459108c3a2003b021d9909b40aca1a4f22e9c17560a9b02a7262ba0898e88082221d9a0eccc0e702eb3406a0572211a085c3159155608ee7fa1058181eb04016081237690d440d5a03780383c48c103da18ac85a0459fa19040c92c9c218acbf1805f301681167e864102cc3fb8841d0886a071303c481cc40e78077403a77873bb57df70c56455581681167e86410595241fd0d44373e803f02d27e44fca60d440dda048d8b3f82d123159814e079942f4817a0776a3efb206aa13640f408be702f93ac382d0b030c66a88659465b232dd0ca40654065501a7019960d371d37012d9690094cb031122e3dfbdc16850cb8865e4329032a8198e0699034f012d9690094d15d3702e3c2bb8188a12362cfa0802847e4517020e88070882f80593a201fd50211c0b0302a672e2111280760799426d0eed47df635991249023796b32093a1312877a44b741ff81ffc0fff03fb03fb81fde87f8072381c901d56075603c003e1c0fa807ee073b301b114cc09270248012480ed4847e435d235dd1af4c01f035101a940d500f3746c3037e80d4806f2070b0281817f485fc4dc6091801e8e84d8203683c991f7c85d60583bfe592203f4887ff100ad11dc08fe203130194140c1daa1ffc39b202810f2687ff100940ed4b9b207933012c74400fbe5fd50109602bc90d07add014514560a0f0cce22be80bacceee1ffc0f5b602622be80bac90d20bac987e109c1203525c81a851a8c86a45f9101a881a8e06a506fd0356c0e123fd10bf92aff42c03b389a032eed5d6fc20ea016417f1805c86a2036481325134e0886425f2356d1a8e363a0de00e0f802d3a8808030ffe201103c997364076a45030abfd160e0424767104016009a20e9fe341ae91aee8d7a435101a940d500dfa03790385817f4bf4a0bf93fe35b01050207ff100100ed4bfe32002a21182406bf2207df23f2d15fe0aca02eb1f2c96c03ffc87ff011887fec3ffc4243021dc1f9688477fd73fc5423f21ae90d440dfa1fd53fdb87ff021187fd40fcb5ff5a121808fc86ba4351037e87fb617f21ffcffa67e36ff861f7c85801dda8eb7d83d41099a79427dc14bc053063eb0ffe1d6583ef910ee047e4583ba9c823f235d91aee8d7a46a381a940d500d5b03790385848c0221a12363fa9167d05a2462b2c8f518fc0b7a037d218390d4a1c0a08704dba0bf88dfa435124c282890fd4d74b688b61fb42fe510ca409de03383a1f9cd1b07d862b2c9c118eebf134707aef21d65c34e91a768ca6065381a201a0e05690af50d8612ed3f110889064116550c56455582f5d57e80641029b22cf9091c6f1e7e902fea7f3408c6452d0e68d60d030fe0cb28cb74329032a80d380d377f1708de5fc2811d97f14865e4329032a80d32069e1d370c3f846f2197008ec8541058f056e846f21a151a1c8652065381970197e04765cd18219dd0f416850c548d1b034e02d590c0a319e0b42862a43410343c1a36069c0633a2d590ad2059602a5057882d0a5ef831541970734604a074cd0cbb4bdc8b5682002237910be0430021881c591c5e8718471721448146ce7a6113e06091fa68188175b2231a0800b0611fa682329118c882674cd0a5a1cd1ac1a0311416893b90315a0b44897644bbad6f80b7c2daa0ca40ca6032c832e9cd4c315915560dbb06df8383c15540c7745f30ac782d022cfd0b2476d238d83354432ca32dd0ca40caa034e034dce3343ffc1cdcbacd76613f0b0208bf239ca9878c83bca1db972a63b7e2ee410060d4286a446a7a1a880d4a06a806fd39aa86fd21a880d7477361bb48dde4351035381bfceb3e18ac8b2f7b7f0d5f46b321a880d500dff759f38eb76610742074b011141d36075403ac03ae876703a7e08fcbcd5088906704338a1948194c065c032d39ea82d0a2e9817542d5a0802b4721e7c8219808028fff1ed62111408900449022501d081d2c0e9b03aa01d601d7408160206023bc08f40e5b5f32afb190ba20bb70a7722ebc1d3e8744437821bc50de486a206a381a941bf40d5b036101b480e12043c03a3225985df407484283013e513dc8624750b0c565d65a37e91bf686fe46ff21a881a8e06a506a701b180da206d403780383c0d8006ca036801ba00e180706036c8f9e00e88bea3059f22cbc18ee8a2f02f4810f0190e84be060b830592edc315915563e864284014181d1c8748422e0fa207d2a0c77459522cbc0b082cfe0c54863c02c883a99113e08c7432ca194819ce069c0633a18580a3813c612ac043c0e8d0aab1f3403a991654a1ea07472227c1d3e843c1dda8f43c0e8cb25718f4b26182850f9bc18ac85a0459f22cbc18ee8a2f021e3dfc85558f9a07af20b2a42f4810f0097c265e18acaf0542c8bc32862b21d157b603dc242850b6c867240e9f5dda8f95d0b082f0542d022cbdee04168518ac8aab0753214f87c4ebdb95ebc8f7c01bf48dfb437f214d90d440d47035281b500de006c00368036dc0dd006f4036201c18150e0b2a431a0190418fe21ea021e031391d1c8a475f002227c0a2404ee05b58170573f204e005ab224dc0a9009c7568f855182d022cf9165e1c0242d12315915560dfa46fda1bf90d440d47035281b440da806f007030383c0d800db7037a01c300d880706063ba2a1c0888843c1efe214b80c840640028b031397c008b5702e0a186912de27ba0b4484a905b522e7825d416890a6c8a475efaa311c182c16d909f305a24643a3139179e0c2f16d505a142d12315915563db95ebc837e91bf686fe429b21a881a8e06a5028d01b500db80dbb06df81bc00da006e8038302aa816548634063f887a810d6043c0314a31391d1c87464523a2cd8113e04d806178e7c016d4854c05b582b1d16ac85ec02e284d083a22f6c874fc164418ee8e0f435101be01bf40ac665510c5645558eb3d17f486a203208373c5954eed47a1ed7620ba20bb7074fad7603a243ffc7a4e0e5a072f01cd01cd60739073b839ec7ab407315ecb81cc109b43d9b42e88d429e7d4eed41ffe0e6e5e87b49e87ff81428176e311d19c90d2900e70bd7b1ec3af62911dc05981ebc8b3e87ff839b90a7cf5be1ffe05365ec0811f9794a853e1cdd0fff0243028fc20e48e67422e3d7a8513ba079cf2065c862b22aac0a5c0c86189ba2ca90d4406e85d67a351c6fdc10050b448c56423f2f29509080518059f22cbc18ee8e0f4351036180df00dfa05fd2bcb957e885be025d21078e05c10050b448c5647ff82aac1cdcbb3042e88eb2d1bf48dfb437f237f90d440d470352835380d420d5a0363036ec1b7e06f006f50383c0d7c06ca037401c300d8806d905550eed47a1e073042850d2907a62047e45170f2e829b43159155608ee02cc021f8167c84be0595228bc0c82265e73443cec0200a21dc08fcbc01059f21210164c059204838f45429dc3d0e090021a940d48043a381706f04a1621a8817cc06f806fd32a89d35badf8200a168917cc05fc46fd21bf923b886a2035281b701c343ad14356020f80a98885b42e7020bc192e8a5e782f35996b7306ba46bba35e90d4406a50354037e80de40e1668a73b3043ce23c9d09b4d5e6799e3cdf4a7721bc10de48de7483721a880d4a06a803648363c1a9ef35a75968dfa46fda47710d440d47035081b180d941dcd4200a28b80874043c0208212f92f6c1ae91aee86a20352837e80de414ee75973baf431021a651a6e8652065501970196e398703d822838140e0f2b531507ba9e55031dd164c05e902d02321d188e0c1605b5217c4795804105e2d825184bbc12c8152c174208028be6059781489e4bc10842a641005155605365e4aa2f98165e052202fe237e90d440d5a06dd836fc15540ac74210887f8200a168978e43acf42fe22fe90d4405f402f8835fc1b0c0d9f037c01c14647a0c4e5de62279c13d60976425d220bc126e05be0254a13b1112e0434020b232ad0cac86520653019700cb4cd52080285a2462b237e91bf686fe43510351c0d4a06d403780383c0d7c06c4063ba2c9864e81a1704bb225dd2fe8041056868a4799388401863ba2f98165e0c974563a1738087415320b4485e919362d7000be80b6a425f1e8e862b2357d0d6086b14359235990d440d470352835380d5006ba037081bc01c1e06ca037201ab00dcc0dde06ff811f90ad425651e0d2c9b0165e31de27d6106e08ee011111abe86b1435101a940d743c244373011f9165ef06a18ac86ba07078111108fc8c77435822c983e688d470e190b3e459fa1648587c168918ac8dfa46fda1bf90d440d4703528366c0db83bf95d68a1b400e0207060290019200a9884e2062722d5c13ac1842165e043a1df3a14c0778e3bf94351037e8e014100518ac86a1035d0383c759e8410423f231dd1bf68dff45930351c0d5006be06b301215105c111208028c56588e8b6c867d004104222211f9105c0ac61de9853b80bf88dfa46fda1a881a8e0e0f035f0c9e063bc1bc10de486a20352835ec64a2920053d30a47430d236ad0d4a1c120d4437ea29dc862603792822c2d04121811dcd15209b4d2ae0ffc0ffe07ff83fbd137c39da0ffc0fff070f226f8394c1a880d4291021a368d1e43290329c0cb20cbb66a905a143152ee810bfc0bfe03180ee9d0ba2e74a0c408699469ba19481954065c065bb35487ff8ee4d1c6e0f860735287991b5c86a203508ee501e3485d6766124403a4908de431523ffc75ce3b3842c481628162c0b17062d81ce5757ebb8342eb01e4570d4ecda48e43afd03c8aeb0512fc3b7c592bbb39820021ff876d28d1b546aa1948198e0cee033e034ac0d322fd3454d0edb0179c2d8b156f093f1da32295c4b7416857674865203308343c14fe3b5a17e9a15e10cf48614065502d590ccc093f767d040042d0a152016ac893f1d9f2199119968ca6032a033e81a6c3b46452d018850c448aef05b78231d104e2ade080085a1446521191104e0aef055ba2dbc3104b70412d6896e5d98895b9d60010f07a34ebf1d9845b3057b4e1e5d74419480ca8065c065b3354822e2d8182d0a29fc2f9a85481d90a19480cb80d1b034e02d5974dc3354465ba32a81a6eec4a11bc85a1432c81a644c4a2492023b232ed0cbc8ca70655034780d3c0b565d370ac20a68c2379760a26251249011d90cb88cba592e81948194c0cc703313afe832ca32d964ae0652032a019841996095b12d7387975e508de5c75a346d1a3cb9da43290329c116e0659065dadf682d12315970d4387442fe2eba0728e85e802f48eb98c464e6bdd4142198200c91010d488d4f435281aa00e120de73b8d05a145d382eac5ab4376970d01bba14b41192196e8caa1a6f0592051701160242c33380cd804bc133f0aab035d34a883780383cdc643ffc0bac1cc20b448c5645fd217f10bd205e805f3017c418eeaf2b16d535d81e6d0cc75b8307e445650e51d12fc0a7f1d58217440bac38eb43c8a346d70e8865202f2019f02ac410010b4287fe14680a11519de867946530195019f40696065b015650ab0882705e72232916de0a5a0c4508fe689f06ba46bba35e90d4406a50354037e80de40e160dc639478707a1c290d440d4e036481b20b2c4ca2c6fdc10051074041102082216d63ba1a860b40a2d9167f0a3f08fd106e730d062a5c75a18241a368d1e43290329c0d320d3e069d8e9b8187e8c260633a1639ce9c3c6d73643b2a1c54b9b20e211d6e0c5507915cd9076882d0a16a1ce941001104c06090273219c10ce48652065381970197e08b7046f211d90868e87a0b4287fe1d240182474828652032e019b8734608c6432d232980ce23a1f42732138116dc3a3542e28bae834a234a90ca40654032e032d87346231a0b4287fe032c819c00d28069904632139914b40b6e061fa2e1c5d7416850ffc0659432d232d9196e865206530195019540ce70338834a81a6e0609027322db8175c8b870278a149861fce810222418244e542c7824141685118c8659432d21948194c3a0d433882db80b6c139a175c85251cd1a171419749dc309e305a143410343c1a360b5642b4b9dd84350247c1136e7fa0b448c5646afa35990d4406a873e70b1e0465212090cb48ca6197d066e466f21948194e0659065db9ea83780383c1bfe772a0cd88cda4329032980cb20cba1cd188ca826c04a7d28d21316187e8aee15b70652032c82278463c14800bd231de0d04b9d81a0f05a145c38171057b4346d1a3c8652065381964197639a308c905e60c7d05a1431521ff81ffc0fff02d482fec0bfc0bfe0300018c00c62072a072b83ae81e1e0f9707db03fac0ff80ffa43fc239ed0ca2092a04df015a00fc4b9b1076d2e6c80bac3cae10ae6fe608c40a06733f244043522353d0d4a06a80384b138846f2e68c11948464444d022d823b4d13846f41428623a24405b7b05d60795ae61c0f608a0e1c350e1d10bf8b9880c46291010d488d4f435281aa00e120de70dc60e58518aca65342f48192863bc2118c4641091cc1ce1a80bf88be6359b044e1cbca1969196e8ca60655019c41a6e09ca42948c3f846f223294c4a091e052d011d960d0dc7a113411da1abe86b04359235990d440d4706a701aa00d7406e9037c837781bfe047e42c906f1c59f41ff81ffc0fff1c7e0e5490ff487f6473ba1e710ad009be021a0e3a81e4e85d66bb107fe07ff8e51d1ff48e7b43f423ced137c0aca1c9d3878853fb6f783ff03ffc726e8564056501e691cde8fcf44df0e4e8086838ea1aec38fd82eb0e3f50868e372080088de5c922175871d696c51c7ea346d1a3cb8ea43290329c720e0659065d8219c08680827079735e183ff03ff81ffe391747c3a1f210e688f2e42b4026f8086838ea1aec078c820022379720c84b40b628e3a9720e28454677219e50ca40654032e032d84c4a08276bc304341e6d08de43152e3f5680c858a058b811c818bc30aa0fc916c56ca30400446f21685088c088e075703adc0ea088c7456501965196c8652032a0346c0cf225b94a4105a19c6e03cec1e5c079c079b01e6915940a7f1421a16850ba805d205ab2ded468dc16850c54b7de45df817900bcc0bcb1c45a1ff81ffc0fff1c61a395c1d740f0f07db03fe90ff08e7b43f4219440ad00aca1c3c21745c3a41ff81ffc0fff1c470e2b91c6c0e9603bb01ef01f0e87c603e423e580e6885680328812801e9c8a0e1c3a2c4bcc4643ffc14fe38a71422a1748713607396bdd08de4315233bd0cf28ca6032a033e8196c26251b2fa1624162e15660ffc0ffe02e8817486bdc8e4603aa03bf81f4c07ee47f32c3140ca2e1d20ffc0ffe07ffb88683ff03ff81ffe38151c36215901594072003f483f2d0ea20fce0737a3bdc1f3c0fcf43288e1d1625eabda0b42862a42ff02ff9b45c2fe91bf48dff435101aa00d420d6612200444853f8d809c31437e90dfc86a2035281a840de006c41220180f846f216850c54b8521c15a1624162e0559433e233e90ca40ca6068d833bc16ac85d2508b05a1431521ff81ffc0fff05fd817f817fc0600072b83ae81e1e0fb603fe03fe90ff08e7b5b45a19440ad005d105fd237e90dfc86a2035281a840de006c412200603d141c07b042890113809c88416467321950657416850c54b82143290346c0d380b564633a17480c24a11a11bc85a1432c833b8508a85d205ab2da3468f41ff81ffe0e1e42b40729846f216850c5487fe07ff03ffc0a18050e071b03a580eec07bc07c3a1f180f9087ca07cb01cd11efe8568032882b2814fe37ea42e88174817f48b5646fd21bf91a3686a20352819480d4206f00362032ac488004164c07a1138141c3d3a154ca8d00677a32980cac0669034c01059130c889e0227014b1682c23790b42862a5b868df350a18050e03e281f281efe84c64565019a155d0865202ea01749895416850c54b71a1bd9a17840bc4063203f322b286f6e86684334a335919ae86520653019501954065c032d034680cfcd692098c8a4f09890652067736f7846f216850c548a7f1ba78de9d0b120b1703fa0d735156e85d46d61062a5bc30de210c5807e845650de506f1e8659432d232dd0ca40ca60655033380cd20d371319a14a5b8f4247814b40a571b8f259b9aebc23791194889e1bc4a19480cb8d13e1ffcab5e0b4294816ee708de47ff0346d1a3c86520653832ac0cd0067c068b832ec199e0cf7020b211d94c66889e1bad0145156acdd850ca406590334033b80d320551455322b286ed085284c8b04645249040e50cbc8caa034f02bbda40423790cb80cce067b0abc408ecb60347ff02b2849248554032d232980cd20cfa0346098cd6e682ade11bc85a147ff016940ba435cd1b92a19480cb80cce067b01a7008ecb7334565015504924865a4653019580cd20cfa0346010594c668ab7444f014502c8418a9508aa8d00677ad201194c061203348319d0a2898ce1aee90ae435281a912204168519dc069902a8a2e3855ea852c0c4305a14315217f817fc30fe0b42862a45138dc40131c84c6426c0178812f4b6f6199d0669465301969312c23790b42862a5b722237c08e036f51b7fa17840fcc8aca053f898956d7a156a6bdc87e84565029fc4c4a8cb6432a019e40a8c2a7e0ca4db960b4285a402d2817486dca8652034e029fc4c4a8cb6465ba195019540679069b8d22c2a8c1965312cda28080088de43152db590a18050e04150128420c08d1b4329019640cd0d9820b42862a47ff0daf10bc20632062d01f99159436c64329019f01a2e055a455b214f82c84100111bc865c023b229fc1054091e02ad2232963d433ea11bc85a143152dab90b120b1703fa01f916b9a8aca02ea02ad916ac9bcc0cf90400446f216850c548ffe1af7217f817fc0bff031601fa11594369343290197008ec8a7f0415024781194865a4653033e80d0c068c02ae22b6c2c8410010cb20699061fa29681054232a194e0cbb689f28d00c41040042d0a16900b4a367007bf81f906cbe05d2053f820a80aa28b8e1b39a19480cb8069c081cad201123c0d374465232a865bc19640d321d0c11950400446f218a91594365d4286014380ba428454677a19e510540ca6032a019a4196c2d88098b04005b2c08de8200223790ba435cd1422a33b90cf2882a0329019500cb80cb66bc3062a43ff03ff81e4c8e2b03cb01d100f280f2a478d01e4861920f1f43c881e250f180e87079383cac0ca20aca021a029fc6c5885d205470a340508ab1190b36233b90ca4069c1a402184818ce8c7a66ef08de42d0a18a918acb5ee1b010d80d0bc805e605e58c46516ac85d1068da347917f486520653837e91bf68cab065d834ec0d440d47020b211d918ce86ba070781c30089c089e02430191018ee8f1643c8211f9164c051851b535cb6c01044c1822a62582d0a3ff86be60b5642ea0a340508aa8d94677a1814194c0cfa03462ad587ff0346d4c748652028a2ad78200223790b42882a025082d591a368d1e43290329c0cb20cbb131282329123c11da1d9c8761475fa1d810bac04d80281341d826d3596846f218a919740669067d0131114fe050e02ae2162423b41f911594abbe0b42b5c142ea02d591a36a63a4329014a00cb2089e119528d555a932760b450b263e6905a242e602e6c2fe4351c36841658633c2ae80ffc0ffe07ff810d01274096e4663a19911994865206530329c0cb80cf6067d01a300d020554056589894080088de47ff011d9123c08ca4415822780ab4855942f30590865b2195019969852080088de42d0ad3d115743579420401024088c088e04730239c1d5c0eb70463a1965196c8cb743290195019540d1b0665819e41a6e04b6531802d59171ed28e080088de42d0ad48114de0538029c816a81eee07d107d581f64080c0b4702d30154519dc8cef433c219e50cf4865206530329c0ca80caa032e019840cd80d2e034e019a419f40698033b032d81a6c0666025b225b9494a354944bf81300156ea492023b2247da65c23790ffc353b1a93221a809820476448f0d4c008c88bde0487822d80910d49e11bc862a42f30130818ceb530023b2247c1194889b0305201b846f218a9123c051e02322296d116c090f03228267c4adc2379098a8528051381191116e11da080088de42d0ad3ec6a148496049783ba81df6096e4663a1991199686520653019500cb80669065b0d13d10d40a27130d05a143152d3f80868093a04b721991194c0669026222efda4f43f7da4f416850c5485e2693d05a14315217f817fc093a04b7259e0665cd3c965141fa2698234e51a74a19991954067a1a7522b28eec43bd9a62410010b4284b6449734c58200223790b428a6f029c014e41eee07d103e72154515940cee4677a19e50ca40ca6032a0197019fc0cfa065b0d32808ec886a048f815650902232a11bc891e02322243c09122afa66c80f7f03f301f91a01c100111bc85a1420401024088c088e075701d41118e8aca032ca32d90ca40654068d8332c0cf204b65318015490b902d5a08008806693d05460aa50dbb06df8383c1554414a0b08d1ae69008621434e232680ca4d1a6683a34521a1b029fc084a0434049d0154512dc8cc7433221948194c0cf6032b033e80d1806911a45041685c73480846f216850c54b48142c482c5c156e8bcb02a40b5682aa347e8315275b8310c23790b42862a47ff0152068980b5645e5816e5156e8481063d859086ed237790d440d4e03780383c1bfcd14e681485985e0b05a14663834bc0d3224a51318012d916ac85c805c7815450c40853e0c15040143508383c088886b1435281ae0305e5dca63e4c44e29dc6e320cf48caa0333343392490476848f0247c23b41685084a0434049d0154512dc85480663a199116ac8652065302f2c19ec0656067d01a440b728554020b22b5c55bcd0c91a36865206638109530a4168514fe0425021a024e80aa2896e42a40331d0cc88ccb45ab21948194c065405e581a700cd20d3604c721450a68c10959b2431591bb48ddb46ef2377d0d440d4706a701aa00d740e0f037c837f80db4047e463bacaa1145656e25b9833e802d02164823f4cf28680631f60f3507fe07ff03ffc09b43364039001d441dee0f9e03f483f280f800fcb47e7039bd1f9e892a04df019446776853019df0cfa41d9cb2a44277335299c7b3de835d235dd1af486a2035281aa01bf40705037903858ccfc315967980f56451581458660886ba46bd21a880d5006f806fd0385865508c7745f381e8564aecefe66dc18aa171e2d5a1ffc33c5426d0cd9061a23f2e0ffc0ffe07ff83cdd0e6285681e75325d66a9048604770c92d788c10050ffc0ffe07ff8219866f2b38c426d0cd900ea20ef707cf01fa41f9407c007e5a3f381cde8fcf59c72ce3c1ed6850616e60ce480a6c891a02900ce710b082fdb1f8f0c56459fa1681240086a5037901c1829dc0629463fb27086d721b615b921b665df098561d9c8586469507fe07ff03ffc0f300770079ba1cc51e74879e03cd22b2866fc076042c322f9983d2a1150cf28654065b249299bb0792c3cd431ec3114136866d89e4b03152ca9165460a0707ab2914518aeca2666d233684f258f9e8f258ef787ff8cd0866c60e6f4565334383ff03ff8667e1e4b03f483f2d1f9e87a159518c95c64ba335219aa0ece8243023b9889c23794924b7da45a4858507e3a5aa80a7c055142a4024e812dc8cc74665a19480ca80d1b069b2a0899251f0a84cd0ccf966789e4b0ea30fff0f258e6f83ff010e410ec3302080d087980a6c84d6051f0ca911594328a1953acc1c23b8332b195187b9862b23ff8252c0bf742fe2caa1647a05e40635018d80c781f1c08370c9ed66361f091edf22f942c2852ed378e86e94375237591bae86a206a381a941a9c0d6e06cf835180d9c06b603570a25809c4275e0df28d470358044487e501f0023f431590ffc0ffe197581fa41f9407c007e5a3f381f9eb2a4451f014d91b5c8daf436caca880d440d4706a70383c0df20dfe65a30c5643ff03ff81594328a1968228f80a6c8dae46d7a1b650d440d4706a701a841c1e06f906ff0480c0ed2076403b523b6c1dae076c59510917995443159654e9203421481a850d4886a6435101a941a9c0d7f06cf836b80df00dfa03848367843cc0536426b0148865588c6a0635818f009c432ae45fba1790179e323d0f8e0253c13aec9ee0ffc1f090f730c5643ff0caa01ff64006252cca9a65463b1a0b448aab27d50f6b5915a61586d7236bd0d440d47035081ae80d7c327708fd05a242f482fdd17f485ca19480221917d68d5e435406fc826b0269c0a6c899746d7a351c36542b29684c1685494aa4514663a332d419c864c0329019500c100d1b069b02d590c2418861eac87a645651f09828c02c9993a42fdd0b942fea0802883a0208220b8242c31590b348c77546686ea8200a315917ee8c7e0320820e80b40885b4587a20b808302baa11bcb2571249011d90cb88cbb43290329c198e0d1e5b830659465b219480ca80d1b0665adc186d701be01bf40536451702b197d3cc7c990b419e912740caa0333096e8200a1044648086a206ab020e842d410050d42083a082105a2462b22aaca3ecc880645e891b07ff813f80a040e674398228fc64589d69383b321642cc2fd49915a5c598ff040183152331d19968652032a0346c0d380d3613098319d184e773a1234c7ee0ffc0fff0809a19440e128e7a43b621a940d48480e18ac87fe05558c7dd6402848e19012480d0d4286a206e7837681bf40b3f459f2161416548c6b099b0a2647e7c3ffd8ffc3ffc63f631f61cdf0428042b041082c32f048901a1a850d44091b383b0ece45651f2c82828283c0a127f161ffe046218948c77063b289f718ef8c7a0737c329832d4247c465421d80f42b1e418608f1f977d013641ed68a0717878f56843b8c1c982dc1a886ab41ff81ffe06516257312d448d83ffc63648a5f029885b15137c09b7026f014041cde8732577d0399d08028c564555820e8122c042e46ab2355d0d5886a206a381a943868af03436801ba00ddc082e04178276d167e8b3e463f82b7c59543ffc123431ae55ef873c8200a31591ffe083a048b0c5b110ee087e03992c6340e60842e42808bbe81aac8d5743562399d0d440d4703528383c5e0686f9036c01bb80dfc0536459f2321814540c7745f32fa7982182cf9631286a262dd040142d123159155606dc06dd836fc0de00e0f0e1a22aa82c14082f0dc621bf91bfc86a506a701b100db204ba429b2321818ee8be60563a2e7c2a643558082210b20b4285a2462b23ffc1cdeb13b4351035581b4c0dae06ed037e80a6c8b3e458d83218140c313c52202c4bc0d488d4f42fe22fe90d4a06a802f201c241bce0c774cc4217c014540b6a43cd22dac14fe04340be6a152016ac8d1b468f21948194e067c067b8155055bc104442dc10050d42702e17cc31de1bce6e3218ac8aab06d70373c1bf405364595219085fd49101203a582a0ffc0fff17788e7a868d8b56846f22b28508a8cee433ca19480ca8065c065b011d9123e0a062fa706a14351037e8252c90f60b42862a45e581798508aad2c3bad0c5643ff03ffc155630f943f803fd918d6073c4328815a0137c129655efa37ed1bfc907906a3835380dd00dde059fa2cf91654858514238ed787ff8c10513ee053205338c3010ac830c51868ac39d60f430c942820c3a50ad030941ccf07fe184a07b983ff03ffc61c030c9428481db10ad01cba0ffc30d842b401db10a0a0a0f03dcac3487afc3ffc0e5c850505078399d1ccc84253e2307fe07ff8c3301cf485661cdf07fe02b402b387e7c1ff81ffe073042b40f2a83ff03ffc1fcc85680e73284360ff08de43152c1e46126858a058b02c5c18bc07e445650c2b50a12050403b423db90a8c045c02bcaa350687c1e45615430620ed107fe07ff81098508a8cee433ca19e90ca406540655032bc19fc0d1b0697032d80ccc2dc116c3821b8157c856045470bdf85652e0d8b550c228611a308e4284b08b98310ebf825a0c1883c963b3a1ffe28430737ac1fc1e3e8426183703dad140e0f56578eaf1082820c1507b5c226846341428142c3afe1594b8021ffe0877039c8c16d09683064421303ffc2d5430670733ac1841856045c023222968609698aa35f019721ffe0a07178f8e6687ff81cb9141e8c56196ea732465501930184e0d370c430fff039c81cc10a12050403972399d11bc8c2b022e0109060922dc20232211d914b4065c4d7c0621865ba9cc919540d37299704164eed065a86ed2bde06ef41ff81ffe2ef0178881ce41cf48e6f4328816600acc302b428105b140e60b0310e85872e87ff827ec13fe0e674733228fd7be43ffc5fae89af029885b15136e09ba039921cc55fa0c07e18ee8be658e90d6e06cf8373c1bb40b3f459f22458084a0fff05558c0240e5c8585046ba2ca90e708897031e014f836ea0434049d041687ff8bbe85fb60738456f815c02d542ffc4a65a24e81a6c896e432a0ccb846f218a91ffe245107332276d126e096e4663a199119948ccb432903298194e0654032e033d81a36069c067d01a300d220676069b0bf4d08ec85540633a10d00a900a2702f32b21829f022780868093a3b750fff17e701cb91234bf46084a0a7f0aa31c1d435101044e1a411881234040142d1231591ffe0aab17afabdf00e60842617d1a1a880d520dae06e7837680df00dfa029b22cfd167c8516051502ca915bc057017d3a17c417cc0c774384a1a940d4806f205b5221ec0820894e083505a242fe22fdd0b74afd208028c5647ff82aac0db80dbb06df81bc01c1e0e1a0555021f80e64aef90733a70d108142f90428b2f80862b214d90db086d9436d21a941a9c06a8037301c181bfc0ddf0ccf82cfd167caefb063ba2f985e0e054c158f2f73029b236b90db286a206a701bc01c1e0dfe39fb051605150bda10d4406f806fd0bcb917cc05fc45fba2ed95fa41bc01c1e160a0dc621bf90d4a1c344362012904bbc31591ffe0e66579101cc15e8686a203780383c2c141b8c46fda1bf91bfc8d470352835381b4e06c4036c8377812ec8977429b22cf9190c05195701ad2d862b22aac0d520d8606d3036b81b9e0dda06fd014d9167e8b3e464302ca90a328ade02b8021f85e5c8be6043daf2a862b231dd359a9dcb0e1305fc45fba1760176c04c8020d012e52046b4461ffe04260b550bc7410fc1cca09b228454227012783bde896e44ab8199148d88ca60557819592e1cb42d779421d83d0c5aa8508a844e0ee0a12783bde8aaf04aba46c830c017c163a416105b982cfe0b4486c106cd81b4409c209ee427c22e784b341644587c10984b8a8cc74665a19480ca8065c065b262a83ff021dc7e7c1ff81ffe0aba05650b8041fcc0e7a5767229a820268e0f4384a1a880d4a0d6e06c301a900de42ed8576caba4c140c2e090ed907fe5dad07fe17698bb514a1412913284a265704c1ff80a0404fe079525fd03dcc23790c548c5643ff0b9d15d2e2e96428105b141e5484fe0280028180f728f5f43b6228fc5d3c0585132981fb11e74aea3029f014d9331485160677233bd18ee86520653019100cb8069c067d0319d08ec85e64c91097744bb212940948408e1b5ca64f4351012900d4299421c1e8709435101a941b0c06a4037917f4974981ff94a1c14d90d4436ba0b42862a43ff029580a4805020b6283ca95cdc8b6b050301db10b0a07ec429f0662919dc86794329019501a36069c0350034d816ac8614030f2181818ce8bda02cb064697102246c0ffc2e3c1736a28fd7034abf968241ff8544289160200a1689155608db46b7235bd0d7086b943510351c0d4a0d4e035081b840de00df60707838680d540da7037201ba00db006ee170701b141bde053642cf22ca9087008760208211585c7c2e40163a22e580bbc8bba462302a19229416890b942faa5c061793097307fe04d785b15136c2e0003d2a1db15c6289fa03dca22f971241ff85c5086a206b70236d117c07b944ab0b4ecee6410050d422e24422f1c0b846da1ae1110e06a55b7d2e1e570216c583ff0b4810a0404fe050303ca90f72876c5704a35b90d7286a206a701a840de006c52fe92df518ad2845546a8a3416bdc251c5b541ff811b688be03dca13f969041408f25c1290128c14660ca2b6a211bc842602808a11519dc86794329019500cb80cb613128476836c01bb80a6c8c860b3d27f20803040142d1231590b32048e083fa14d90c840bf645cd82da917d684a604af04108200a3159155608db42372245c08bc0410422b0106412ee8d8743622351c0d4a06e8036c01bb80a6c99800b3d2d46045f08db86ed21bb91bbc86a20352835380de00e0f0383037f8ccfc27ed312c168548e204d95af306ee167f10b0081921a880de0180f436221b150d4a0d4e037f03838ccfc357d0d628d66435101a940d5006f0070781c181bfe667e080088de431523ffc5afe8589058b81ce50ad009be16c001da1140c28454677a19e50cf48ca6032a032a819f40cb60333010900888991803c8a29fc0ab284140413825b914ae232a08008a8f055f21070106e04b6452b84648c8f998d96bbad20829b21b411a8e36be5088a613516f096e449f8b56852b014901ffe0502027f028182d8a2d5d56ae0399d0e60872e56a3022f811b688d742c28b4fd112e07384677a14f80b1c0606065301a182b74b5610ad02d590c460ebf8c8b198d831523ffc1cce87304397222f85a8c2d3f4677219485a3c069c035001cc918ce8c2602cb017b8323435b90d7286a206a701a840de006c539a30fff046da161433161ce20cf48caa02128199825b435b90d7286a206a701bc00d8a160a04bba25d9128c09474cc90cee43290346c0d3824b316ad0d6e435c21a880d4a06f0037f058285fb41518b5cc9104677c3ffc0a0004fe0503039991cce872e5420021e8e554168918ac8c8e05cd0beb8200a104112cea6981a8d04a604af8b6a82b4026f8edbc24e8508a9bc012dd19610a6d060a0c4507fe07ff03fe80f0807c803e483ebc1fcc0fe759db040042d0a1ff81ffc2bd8424b0b1241ff407c803e483ebc1fcc0fe703fd03fd81fdeab2742b202b3856028fcf563d0b2b05950852e061b010050b448c5645558b1fd0d4406a106ad01ae80d8c06cc06cd81b440da806f00707811f916d485ca05cb0173009728d87436221b151a8e06a506a701af80d9406f9038081c300db006b915ae812f8110c883f026482f58596084f942900138524000c774242a13a0643c1ff80f7284fe1459ab748809a19401c1e86a258ff0c3602d121ff858fe86a20350835681ad406ba036301b300de00e0f023f22da90b8405ca02e6012e51b0e86c44362a351c0d4a0d4e035f01b280df20701038601b600d722b5d029b212f81456090613fc83d7d0ed8850053a505a246c3037ac097285cc0bb905a2563882da90b9804b94edb0d86862b231dd20fe325e0b4486f04378a1bc91bcc86a206a381a941a9c0d8606d7037681bd606c20369037dc1c36070906cf012e5202605cc02ee221d817d40c56448b010e01234091b04b3a14d958940c774643014580b3c84e1031204f886170c9785db8176058742c44161baaf687ff015900ad00acf07f70391c1d5607d407df2b05161a43ff81fbc8568565b0ffe07f7215a1597c3ff82c1486f04378a1bc90d440d470352835b81afe0d860364836981b5c0d5b06b5836681aee0d8f0384812e5202621e6023f241b90ad00bef02fc01fd80ff00f8703f72bc987ff023d811ee08ee15f103fb8549286f04378a1bc91bcc8de743510351c0d4a0d4e03540357c1b0c06c906d3036b80d8406d207038363c0e120d9e06a7812e520262bf108890c564555819085ebc31590bf00438048d0245810ec2813029b2a0fc12ce84e1028ca13e10c681866159e11120ad006510dfcabde843b8fce8c4622ef80f8c07d603f80a88076bcac315666856415dca1bc11bce86a20354036181a9e2bcc09732b020803040142101c0b823f2100518ac8ffe123081080110c84ae026a03dbd0a6c84fe0515814601eb68c774322280d8200a16890ffc2a061524a2b380ad00c3607fd01e100f9007c907d783f980ff40ff607e7a2da90b8405ca05cb0173009728d8646c3a1b110d8a86a206a381a941a9c06a106ad01ae80d8c06cc0707838680d7c06ca037c81c040e1806d8037701ae420262b5b15af012f80f4aab43023f223f8110c883f15b90aded0a220a2e079d213604c741ff809920f3a426c02639149c28cb03b62a26446dc16851ffc066843352335919ae865206538195019540d1b0349034680cfc0b56453f816e50ab88c0f03028590843b011f956ae10060802ab43023f2ad110872041055a8a28b80a6c89a609930c564555825ec17ac09ae42970148818ee92000643a1215115e0458183f04be56710c5643ff0246812360536464b831dd0a2c0c8607afaa5142cf41ff808fc8434079d228b8264c62f90ffc2b2747fb2194423b84a5a0ffc0fe75503219440de09dc4560b05a2481921a880de00b6a42e615ed82d0a18a9299a08de42d0a18a91ffc0b56453f016e50c0a0c0f055ba319d0b208a3b0326023fc52dc19a1227e267a0c28188655feab0103f0041b9583c181431141ff82c141f8618ac858c058d0b3e8210088683ff015a03f0c3ff87df4168918ac8937025c0a971178c2ad042fc041b8b05419a00d32098e42948621868d8150556a423790c548589058b81da1156caae019f508de4315214300a1c0f2e4763a13190cd28ca60677a84582002168514de0538029c82a7921682afa0cf80d1702c8055c82d0a2d5954108c0f48df07fe07ff03fe80e50075a03c201f200f920faf07f303f9c0ff40fef553101f850ffc2a64153883f3d15940c5643ff02aac186c2a9f4351035b81b5c0dda06f581be00bb885ea45eb217080c6806420320812880a6c8f5f448d014000ffc29d203b62a264513a9e940b3d05a2462b21ff8155606a1035d0366c0da206e903780383c1c340b6a42e101728172c2a7b07afa13840a0029a75539823b80ed8a8aa544c835bd0d708d47035281be40ddc05ea431a019040b34167a0ffc0aab025102f590df28d4706b78a2a9510c1ff853a43d7e08028aab0567010e8206486a203508104108888946035822f591a8e1be60ffc0aff0fc30aab0809a327c1c1e85ea435106f894c4a1a880d420d5a06b501ae80d8c06cc06cd81b440da80dbb06df81bc01c1e0e1a08098a818548a07fe07ff03fb82c143fbe080285a243ff0a80d09480410421d010e0541a078403e401f241f5e0fe603fd03fd81f9e847e45b5228ac0bb20b9603f0a2b2854468afa0583816085240876c43f6235bd08a8059234c907fe150f81db1140ca32e5154845406b7a1ae11a8e06a5035f01b400e0206d80242a14d9240085920593014800c1c04e209d905a2462b258290ad00bc7531505a1546b8b5683ff01fc82c143f9e0b4487fe05558a6402c140b6a47fd01ca00eb4078403e401f241f5e0fe607f381fe81ebe85c202e502e58172e04e1055501f850a000aff53d1052e090b29a74477031590ffc29c603b62a7481f9e8ace021d010f008888ac7435922cbc1a9c0460063ba1b6409f205180523853682d0a18a9159428d0146a82d590c10062243260326818cea8d40d39040143ff0647d159c0fcf5455235bd0d708d47035281af80d8006d814d5a14b8536204104254a6060087225e5148f0401420501064110c8485429112008200a14d9145c097b500705a14315231590ffc047e443b824581234091b07e7a27b8192e07b9463ba15182d540c2b031e066292d641e86453f01658bde4168918ac87fe05e383fd90ad011dc17ef07fe07ff0357c1adc0d7b06bf81b241b3e0dae06e5037681bd60dfa03800a5d91fec8fee4328815a094b41ff81ffc2930447b023dc52d4295407f7a58291bce86a806a79d9e82d1231590948265046a321a911a9e891a048d8351c0d4a06a8070d81c241bce101305b5214d90b940b96028b0325c63bc1ff852828afa0222221dc0ac8056807e7a1e100f900faf07f301fe81ebe87e143ff01400513228cb0ed907fe02222245810ee0568046d83f3d0f0807c807d783f980ff40f5f43f0a1db113fe0b07508707fe07ff0a2401ff4078403e401f241f5e0fe607f381fe81fdea8ca43f0aa46915f407fe0583816080ed8a85e0fd9045408dd062a43ff030d80bb885c21478a29580a0004fe050303d7d0f72876c425101150145618d4479d2235d08dc8564056702cec0b0a0fcf429b21fb10a8c09e6029f02a7909d886794302018390ca817b7031e034d818ce8c260c3d040143ff0a3700ed898d4456703f3d5132046e446da1064120c04540254aa275107e099743522a3310d4a09a62db128cb42b20444860d0c8783112326946947054181ea34a1a36865206772845831525edd00e434d90ca80679508b0d470e112718080316aa508b040142d121ff808fc8d7646bba351c0d4a06d2035201bc816d48b9603f0a2bfc515c076c45030a2d8e05c309ceeb41ff8087428431f9f07fe0523a1ee50c882844508b07fe0c6a22b381f9e840143ff0a27551328500027f03d7d0f7284a40208220fc303089cf11af040142372236d0832875a0ffc05850ddf07ec8200a1041110c8419051f0118446bc31591ffc0bb70b0521bc50de48de746a381a940d500d5b06b5836681aee0d8f03848353c202621e6143b811f90b180b1a07ef215a059f411e450e28a2e04cba14d9134c12fa1ffc097b022222b3c0ad00bef03fb01e001f0e07d403f703ef91f96a85d457d02c1c0b04076a47eb222a82374100518ac8ffe142381da9509e04a9420501064110ca7f9429701488509831de080284a4022a147b8200a12a5083204855299046e850328438eeb01090f85498743154151814fe5f3611542c3a117c72722c1486f043792379d0d4406a50354036b81aee0d4f029b228acecfc27184fe685f805f785829176c06f04378a1bc91bce86a206a381a940d50050006b7035fc1b0c06c906d3036b81ab60d6b06cd035dc1b1e0d4f029b29100501a8a2e023f21005087008760208212f8128c265a08028ffe028ca25ec11dc090613fc81da9500084b80254a26b80814221a08028ffe025ca1080110c84ae13af0f6f8200a235d107e088644d7212b8230c14013f8c1298b75410051ffc0c3613ce81da910ae27b61347a9f780a6c8dae436c2993d0d4406a5025301a840d8826f40821040142d129f4412ee897642df012984fa686a206d3037e938ec10050d425baa080285a246c32361d0d8886c543510351c0d4a0d4e0350835680d540da7037f01ae40a3288ee04830235d107e041044432129817ce041a45bd8bf693ab010054e6e0536451709e911b0c86c54351035380d4206ba035c8373808fc8916046ba648c46dc10050b44897744bb29ced128c10234d3d05a247ff09dfd108c2440421501a851a9e86a20354036181b4c0dae06fd0379c0a6ca78153c182da90be00bf64264012e920460f6f5399273384a3817a1353c146511fc91761ffc275453ab09d781edea77513b6814d91b5c97f90db10be70257025d91b0c86a2036301b3012f626ba0802a75c04bba25d9094c04b0020821a851a8c86a206a3836981ab6051944770886939901091399c361d1a8e0da7028ca23f808489176128e05e84d67040142d129a3d4e6e0536451709d0d0be00b6a43782379d0d4406a806c30353c12ee981012ed0401539d825dd1b0c86a2035081ae83b3a11fa4d2684c80351037e85fb436b90db0a64f435126979312a45d831521965196e865206550346c0d380d374c2d040142d129c510d440d8606d3036b81bf4097744bb214d9094c05be028ca2fd911dc0be7021001041110c8d4646a38d5b8200a16890d420d5a06cd81b4409c226f34253016f80820a6f805fb29c100a6ca6f60db126f946c3a1b151a8e0d4e06d381ae40a3288ee047f02419361c9bd0200c10050dfc86a50362010804bb410050b4285a247ff0993c12ee853646c3a1b110d8a8d470352835380d540da7037f01ae40a3288ee047f0241810d626c305fb22dec083404104210010e4107e09ee07a3a235c1ede84d803b5213f0146c26b405ab22e1c0b8a0b8602682336d194e0cea022e04f18200a168518ac8ffe05f383238110c8420041f813e811ae0f6f43b5213f02d06842448f7097746c32361d0d8886a206a381a940d8c06ca037f269f85f3812f84cb491010d4286a4435101a940d920dfa06c7897844cb42f9c0be0042005b52259d0de28d470d8506a504a301b104cc825da0990094605fb29990e87410050b44a65e13330910012ee8976533da1a881ab406f0070d0999116d4840a02f802e7812be0c97448d88868200a168915560d7f06d3036b80df00dfa0254a14d917ae040a028ca2fd911dc0be702f80221916d48d5b46a386f182d122aad322410050b4486a103780104109642daa0b448aab06c32361d0d8886a206a381a940de006f9037f263d8515012884c9e14da303410061b5c86d8435101a940d4206c412200977858f821a814fe157214ae263a0d428d4f435101aa00df00dfa06f382f5c16d485f017ed0d1b468f21948194e06680667810d0131c84c6426c097a826d024ec4b743ff81eb689fe4c3f1bcf0b4308de42130989408ec88b64885091f2fa7046e446da22a808ac25cb08fd0ffe12e08f5b8677219e50ca40654068d81a701a6c261318cf04da049d096e82d0a32680c428622461515dc82d0a1ff81ffc051a029103d1d09b20956025b2331d0ca40cce0336019b819ce0d2e025e026fc099c89df42e30bde89018283c0888998d085701ac508fc86a5022a01ae02374892d14dc1111105e13260ba02daa0d4a35de18ac8a46064b011f93f142cfe1b2c06d804cba977c29b42fd917ce12fa0a4412fa0de407060a770628825404ca862b21a850d4886a20352835ec0e12048545938c778364a1b290d440d470350835bd2e5411782084480c237410050950882f020c846e826c8255825b4127814fe105a1ffc24b203b52249c4b6a96aa49510c9a0607062285532154914fc0a8e16ad25314477023f84b5490134707a1c250d4406a503520480c819490d14972257909bd0168918ac8ffe02fe22fdd0bc805ba07df22da90b8424e8079ba28b80bd225894901a10a411ac06a1435221a880d4a0d7f0364836b80df00d8f03848930c29b4100508888d5f435821a881a8e06a1036301b000d940411020821005081404390254165892a3047712bb43598dfa4168918ac8ffe02222357d0d6086b143510351c0d4a0e0f036501c300dcc2560079ba77250b4485ca02fb02da90b7891860b44862a462b2144809b4049c1252a331d0cc88652065301a700cd2043404c7217900bcc0bfa4633a53b80b94064405b5231dd46dc253230610c564901a235808d206a1435221a880d4a0d7b06d7037281bf4070503848667c46dc05364325031dd090a8b27161d0ffe1277292fd2406884e021481a851a8c86a443532353d1f7c86a206a381a941a9c06a80364836981bf406c20369037dc1aee0d8f0384836781bce047e4809813844a120f375252a199910ee0caa07e5a19e815947c2a0b448ffe0dfb821dc097c0fcb5280293e90b94259a0b448c564cc402fe93d1c05e93b8d05a2462b23ff80b940b6a45f5a7e903d1c8c8e032503dbd0a6027be49cc92fe14ce101350f1a38590d5035ea09b4049c48d905a247ff0480d0d428d46435221a991a9e8fbe43510351c0d4a0d4e0354037e80da40d770384836781bce047e4809813840bf88bf742dd02da90b980b96043b8245812340fcb44fb07e907b7c8ddc63bc383c202611dc0bf9106d035d0383c43c6901302829e6a83782379d0d4406a806af8353c9ba41848633c928d1134091f046521965196c8652032a0346c1996927e1ffc05640f850fbe826d012704b74920048f6927e0d4a06a4082105a15249a24f812dc852c0527818200c44869a4653019c4089c139a491e2d5a123c08b708c90b8f0c43049e0227025b912d68a570527812b011948659432d21948194c066e0338813804e3c331d19968652032a0113922b4346d1a3c865206538196419761017448f01138465410082004136412ae12da0b72869a4653069184b721685198e86644329032981a36069105ab2182014fc16e6145c133218ac9de705f38c778227029fc154c8cee433ca19480ca8065c065b0405d123c232a0ad415d20c548512026d0127012dc8cc7433221948194c066e034e019c409c00c67460704e4848f0464865306718200a213c085410420d4286a446a7a1a880d4a06a8038281c241bce667e080285a247ff030d847ee8b1b04838121026f4241202222357d0d6086b143510351c0d4a0d6a0370836dc0dc80701035c03ef908dc846c428287f181fac8b270230a1028420c056a420f0c5647ff0215c08521203479323ef90d4286a4435321a880d4a0d4e06bd835fc0d920dae037c0363c0e120dc611aa814d946ee0c77459387f187eb43ff8478c86a2035081bc01c1e12030dfc83c9923b80ffe07df266710c548ffe029808f590c881676445503f590b0406090f402163818cea0ce024f010940d38896e4329014b0e0f4315918ee863c0b3b23ff811540fd64222216080c1206b050670351c3c1c070c0f9a0f3786af835ec1afe06c906d7036d81b8e06f806fd0385c088888de4315231591ffc0846042b810a424068f2647df284180d4886a646a7a1a941a9c06a806c781c241b8c0de711b708d540a6ca377028d031dd0c781f34079ba144809b4049c04b72331d0cc88cca4665a1948194c0ca7032a019700cdc0ce7068d81a700ce20676069b0405d18ce864c052da243846f804e004e3a1391112e0604030482bac7eb41685184e04f1461f212b0b36c168918ac8aab031a019280a4405fc45fba12f8f7ac10010c548c5647ff014440a300a2e063ba3cdd0c8804da024e025b9198e86644329032980d38066903388319d181c05e602732209c4c7414c0142c046802eb012151ffc0b1b0fe303f59164e056a421b05a1431528c9445f28bbe02f001d601f1c07f1112588a6d10ae084e0901a3efd0d428d46435221a881a8e06a506bd837681bf40dba0370035dc0dbc0709059fa168120ba0b2b1151a2c6c0b24086b3c0b0c5642e888c5111f60a1e050f83a5c1f1e0478112588c6110ae1e951e351d2d425a085090a0a7a7e18aca1de062b28bf84496229b442b8480d0d4286a4435101a941bb40dfa06bb82cfd0b40929602fe28a8d0c9208ee2401220b44e3085e90bac3a7e42ac315a0802a2941169211200892044a023e023e80eb2040c023d01d210a0a08da46b721ae10d4406a506ad01b441c1e06d8037701bf8167e85a0516c8315909f0853646478321863bc3159192c0a3e063ba22190c820ac617ef0c56512588a7845928a1e050f83d990a0a84ee117e10424536885704270480d0d428d46435221a881a8e06a506bd836b81b9e0dda06fd0356c1b7406e006bb81b780e120b3f42d024a5820ba22a3447701648240092f6428283d9c1dce0f6a47b703dad0f6c8aff377d047e5110212380a6005053f8b0c5642c607f302d046fe4452c9fcc10e4a1415110c88810a0a79f2080085a14277089b914de0538029c83a6c1ef407d203eb08729108c084e0901a3e690d428d46435221a881a8e06a506bd837681bf40dba0370035dc0dbc0709059fa168120ba0b2b058d81f39159411e6206721e711058892c1dcc0f5a03d603d781e9e21ca442b82138240687aa4350a35190d4886a206a381a941af60dda06fd036e80dc00d77036f01c24167e85a0482e886ad0b240f5742c1014f8ed1c315915560a0f0fe602cfd0b408b1a111a211e018dc21e646d7236bd0db086a206a381a940d4206e8035c0480c165488ae08dd0c56511027f3014560b3f42d022c98444292034350a1a910d4406a506d7037e80e120536494b0325863bc5b3cc3bc8324167e85a0510d0480c215c878e18ac86a1435221a880d4a0dae06fd035dc0e121296023f21664091c0c77464305368200a3159089004490225011f011f40759023d03a39141e08da46b7235bd0d7086a206a381a940dd20e0f036801be40db006ee037f02cfd0b40a1ea063ba3258165e053645151bc7862b2321818fe13b2138c878618ac8a1e050f85368dfc8663423f43159186c21d542c602c681d5405a046ed21a880d421203286f083f0821040042d0a86a5092c092e03a103bac1df60f0603c3087203b4a88ee2cd1062a44230215c2406876e43bca1a850d48896b435101a94198e8ccb46ed035dc0e120652032a02cfd0b40869c069b086ad11dc0592090021df10c8805823c1f0c56491420c490ad085e843468f8f078d2215ce96c861511dc1fcc02d0216482cd0885704270480d0f28079103c823c790d428d464352216080a7c06a206a381a941af60dfa06dd01b801aee06de038485aa820ba770a18aca0c9059fa16813b4a88570901a83110f2806a442c8a1438200a112008f807590206023bc08f4074442848215c23b8046e46b7235bd0d7086b943510351c0d4a0d4e06ad01bc01c1e0da7036c01b142c1419880dc6014d912ec84d4110d04b4105a885041d3e853a1adc86b8435101a941c1e06ee037f047ac59fc31591efc20c9059fa16810fc020cd42c887695240686a443529087880d0536862b284e1143c0a1f074b87f140a6c8dae4fe506d9862b283dd424e20c9059fa16810b221da54901a1a850d4886a20352837e81aee0709094b107c8200a168918ac8448044b01d500eb20eba040b084050b22210d43510383c18eea10e059fa376d1bbc8d4706a7036dc0dc8070106ff21088212a10382d1236d81b8e0dfa038008418406015d20b448aab0a310544859787cd83a8c1689155605a046eda351c1b6e06e40573a2b9916fc151208028c565066a11200892075403ac83ae81d4c860902c1014f83d008b1b02c7016811bb48ddb4377237790d440d470352835380de00e0f070d01c300d700dfe046d229780a6020ce0f0701d153e680c77500d22cbc37d81d46404418aa419620c9167f20c502d0237690d4406a109019e618ed2a31591556084604270480d0d4286a4435101a941b9e0d770595211f9190c048e3f1308ee0477811e03f980b3f42d022cac163604840593016483fb2a08944270480d0d428d46435221a881a8e06a506bd837e81b7406e006bb81b780e121296082e82bfc3e562092104527a007ed4237908e407ea43f2214f815940546233f06a524012084062b281bd23b80c96094b10b2842302138240686a146a321a910d440d470352835ec1bf40dba0370035dc0dbc0709094b0417415fe1e800fd20fc787ff859a01cb40e6b039c81cf01cf6070e102122cac40922060458d816483f8c1ce20c548c5647ff816811bb48ddb46ef21a881a8e0d4e03780383c0d7c070c06ff031dd0c781f340398a80c40e70860902c1202387ff82cbc1cde8aff061585ac80a8c7a1a1ffe0b3f46ed2376d1bbc86a206a3835380de00e0f070d01af80e180dfe101781ce10b2408aa090b1e90183d062a462b23ffc0c1205820f4022c6c0b1c201a063ba7cd00e629e0e4663a332d0ca40654034e034d818ce864c0c4505a142d1218a90c880c67434e234ed0ca40ca7034c834780c40861106150325d16ac85f005b58b6a846f216850b449fd9457d02358119e0585071f03a781f7607e207e301f801f748c2b0e3606fd10c120620423b2357d1acc8699434d228dc117406a2035401948194c06f006ff8339c1a3606910278a2558095807a045ab22dac127c054205b5216e50be441ea1ffe0e6e4fe603eec0b408b1b02c907f341f7486090ec98512cf3ec15f87dd437691bbc86a206a701a840d644dd20b047a020ffc0ffe07ff87a7d108c08d6023407e8c1ff4078403e401f241f5e0fe603fd03fbd1cf48f2a43dca3d7d240687e14350a1a910bac06a20352837681aee0b3f423f216603e6c3f3e15947c460b448c5647ff03ffc15561f8c4300830180b580c6a03fca1cf9085212034350a1a881b6c0dc706e7837680a8805a042ba0b2a8200a20e8fc4c48106ed43ff83de484290901a1a851a8c86a443510351c0d4a0d7b06bf81b241bb406f806fd036e80dc006ea06bb81b780e1212960fb703c991e341076167f0c5647ff07d5c1dcc07a807a701eb00f5c07b003d523d6d1e9e07a642eb02cfd20ba047e47ab2166415940c77457f818f0f84c3ff83e5a07f6072383aac0f000f8703e201fb81ede8fbe423f21758090c08de47ff021ac37ee0f47426c82558146c04b64663a19480cb80cce0336011d9133684bc44bf021a8dcf42b2815fe7c460b4485e90643a2fdd17f48b7602e50b6a8f910b3f82a317fa820022379088c088f047381d4915f61d9303048ada862b241d90a2008f60637031bcf7dc144809b4049c04b72331d0cc886520653033380cd2097a130f1f09464d030380c448d36432a019e414fe2a9a0b42862a4eeca309c18540c67434e234ed0ca40ca7067703478154c8a7e16ad05a2455581669158c05fc45fba16e817ae84a80993040142d1231591ffc0fff072d01cd01cd40739073b239dc0e780e7b038701cc11cce8e664737217583d4286a2035081ae80d8c06f00707838680820847e4417812183d520b3f46eda377910d60d4706a701b281bfc1ebf443f07b0018ee8be7064ba17f117ee8b9602dd0b6a831e1eaa87ff812f80e6484c9026c82558146c0731425b2144809380cc7433221948194c065c0336019a420e484d044351b8d87ff9ea587ff841fd0b30063c0737a30ac15fe0aca3bb30d560208885a87ff879f1142e0eeb07bd03e181f1c0e6a478d27a450bac3dfa1a8c8d470375059a8f450f7e85bd02dd85fd416890bd00bfa42de04ca857f85aa83b981e830f810af74f2ea22e8ef1c10050822043a37410609029f0764c114c15ba18ac87fe07ff02aac3cd48ff6463583fb9252c8dfb46ff241e41a8e0d4e037403778167e942d167d0fff0f2523c381f2c07da07f503fdc0e7c9e520f2d0dda435101ae83bc011fa2d64057842b4a1a091a0e8652065381a641a760620460714d187e321758215c047e443b81fa515fe16aa3b990ffe07ff876941cbc0734073581ce41cec8e77038701cc11ccc8e6e42eb1e3b8246047e8f05831591ffe0aff0b5506ef43b980e6f4f11011f90d748d7a435101aa01ace0d6e06ed0385808d88b3f42d022cbc18ee85910208845987ff812180b300b3f46ed21bb90d4406a5035c011b1386884560ef18738856502bfc14fe04250b550aa6848b047e8e0a8c67826d01270084a25ba08028916023f235d91a8e0d6b28c105a1431522efc0bc20fd743f3214f81594055848ec856082d0a18a90bfc0bfe030003ced1fb48512024e0160809c89a6b0c4108de424f0777d084a086704b5a11d93782331e0b4485fc45fd217c8ae1c18240a7c76720b2231de123650de093c0a7f0212825ad3b70105a194c195a3bac0a7f02128aa68315233b90cf28652032a01a701a6c0c6743260621843b847e853f998a835286f282fe22fe90bd205e8063ba17c05b541a886ed4329833a4662878fc29fc084a198a0ed1a1e85093c04d9020b225b93460195a206486a203509d9e82c8907f846f218a90a18078c43d923d3918560609031021a69114c049e0653019c4273440c90d4476860f501bec1ead06a1035d011f90802843838170400446f271b03b261d94023b21118111e2b6e163c74e60d0a86864329032980d38069a38cd05a14315272483a5a1d2242e8817500ba41d6d44fb81414141e0509078ba3c591e56078c03c883c6c1e4e079046158182416ac8d1b468f21948194e0699069d830fd0c9860ee1ffe1d2047ff86da4eb441a88350c16851ffe191f072d01cd01cd60739073b839ec0e1c073845ab214f81a368d1e43290329c0cf80685065d8100511bc8fff0e85839bd15941d3742430246c12340476458f070750d4406a10e9c83999393804104210025d910ce06c442ae21a940bc806fe17f506090229056e8200a11f90d748d7643510351c1b0c0d5b04bb21080220431591ffe0a1e050f81f301cd48f1a4284814d91b5c98890db10fff0e8f8111039843ffc0a121b6907ff86fe41cb40734073581ce41cee070e039c214f839d616aa0cc50742c737c1bf9229c25da14b4188639f486a206d70373c1bb40dfa0e7e011f91aee8d7a435281aa00de40e160b051b8c848d01660e0d41ae80de00e0f023f25828123405980dc6237ed1bfc8d4706a701ba00db20dde38350fff02950293809fc05000733a39993938737a0d748d77435101a941b0c734e399c9c344351036181b5c0dcf06ed0734008fc8d77435281a900de4160a2fe90a3f048d9c1a8200a23791ffe0e6f4cc5233b919de8652065301970197c1caa4210072e10d4406ba023f2121808ec8b1e043381144241435b81b0c0dae046ba12e512ec84e90b05214d90de2891a051f0351c1ab6110a080284104350a35191a9e86a206a381aa01b0c0d5b06f3811052c1404ae12ed08ab02520235d1adc86b94351035380de006c50b050977825a017580a040fff0e45a14f808881ce21ffe0444039a039a81cd60739073b839ec0e7c19f4439c25aa80822042502a8a1520386886a206b3835b838dc1bbd45078235d38ca88970515070cd08681cc60a0a1c4f37f1065c432f2194819540699034f07054a68c100518ac8aab0e1a21a881b5c0dcf06ed014d91234047e46bb235dd1a8e06a506d501a900820843e0523a18d0165e63fe18ac8fff0e1a21a881adc06c906d70235d112e1c33421a01cc514540536451f828f80a40047e435e235e91a9c06a8036403858097c0c7742f489978e0c840182d0a70a50d32869a4329032981a36065605ab224fc20b416850c5494cb0e0a8319d36ea0d3b420b2329c127e0d1e16ad06990c450dae06e783768330814da0d4206ba0208221ec23f432680c0c188a0c121c0e03112326836ea6de20d348ca6032b1b788208841087cb01f681fd40ff70b55066280fd2887726dd0ac60bf9040042d0a14e81ece856c461581a192cdc18820a12647e08b2235e08028876021c944a8477011e036de89f702828283c0a120444377b16aa331508de42d0a3ff81e560e2a074381e300f22076e078d83c9c1e4c8f1f42c281e411e3c8aca02a3014f837a00476432e232ed0ca40ca7067703478a41c2cb8b4745a0916ac8cee43290d1b8653832ec23b43ff80b0a3efa0b448c564555816690c68064927d506520cb906664655067a8b55198b87ff03ffc1cbc0734073581ce41cec8e770733a39990e608585039c239b90a7c060902eb030ac2d540620434d232980cac0686021286de1114c0aa64557056e8208241b4350c3ff81e6e8f4747b7a144809b4049c051b0255812d48cc7433221948194c066c03348134123bc263a0b448c5645fd217f10be20be62b8905a14315217881fae87b843ce21e910c120c2b04ab01368146c062048a0099b821281278114c105a195686564329032980d38069a29a30fff0cd1216140b0c06510db42111039f410050b448fff05558685108880e5a072f01cd01cd60e6e439c839dc1cf60738429f06c9c334c86a20350835681b3606d1036a01b701b760dbf07030383c1c340aaa0da0a2f98158e8421043fa15310a4405ce192f0401462b231dd0a300b26059f21bb91bbe86a5035401ae00db408d7429b2229c08a80410427086cb408422b1e080285f402f88291d0c32042009f30401462b23ffc166c0b2f0d75a1bc10de286f246f32379d0d440d470352835380d500d6e06bf836180d920dae06fd01b481b540e0706c781c241b3c0d4f046ba31dd112e08a704830115028d684104733213840c12050005631af782a4018500b92862046932194834cc16891ffe05fc45fba17440b7405e9025486bb00e609771097304b4345f05a2462b23ffc34ac1acd0398217580a041ad243510383c18ee85180d60014d90db086a5035c0235d158c05fc45fba16e8354485c216d50d6e06d70235d120c1ac028d705a2462b2582817f485fc42f882da9179e05be063ba25dd1c1e86a21b0d040142d1231591ffe073042eb0140835281a9d063ba6aa50be20b6a45e782fe916ec0c87470ba1c310d440d470350835bcd4b416890bf88bf742dd02da90b841a6647ff8225c08a80e6643049a748200a383d0e1286a20352835b80d4808d7445384108200a168918ac8fff05558102834d486a206b7035fc0d9206f8046ba225c08a80e66430482b180bf88bf742dd02da9095005c2021f069d018ee8bd74385213251a9c06c8097d0fff031e017a40e628512024e05edc09cc94d14b37067186cd81b440da81a62046ba35bd1a8e06be090b05a2422a01384158c05fc45fba16e816d485cc05cb013e4087c291e08028c5647ff837e91bf686fe46ff21a881a8e06a506a701a840d8c0d9b036881b501c0c0e0f036001b280d7006c4036c831dd11ae8518044b8229c08a8146b42082399909c2060902800685c0e6085d6345f0ca60cc9043e0200a16891ffe04be0523a13b8084004f94308818650c408b57034ca1a69095006520653013240cdc06710398a13800a24272a2c1409764bfa1770862b2680c33ee8dfa437f237f90d4406a506a701ba40d7006d906ef0235d120e146b4b758b3e862b21bc10de286a206a3835b81b5c19a643750235d0b348c9628d719d44cf4811101ffe0e5e039a039ac1cdc8739073b839ec0e708e6f4cb68730862b258280bf8864902cd21ba50dd486ec43510351c0d500d6e06c3036b81a8c06d6046ba25d92fe8146b44d50a47862b23ffc08880e5e039a039ac1cdc8739073b839ec0e708e6f4565015180a7c15ec0398258280bf899a6435101a840da819b4046ba1ae10d4a06d8037702cf9240084842b710c56448382cf90ddc8ddf435281aa00d8806da04bb25fd028d689aa03250a4786b70376811ae8907167d0ffe07ff8111073b453b817f495ff0bf910ae023f260e90888998e0200a357d0d6286a2035281a840d7004104453846e841f8401847702458cbfc14f815940546153d05a2462b22fe9325417f218ac8aab059fa645459f4321859541ff81ffc196a07fd01e100f900faf07f301fe81fde8f2a443b83f3d30748afa02c281fb10fc28546029f02b28af6431591556194c4328840c930748585035106420cb04353836cc246c10ee0444435821ac91acc8d4706a701aa00dd00dde06ff994d86b7a1ae11a8e06a5037401bb80dfc12a8167d0ffe07f7041b4080285a2462b21a840de00e0f0809811110d6086b14359235991a8e06a506a701aa01b4e06b8037301b641bfe08d7446da649417f485fc421c024680820853644558190818ee851942f8017a05b5453b808028b0e422b181a863ba17a4643c1ff81ffc04b40c6a2121811dc191631790d5f4c26988b848b19148643142d862b22aac206486a203780383c2026183a457d0161431fa98fe463584a591bf68dfe483c8351c1a9c06e806ef02ca859f45828ba3418a90ffc0ffa039401d680f0807c807d783f980ff40ff603f621f8510ee1746429f03f3d0ba20546056506031153c85960677233bd0cf296aa4329032980ca80a56032e01a700d0c0d360925a319d163c060602b6215d830f44770316c106e0c5f241b4c674161422cc1ff81c1e10130c1d22be83180078407d783f981fec07e14bbf0623d0a8c3f3e252c177e307307fe07ff03fb81fde903243510383c202662320ffc0ffe08580404c315e0fee0c460fef83ff062440f080faf07f303fd8215c047e42222357d0d6286b2435101a941a9c0d6a035c01b101bbc18774bc1210050ffc0afa03f0a623d0a8c0fcf441f85eb8230c1944252c623230d898854328811111abe86b1435101a940de006c4301f07fe03fd042b808fc90b00809840c90d440d6a022221ac91a9c06d906ef187582372241c2d04100530188b2b059f21210164c10b2429b21480a3041ff823b8177e0b78841b830720ffa039401d680f9007fa07afa3f3d1594185542e8860e90ffc058503f6214000a7c16aa153d07fe085705ba408fc87b9447f013f0309860ea26da404e0c5487fe02c281fb130188c2b030481658165c124b432e219790ca40caa034c81a78187e8c9a18cf16cf11b706510b0505ba42d3e0bfa42fe240c90d440e0f2b6f0b76190f0c564453811b90b0a182402fe257090c920b36063ba1460b3b4168918ac94ba459b059d90a300c774597819243032595a087010420b742fde117e04b009f304014555825d912ee8bfa45eba2518b754582812ec903112ef07fe07ff03fe81ff60728039481d681d6c078503e401f240fb00fe607f383fd81fde8f2a453f97ec8b550552835101a940d4206f00362010050b44897644bba12c409600b6a4253041082d0a1ff82f96076c450305f350ba805d205ab2346d0d1c8d1e468fa1948194c0ca7032a019640d100cbb034205f482496891f021201130465422dc123c05794463222782b4c5aa8084815460ffc05090bb7a2b281f9e88770bbf211682ecc07b94b74a22fc2f704dba184c06140633a2d591a768ca71a3d106d2f5d05a1434e234ed0ca40ca703480347816ac8bcb0b73040142d122aac0d420d9b0368836ec1b7e06f0020821111155408a7035821ac51a8e06a5035501af80d7006c4023725e4c0972978e42de02e585b541689097005cc020d22ddc5b541689097285bc025202da909c205ca05cb827bd158e852e059b04858200a5ba412ec842208c304444200a357d0d6286a2035281a840d7406b8023f2235d114e043a082104b004af0a4783ff052282e5e8486047705d9108b408be03dca13f818565b5a2e8c85d1054f233b919de96aa43290329814ac0a4e032e0346c0d380d3f0925a16850c5487fe0435821dc10ec0fcf43d2a158517b605ee05ab2319d163e06052de5106d0200a16890d4206f0022221ac10d628d47035281ad00d7006c4046da235d12ee897642c281064082084594259012945b5416850ffc170f42e8817500ba416e905ab21ee51a368d1e468fa13f8185606520653819502d980af742bc21a1419760684022d022e80ad296f10925a3d7d08a00b1e0304856e82d0a18a90ffc0a9e4677233bd2d548652065302958149c050003410343c1a36069c069f83d7d2de2845a057ba15e5184c0614030e015a518ce8b5642c702f2831f440c90d4406ba023f21150b68414d9192c166a084010422daa840142d1222fc206486a2035081bc0082084444358a1a940d88097744bb2129809622daa0e1210130a6d16cc15ef106d035d05af508fc88a7046ba11110d7086a50d6305a1434425ac9194c05d402e901a385ab41ff82d8289bb04df0f2a83ff03ffc1cf484de0e6104014350810410960567e2d540a7f153d0c5642fe219240b34906d0dd30d0f434421948194c0699069d05345193418860b42862a4677219e50ca40654068d81a701a6c14d1431615e0862b22fe90bf8864902cd243d80dd286ec463ba1a880d50064206d701b580a6c84d6148f046a2ced05a14b4083cac1e2e87904615822e80a7c0af74687a521c344417485ab4109454fc175814fe05a14315257b1153c85fe05ff019e50c4086541a6d044446afa1ac10d440d47035d01af8090a11fa194c1a6a0c102d5a0ab88a9e467d23298677c111108028d5f4358a1ac90d4406a506a7035a80d7406b806ef011f90b4089070a30046c825f04c982222315915560d5f435821ac90d440d4706a701ae80dd206f9036c811f90b34863403248325817ee853645170bd78200a3ff8297c1618453703bbc1f548fae07db0206c1f368aca02a3058bd0a12078e457f95ec86ed2481023f43159206486a206b501ae81c1e047e422221ac50d6486a506a701ae00db20dde059f2241c164c0484046ba31dd0a6c852008c30ffe0afe81fd80ff0078003c081f501f7c8aca02a302bfc2bd8148a0b038f2682d121760176c2daa0b44886b02b0a17b017ee85fc42dd017608d54168928f4315a080285a24ae9a24ac0930049903bc03c1c1e1e077a4565015182bb60aff0af603b792a9812e60b4285d6028102a7919dc86794329019501a36069c069b05345193406214311218500c0a2d5a0a0a050903ba23b7911740aff02eb030aca404545817f485fc42f2040c90bd806a2035d01b840de00e0f023f215a82a4a154a2b530c7745e78b6a862b211110d648d4e036c83778167c8b260242031dd0c9414da0b448c564284855390b7c103105b5225d90be006c4463ba1a940c8206ee167d156b456502bfc2b1885d60acf23c9d0a12154e4818855304bb4406418ac86d906ef02cf9164c0484063ba2f9c0c940536428481db81e360f2b03c525228086c1586080088de42d0a18a9153c8cee4677a19e50ca40ca6032a033f80d040d0f034e034fc1a6c056142af2243c0a720aa7057ba15e517fc0c2602b4a319d0b1c0606064d01889149c18fa0b448c5647cd01de41f7e07e207dd2552c16d48bcf02df017a02a748c7743cca185017ce07a0421b028e809b0154e078f22e9812ae05c942682349d194e336e0a1209774a2706c48a9e8c568200216850b448c56429c015180a94077907df81f881f74953a05b5217c018ee864127d905a143152315916d60bcf02f402d5918ee8799468da34790c8806520653834f81a760c6742c701818193405140c7d05a2462b251190b0a0592045502dec167e8b6a46eda17c01a8e0c774372031f8573c17442870106e0200216850b4494ee0a5da53b513ee05050507814240a70054602a501de41f7e07e207dd23da91e3c87aa42bf030ac0c120620434ca1a690ca40ca6068d81a4416ac893f05b5816e516d485e402e50bf78a3685a28a5da27dc0a0a0a0f0a64a2b2815fe0a9e4677219e50ca40654034e034d8088886b246a703778167c8b1b08f322a9c29a28c9a0310a1889185606060f6d05a143152532c18ce85fe05ff0620832603098310c3ee91ed487aa42bf01824185608ba031022bdd0d3286521a1f040042d0a29bca2fc1111080285a2462b22aac1abe86b04358a1ac90d440d470352835381ad406ba03630366c1c1e06c0036501b400df20701035c01b641bbc047e459f21210120e0b26029b2235d18ee864a02910148017ee84be0230a13880b74040a05b522f5d0c1c05d80264a13b02544168519fc8cff43290329819dc068e054f217480ba82d5a15ee8a9e48598d0f863f02de85ebc51b8208451d016d48b9a02f80313918fc31de0b448c5645bd02f3c189c8c8e18ef083f11af05da05d78b6a82350241829b444fc33441005107e04614208235ad1a8e351a16f60b7717f5083f08c30ffe053d8515c28a487814a2303be90a7c1dea1ffc0faa47cda14f828701f421ffc143942a3051307df41a940d621112288c05411f75047e4208235dd0d4a1a920b0a0b3f46ed2376d0d440d47035d01b840dc8047e42b5022a80b242b9a284850da0b0a13eb167f1426462b240c90d4406ba0707811f918ee8b2627d90585165506f0437921a880d4a0dda09000b3e87ff029fc7df416891ffc13e709f601fd80ff0078002a08500017ee85fc42dd03ef914fc0aff0836816850b448ffe03780386816d485c205cb02d59192e868e468fa1480194c065407b7a1a200d080c2b02b4857887ff017b017ce0f47421b041a119fe868046530329c1a0c068e0344815a427e08aff1f7d05a142bc218500a842d5a167c90191bbd0bf742fe216e85ebc41b418ac8ffe035d01bc01c34047e42420241c088886b1435921a941a9c06b8036c83778275a07f603fc01e001f7c8aca053f02bfc278885ec032502f9c0a6c8f474282810d81ede933b0ac305a142d123ff817ee85fc42dd02da90b8405d805cb02d591e4c8c974347214080a340a5e029001488194c08d747b7a4d247a3c2cfd0b240afa09c204e341f74877907df81f880a8005a142d122fdd0bf885ba05b5217080bb00b9605ab23c79192e868e42810146814bc052002910329811ae8f6a49a487a0862b217b00c940be7029b21e810a0a0436099e0f6a829f029f81df407d003be03f681fae0b2e02a304dcd1bf48dff435101aa00d420d6609018444899b0406826d810b24593042b823f41a88707c16850b449032435101ae80de00e1a023f21210120e04444358a1a940d70134505fba17f10b740b6a42e101760172c0b5643c82325d0d1c8502028d029780a40052206530235d0f6c87a2433a011681856095609e30c5642f60192817ce053643d121414086c07b64834230ac11740680457ba329c344c2138240686a146a321a910d440d470352836b81b9e0d5b06fb81c2498342379206c103f08210416020e49075088284420249689be094904a68263291d708ea8b3f881e22b2825dc884e0901a1a851a8c86a443510351c0d4a0dae06e7837e81ab60df7038484c191656491e0b448c56459f22cfd0b0a08d6097b031dd24008641064302fe917ee853642e5014845f5c3159155606340595223b809080536429108868200223790b44862a462b24a5d0b140b2b023b22cf9167e8a1a028703ba816360afa02c281f050a8c11dc02222357d0d6086b243510351c1a9c06f0070781ba00db212a845930121018ee9259054f233b919de865206530346c19f40686095a2179020d88558455d84ad40bf885ba05b52170820c08c0f0413856e89318c5682d12315917f48bf742e5017b00c940be705b5214d91e7c8bb624bd05a2462b22aac16548634032082fe917ee85ca253d04d8133f06ba06fb011f910ec2fae11bc87c603f8047682a3128f82d123159178c0bc717ef08de471b0391823b423790c548c5645558491c167c8b3f458d82be80b0a11dc08cf811d91434050e077501f0524a485e40320840c90d4406f00927a11110d6086b246a3835380dd006d905952121024b20a9e4677233bd0ca40ca6068d81a4424b805fc42f60192817ce0536479f21424229a84d90f1905a242dd046a05b5431590ba205d602fe21e310c9405090a6d0bfa48d12174485ac31590de00e0f08c40c77846f21ff80f900fe608ed08de462b2482808ec8e3607750151823ba88460901a1a851a8c86a446a7a1a881a8e06a50354036b80df00dfa0375035dc0e120de70913a2be815f605a043e0a16480b2241f2153e8cee4677a1948194c0d1b0348843cd0b448c56455581924192c063402cc817f117ee847e42e8816e80bc80b6a45eba28b80a6c91a8046b01f050b24168211bc862a42c482c5c1c8c054623fb06a20d7504014427010a4208431591aee0709209b0401462b24775108c084e0214810410d4286a4435101a941bf4070908f302a7d20668afa02e88168117f485fc43208192463bc33b919de86520653033f819f4055e42ac217b083d4473d1bfe86a806b30444867f2194833e4237923a08585081e214f80f8207ea08ed10ac0b4108de488522be80b0a103c456501518233e0476477501f0523708652067702a790ba205d202ea017f120c091a143472329867fc168919fc0d1b08d121790234205fc42e8816e8153c8cef465301a442350106e16d50c960a6d05c202ec041990f188c0f049f85b985fba17b010d6158611bc862a42c482c58162e119702ac2179088e410010cf88cfa4329032980cb00cfe0687833bc157c857942bc22a7d106c0c2b117708de42d1218a9224604764286028680a1c0eea03e0a44f90bc80bcf02f482da91e5c85c208b4017f10ba205d8054f21e3119dc8cef426d01948194c0d1b0334841991276261e0bd805f602f903cf909b0114d08ac219481a36106642ea02a7908680cef42ae2329867d419a019dc0987454f224dc0bac044443c621ac512ee86a50d8909f702828283c0a1207b247a721e311856060902eb025580c4084ce434ca1948336410010b448fff05fd22fdd0ba205ec02e502a7916d48cee45b582ed80ca4078c4657833f81a1e0d1b06930158520cc8614057ba1725106e095710dd08de431522c58162e0efb03f52446017f48bf742e8817b085b416890bc80bcf02ac22da90cf88cfb42e101948194e0d1b068704199181e15b20b408b1b220508de43bb03bf823b423790f780fa608ed103c446f23159159410ae086d011d90a8c10f2087b031dd164c41da0e108d4703750246c2cd431590c92059902fe211f90ba2090702c9011110f8286b1457d81a94153c86b80677211b908d886520282811681a1e07b246158af7846f218a918ac8b16058b81518217e0444485921ac50c920599035282fdd08fc86b802f20241c0b240558423621fa90cf8845a057d819481a1e15e618ac864102c882fe917ee87ea42e8817b015f6055e454f233f90ca433ba18ac8c7742222406c707c41b435d4151855f4237921300476471b01dd80f7807c60850840f10a7c10820f830401462b221380852103c4208214f80d48908a0f830401462b239181dfc0fa603f804215109c0429081e210410a7c06a443f521a940b22059206bb81c2483e440f10a7c07ea42c88164820da0c56435d0383c08fc859918ef05e417ef0dfa435101ae8123611fa11bc8e9603aa0476846f23ffc0e68073908ed06f043511032859f22c6c0ab88aca2079056142ab0562846f2168520c0047647ef81fd05ab416850f8a07ca16ad05a2482aa15310be20b970bf908de42c401f0823b42aac1554104b062b22cf9158e8be6043b831dd164c11fa18ac8b2f02cc031dd08fc851805930168108d2121611bc8f9607f50476846f2285c1f0c11da11bc8fbb03df0476846f23dfc0fc811da11bc8f7703e884768565055086af84448200a16890d4206f0081201041094c044445b523599173606a806ff85fc821004018200a1689096004b1020822da91a9e86a81bcf06a21abf06d946a701ac8222423791ffc0f8703f70476862b21ff81ffc100807f703fbd0ff207c407ef0326c193c31de18ac87fe03270327c0ca20ffb03e483f9c1fec31de

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20769 24864 == neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20769 24864 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [40, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 57, 27] (by decide)), ⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 44] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.conC 1 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 1 0 3 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 13 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 14 0 2 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 18 0 3 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 26 0 4 (by decide))⟩⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 2 (by decide))⟩⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 38 0 2 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩, ⟨(m.bitC 42 0 3 (by decide)), ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 45 0 3 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 49 0 2 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.bitC 0 1 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩, ⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩, ⟨(m.bitC 6 1 3 (by decide)), ⟨(m.bitC 6 1 4 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩, ⟨(m.bitC 10 1 2 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 13 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 2 (by decide))⟩⟩, ⟨(m.bitC 30 1 4 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 1 (by decide))⟩⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 46 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 4 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩, ⟨(m.bitC 51 1 1 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 51 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 4 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 22 0 41 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 26 0 (by decide)), ⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 26 0 28 0 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩, ⟨(m.pairC 32 0 56 1 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 121, 140, 143, 155, 193, 200, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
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
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b2 b32 b38 b43 b60 b70 b71 b77 b96 b100 b107
