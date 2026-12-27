import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))) (.fork (leaf 43433863667727) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 18143082831881))) (.fork (leaf 18143082815497) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128104984289445)))))) (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 65425170161715)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625468997))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 112713566560397)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 114912858267791)))) (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 123709085556937)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 48933972287513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 144476007398866557538582686)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 140204310323415))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8255332459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4358443) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4424125) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 98967723868206) (leaf 100067235512366)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37984780302) (leaf 38521847846)) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195))))) (.fork (.fork (.fork (leaf 42283655735) (leaf 5227125)) (.fork (leaf 5243511) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5390985) (.fork (leaf 5407371) (leaf 5472915))) (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 5554845)))))) (.fork (.fork (.fork (.fork (leaf 45639508545) (leaf 45773742657)) (.fork (leaf 46310679107) (.fork (leaf 46444913219) (leaf 5669547)))) (.fork (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 5817021))) (.fork (leaf 5833407) (.fork (leaf 48458424905) (leaf 48592659017))))) (.fork (.fork (.fork (leaf 49263829579) (leaf 5939787)) (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6431319) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcc99084b003a401d881df6078643c403c5f1fcc12051ffe64be445d0243c0e8c076103b823b981dd78fe61ffe64aa450f83b3c1dfc0f5703d601ec40f6487b403db03db8c76807ae6db901ee51a1404f10287016a2f40d9169c94e8e8fc86f0401424139285081c091f03a96119824123ffcc92c891b024703b580ee28774077702d3cc7de3b6ac92887d4c7f10fff3247a3dfd1f0c0f8bc7f30fff3232992290c5263f90fb10fff323903eb80fb20eaf07b303df81ffe04cc323e81f25143604f1c54b0fff02ac96dc8bb78850e323a174001e5484f0c8e709df320c62ffb20098fe8c8dc87b8c7f305a805a7991a00f9407cc0278e335adb901f78bde58f9e1ffe0c0f03e083edc1f5e89e6317fa16a0169e0fba45ff8f9682e5219711ffe6400321d217600bb205da0607819a00cd20eb703ba01f041f6e0faf44af02798c5fee442050d98dc41f2c843ac48163f7030003e59a56e59817092ad34d1a15137ac8708f0bc7f1643543c081e331fac100509048fff32152104412360ed603b8a3bb8c7de60b31db50fff320903eb80fb007d903ac03d981efc0f7f07ff82798c5fee41c4300e41a87ff99060c160843a0f9305592db902bfc27244b4544f3db3bb095190040b94865c71fca2ed80c520c5a062d8333c1f6c09e63201b6dc8c4ef81320f98843ac16507c4c7f30fff043b03a2c1d1e0eaf43ad03ae813cd8f9e13cd8fd209e40601c5ff0789bced0fff075703b7c1f4c8fabc7cf5b7203bc225780b505ded437c21ba40b0304b20904865c71e6a16a816ac0756076f03c281ef607be07d383ea8c5fee2426db901f591a14050e057f825780b5005c6472da1ba46d4c9392be35040071e4210280efc0780c5bf05c971d9a17440eb80eea07b783e28c7680f976db903eed1a14095e02d402878bb728aff02c08279c8a4777a60ab3869a0800e3a3440781d380ea20759317fb8ea8c34c3a9eb6e405fe075f2143889a60aff04af4ac982e4a32ddc70c8b9f03048305c0ee40f6a03e102e5c1734095e31c421564b6e407dc4685016a0143c5d8e457f98e1d13ce4b11697216c1810ad4c62c3141f2abe37763ec6ec8ece07ad03d6c12bc637e07af22d3f055d6dc80f748a1b0685016a015fe139330738790b19c21564c6b66366317fa4de91b368d9e436821a180d120d17034801a681a2c0aff95b10a7a3184a257817fe07c6450d834280b505db96982052ceef7410010812076a2e3598bfd1dde937a42ff034281b3686ce46cf21a181a1e0689028701b081b1c06ca06d5836280d920d9a06bf81b84266a44d204af17c99bb728afa298e8279c1d8edd059625633543b5186983b658928c6168bf6312303dd8bef688ef2a68216a012bc0f9a5c8f21a040c000a1b06cda36790d0c0689035b037180d3406e1097d18c3914ec100d439f239fd0e8086e60374837581c1c07311b1e16c7030b25c221e4d630c09f654188c2ce1ceb17fb89187bb43dd9c60a07c66a1fe25f8685016a015fe095e050f177d6edcc100509048fff308e98b9d08c00461048d812380ee28774077718bb41db4db7202c081de1143d84a20ab20b0705a798ba11a15849ab04e1de21ffe62dd43bf01e001e14078643c403c5cb716616a0f0505ca432e23ffcc59685d802ec819a00cd2075a077303ebdc598611847cb22cdc15fe5f1cba330559c3330fff315201f641d5e077007b303dfc1f4c62b431602156712f43ffc0f92ddbf452b0296c14be0531099aa51d80dc2868903445e7d859b98ab0c248ddbc6edfa2bfc266a9fb5b53b055902d483ffc0fb4e25f450702858087588f20904865c7148216a816ac0b5703ab03b780f7c0fab314b22cdcc2308559c4855f8e6db901f591a140581050f52d8b141a3b380ed40eeb314283bbd0d025b722e35a2d3c160f5c0e0ca044d2c17105ca432e389a4c4de626042ac96dc8c4e0e276462d0316c199e0581c25f62716f7623d6c15fe1393c1df0affba3307babe29074e03a883ae895188aff2f920ea7859b989951d740b4fc231626042ac96dc8c23085a80fbd6246c2490681c4bb043ac161065030db817291ffe5b723125189550bb186da1ffe625103e4a1f22cdcc3ffcc49c0771c48b04827122a1238114f564e1ffe0f7f47c3186ec7bbc10eb0eac133008740a1bc4810fab310b07c887ff988b4c478e2261f5f0fff310b1829d166e0b4f02d4816901d5e077003d901f690f9c868130f1a27bf112c19711ffe0666075d03bac1edc61d50fb30b4fb3030fff310b1829d166e0b4f02d4816901d5e077003d903d980fb487ce434097ed7109c1d581dbc07b1c2eb61fb45fb078fd17f60d9b46cf21a180d1206a1035481ad81b8c069a06a701b84c3f809aa097d13d19188e0c462281214a30e1c4beb0e7512e53b4206dc46dd236ed0d0c0d0f034481a981abe0d6706df81aa81ade0cb747ff84be8c3ae89c704d503d3919145c6e6a3e126487ff83ced0a1406342c8023ffc3c7e8d9b434301b7019548c8a1e9d0fff30d98f2a85a7986ecc3a060a747bde1b882412247f0da41205196ed004462383118c38685280523829180cc491c309130481465ba14c90a3005190244a198916df67421d4c0ed707c5e13587d5e1758328555783ba186687d7c2d3f053c17290cb88fff30d2a2ed8176e0666066703c5c0f8807d97098a46e8169f82ce0b948fff30cba17640bb40eb703ba01e200f820faf48dd03e59169e043ab303616842ac985c8c25c619143c0de7687ff9861d14f40ed607ad03decc2d43dfa169e60a7705bb4d387ff986111daf84da1ffe043a30ba981ed166e0b4f02d4816900fb487ce4340985dd0a15647a1e9c85098e070fff076f982d07d343ffc0960074803b101df80f000f0a03c321608169f84a60800e16542055b8c8200212050b928cb747ff984b8c2668a7a053d814f814fc0ed603c083d681efc8f764a5982578c276885602ae235dd0d788d7a4fc6a1a181a1e0689061b01a601b7e0d8f0349036b80cc492fa088aa22d9210c0cd7066d984d0244d84dc23c485a8050f4b9783284b6d87bfa2d3efa0c24982c5579d8237584920f8811ba0f99050ea5190401424121038123e0752c19752f0c14f095e02d444e484af3b119c8d5f1487ff81f251eee0f9603e403b680f9984460802848242070247c1d6f832ec2200f7707cb01f201e0c0ea704f31838afbdd6dc813cc0aff2546046e8bcec610447ad81ef81f0c60e204af49f2832e383f50cd0066907dd216a0bdd974660904865c7077983c50b540b5605ab81f591a14050e02c0816a296c41604c1c583920904849003dd21e411a14050e30710257813ce531648a036a6a4f9214e2f93c2cdcc1ba87ae6db9016a03dcc13c4c1a8076c07bb81f281d4e05a82f88a1a06d0d56dc8c1a08759057fc79aa2691134cc19805a8be2305a8b8030401424123ffc103c081f048f01d611d76075e305eb82f9b6e405a81d7f0b4f0ea909e6305d182cc3aa56dc81d7e8581c0e906e84374839fef8f42d3efc7410eb053d7e39c14e1f321ffe0faf03ec83e98c0f61f261ffe0f6647b581ee3002417290cb88fff303da18a418b40c5b031703178199e0eba03af03bac1ddc0f1707b701f101f6c0baa066381f6513cc5f1c02c102578c118850ea27707de6cdd8286ca4ded72a053594b0da46244de0beb81ba40fa2c38b438a02fd8133e522895130fff02c0181cd143e0e9e07679819c3d94143af9343ffcc0da8ebb03bb03dbcc0ce1f621ffe6065475b03b9c1ed40fae5c8614bd3002c3ffcc0768cfe0340814c0c0b6874e074f81da0c0083d9ac07ce045302398159c09a3c6ec0946051302721f190a1d810210ec0ebe42875db9b0262143af1c43afc1ddf7c520a705f26075fdf2283bc2257b00ec14e814de5f972f1c03afe2acc3b58bc701f1a1ffe075803b8dfaeaffd013c409048fff3019224780eb08a1b04af602187ff98004c04c077003b881e181ecc0f7e2c5f83ffc0fb4dfb5b2876009450d977a11bdcde290df3412d070781c780e6364220a1c05ca5c7ea52f40dd20e5b073f844ed171e8c0e0991215810ac2948c073b2269d09a886e602fc82f5e24a58010be464fec429cdeff83745fe1876701df81eb57e3a1ffe0e8b03a703abdbe46390c050dddb984ef814e814ec0a6f07ff827a809e809e72ff617f9d11740746076717bfc3b843ffc10ec0e8b03a71178c757c3ffcbfbe874803b101df8bdfe1e1a0e3c0731bf050fff2feca1d481dac0f5a22f18f7e824123ffcbf80891a048d81dc50ec8dfce457f17e8d12af7c7ebf983afa0ef106502b8ba78fd1b3c8689034d04be8b8de5310607c21be10dd355f6090485ca47ff97ee9123c52ff0eb10fff2fc717ed11ecc5fb142848f4e87ff97e381ecd65261ffe5fad2fc7162fc3ed4100509048fff021f021f810fe044003ac2245cbc483afebf220fff2fcb97e751d3e5f201ecd0fff2fcc81d609bd41f6abea0de381d7f048247ff8246c0ee2d3104a6b0778ae9396fecb7fb7d1abef687c86fbe01608be32872c472da1b980dd20dcb072f81c788a1c5eee42b0a29bc8aec8a966a690b07be4b5f7847af210eacc057c700b02095e20970d494823886e9037c0383c0e625f474e9b81940b4348a1b05fb078fdb27e0d9b46cf2367d1e4c8686034481a280d6406b606e301a680dc206b1097d06164bea68a760806b13a6e1153a583b2e38d50f395f474328153c4b4349e3f46cf21a240d340afea6610a1bbe4f0c2704459744c9be85251a4b5048247ff83d6c0f7c0f7f47bba257808740a1b02c1114ad1c74871e471f21b980dd20dd606fb01cf81cb6113b437c84034171ec2935a6e8480af80a342af1c55c7af8cc2c1eb89414e00a7445a1be2b043ab2ff0afeb305100d02c138b48340deec84f38f2b84f387948241219710b540b56ae410a77873b07de07c703eeaf80c3e6912bc5f06499aa1b850d12068806cf04de815fe10dd90ab0aff05a381f49b64e12fab313095e20975ef99c5a115490dd2071e03989143a29343e69bde40aff09c981e610b020a1bb63709df0278013c8b6761e620802ded20b950cfe052b0296c14be0531099aa51d81b7e86e1437121a180d120d1706a501aa41b56068806cf034dcbd6a0fba03ef03e38bd825ecd44afdecf870781c780e63148213d40a1bb917529804af17b0814365c8b44f3813d0bcfa11e243cc31ffa07c42fd9ca442be8bd74853a21cea1ba415fe06e88bd14552457f913780dd2411d1f3505ca432e37a450bb005d9060d0306cbd5694070a6d5e8382870229cbd3e5e9a45fb04de8b0680f965e4c2e1bd12bc043abd250afa057f83e59a586b8a5b02f529804af166101f2c8c0e1e4c210e890f8cfebba2f05ca432e379f9176c0c5a062d82578143c44dd473b21b981b961d3702c0d13b826737a004cdc1606f1c41001a5e41726bcf88affb309050e04af01604bc708f77421d512d8200a17291ffe04b404b501d241d8c0eff078583c390f140f1a2f342143af3141e39b6e40f0645a791710143779820b5005812f2aa33f814ec0d0a0806a1e390e7cdb72037303c191c1d7922bc8c078e434096dc81e0cde4c2b8522fd8bc81154a0a74439d43748383cae148bf609a3065004f3178f41e0c8c0e295c21ba41c1e043a134d0aff09c981de913ce095ebb1d040142413781110ec043e043f021fc0880074603a403a780ea40eb6048b8257af1241b981bac0e5f0384038fac84578700ea8bb5a209621ba40e62454d6ef224f282e522bfc27260e966efa2279c76b4412c6eea278c00dd20e7e439881ce80e780dcf083d838781c5c065a5b5f8327dbb948bee5bcf095e24161148c94e45dfe6ee2907b8a46177e10dd20e5b073f8511889dc1be00e080731905338a0bbdd0a1b22a6a1ba41cb60e7f04af1d9084f3cb978200a120908c0046189cb1d379623040142412118008c223fa0b94865c6eeb977640bb88c6f02a402f3c0cd48ad76b08073e832e233deee3417290aa80bee15ed065c5dad076413c600e5a43352373c0ce206700390856c82e5278c013ae85f8193f0cf615ef0e5f4398a1b980dd2072c037e47b787ff81f25b2e80fff03e4b6dc83ed41725b91686502ed0a17440ba4075c2e392156415fe5da32e800da99b2964b9743748b7ec1c5e071a073f927c917ed74460c025aff93e55d942ec8229e80ea0078107ab813c4a9ec0f764a598e28011de5d32972304b0077d81e0071236e3609e3763a0f1373da080285ca6e7a974ed14fe054002a081d440ed407c205d7175f515f4459f437481c7815ff1d02baae49f26ebb22cfc1eee85821d77c59faeb503dddbada858222cfa1ba40e3c487c442b452ba896a2c1c0870f2422726058103c93167d8904c4361dad16fe10dd2072c472d221580e74073c03730373c0e7c07212da35b5585fb016048b3e86e9038f015781eee937a46cda36790da0868603448345c0d20069a068b0120921ba12fa022d222d9089044361dad011040af49151212d040142e532ab50968096a074781d840f120581ba6309c7b7f1459f43748383cba4cdd2807833148517ec0b3f93e50c0e8a430afeb7955d24421d1361878322bfc2726077a6dfc221588a428bf62e8ca33fc0a636d4ab2dec1db25f50a56052d851d811161166184e088ba6b1065c4e9ba219c1b968dce46eba1b981b9e06ec0707039d81c1773fe150c5d0105630e21e589c30ddc414271ed8c41cc80cb48cb6627a014f10cf80a4f4335219c545b571d0795c1205196e85100288814481d360766077f01eb01ece090a032f172300f5cdc942e59217290cb8d94b07afab7e093e48bf609bd274dd6d4c8d9b436721b411b968dd7437481a181a1e0d17037301bb00f448e7f0346036380d9406b4068b037b81c1c0e760399032d90cb48c5f0320172f9141e45350f35040042822281d11b608e604c311395102c84d1423104fa81516437a6cd02dde160114c348526b8d502402b7e011b6079a4231127c90f448bf609bd2283c1b3686ce43430343c0d6406b4027d213e1140c8c5f025b02618196ca33f09a108562988843751a2c8d1716fc01b4026f527ca0875284eb8b2dc5c2e4123d5c0f5807b96db901eb925c5168ab8e607c6078d83af81dde0f8e03ee03eec13cc389107cd22bfc2726079842665b3b8340dc719c488f97ae3417005ca54285ec0041205196ed9790a650400420496dc83b641564080285ca5c48a29fc0a800b072b8eb167d17ec06e9038f055e83c081e39b6e526f6b8aa878103c736dcadee5714d0f016efeb7fc5c0104f3171100f8c0ebe077781f701f7607b907cd22bfc272607984477dbe883409702512ae0a172e0616dc80f940ea703b603e5c0f5c5c2d0793370cc856e8bf6255644f7857d115490dd25c2e45fb44f7a514c9f2ae08a2be88aa4b4c603748383c8904872e46eb17088944f27ca17ec1e3f426a2366d1b3c8d9f5a4981a180d12068a03ce21ac80d6c0dc6034d01b840d633a5a85e0c02d2014904a5afea78fe1f0e14b32cc58f76ae03252cc712e3ddab6e407ca07cb968690c016eae14f40f776db90f8e82acdbfca014d330a896cfed84f302bf812af4a6a0b92dbe845cf817400f1207c207db16fac0fb8b8056db902fd8b7601f2a0ca05b8e2dc507ca82e521971b7ba8bb605db8316818b6062e075d03bac1e2f6dd691db6f6e8b8923d2080285ca6de2a29e814fe054002a081d440ed4078005d716f2c1eeedb72057f96dc47c741566896d6511280e8d9b46cf36ed836856ea8700a8bf62ddf96ee915f54d3e0800840a078db6dc89fda1e0ab76eb8972dd80f76a7f6dbae834301a241a2e0690034d0345a501513dd0dd3449a09985b7607cd21a06a0c56ea00b031fda0802848242450cba963e88bf6256f96e3cb7104bc15b340e06cb4fe2deb03748120111feb638470b0387c4b66857405750213c59c6ed3e08d36e260b04e1deb5301e0a0f04db72b53104ccb6274aa909010482451b81478125e048046f7237bd0df086fa43730373c0dd206ec039f039b81cb60e7b18fcb0d1adb95b3a83e202ea8198f49be0ab3695e0b02095e02d41167d8904c4361dad01ba40e588e5a439d01cf013cc06e606e781cf80e425b462daaa43750d108d1643448345c0dc206d0099a84deacb7d6d3cb2de8cff099aae0dd769b4b6617ec137a432d2366d0d0c0690022d21120892d160a0a6212fa434c21a690d0c068906d58367826f40c4f64598628850d83ffcb6300eef075f03eec0fb807da44f302bfc12bc5b1a2d8ca2d1c0fa4db27097d16c5121ba940345930698434d234dd0d0c0689068b835dc1b56068806cf01b88b1fcd8f227bcd49a5ee42cdc72952f72b6268534029b16b02cb3d4b1642ed6b291a145b0b44f302bfc951885fe2269cac9ad81a1dc813cc0aff02d45ae2829884be9269e4fdeb5f88eea04f302bfed7f5652d6fdc16a072952fb2080084816d7321178117c04042d741134893e48bf609bd369fc0d9c865a4765a343c0c800d47035a051e11bd42cdcb296b7be09e20aff2d7022cdc97d8858190595ad4486ea342d0d108d16434301a241a2e0dab037081b40266b662ab5988531097d21a690d12068806cf04deacafc16a0a58b27ca1ffe0fae03ec03abc0ee009e6057f96af571e08e7f437481ba03a6f2f061ffe5aa42d5cb6a887a743ffcb55a4dea45a501f39b53e8bf609bd33d591b3686d0452f4f34842b16a7526f48d9b46cf21a180d120690034d535f87ff82cded4e410c412ae0508b53759744c389335a42ad974aca5d94aa2ed9150527d765d2080085c947ff812c0096204b204b303a380e90076003b101df80f000f0a03c323c3c0f100f16078b83c6d1a145a7745fb01438b4f7699a1cec86e606e5874de2d7414e80b50058124164afa82789699114ac0a5b099aa36fd0dc08686068781aa41ab4050e2d332279c0ef289ba431084e984af016a2556c25780a1c0aff02d401205955a89e72d1da1de50a500518028c86532ce4410010b928fff032801a0417fe5a354258012c40964096604b383a380e90076003b103bec0efc0780078501e191e1e0788078b03c5c0b9c095e0c9bd42584f381de53b508c261b4206534c8bc1725196eda2b4315031580cc0075c07750279815ff665ab45089e6057fd98ead0e96880b4488756b4430fff2d0d03abc13cd68521ffe07b12d0d07b287ff83b780ee0d9b944af16841143e074e07675a13859f542c84f302bfc459539f209e204014241367d8b3e088ba0230011841d160ecf03ba03bb815fe59f92cfe216780edc858102de0286c97ad52f10b020a0e89c90b3705a39670c3b7421d80e8c0e9e059f152f10a123a6ab38e54382cf1a1d980f680aff2cf40bc964f942cdc168e0f5f4ac0056083d1410010902d9d2445d822fc1dcc0aff2986127c9168e0edb517b0ccfd89a23892625188c9d23342bfc167c859a196e86ce46cf2343c0d120dca03708487033146684244c3ae81dd60f6e057fd9bd8ac0061ac2ee428a54c6a2637031441ea90a1339f20a720a76a4df076c075383e581db40f0607bb81f301ebc075403d70257813cc599f2cd2a29bc0b0259a6459b94c2e50b46166b11c160430b254d1459b8286ca616e01614ec100d473fa1ba40dd018592a68a2cdc3a6f28665e4e0ca7436e236ed3186868603448217e555417250ba04be80f9505a17129137a7943596f45fb0e4e91b36cf340da13837486ed2d9a98bd94682c0d8178583d89283b403bfc1eb607ba458382d3ac49414880a4206624244a1111a58c3ffc23740aff07952143acb1d1fd021ba52dd46cda36790d0c068903484607837e01c681cfe4ed789d1595e459b91fd021bb216e9086e102b2ae8a771c78239fd0dd206e80e9bcc00aca9a14e89daeb8810df909e707ff9652c0f9c859c0c3585dc830e2f286a638da9a0b381f3a1ffe58bf2ca187da857f0255e94142bfa5094286cb26ad93e429d591b84f3c4e7ac9d82a9c5d5d2936154e2eae023b1295d8a1c513c1b970fff03e7363dcb238853a07ff908fc13ce0f2a6c922372d1bae86e60376038e80e64450eb0530fff208ea1ba40df838d5079da145816751d9eb230b88c437481bf276bc3ffc847e04805c4621ba40df858fa4373038381c745908439921bb01bae38d52c810f3b82e5314380ac2856044d3a1522287c3ffc16741da1225ca1b710d0c0dbf22368f4e872f959ad8a1d316a1ffe0bf60f1fa366d0d9c8d9e46cfb08fc0d0c0d0f034481a280d6406b6036e037180d68069a037081ac4b1a00f3b44f596360858a86e9037e13b5c11fe84804234584287ff8279c1e5492fa07a72120519140520a8f10fff2c65a279c1e5492fa9d2d42c5437481bf09dae0634059d032a90a2c0c8a0f07013e908c41202b13638f00287010050b94ca6a1c7eb2974b12806e9037e03038b066c499427a032d90a7409e71c6a823fd0900cc5e471d238ed1c7e86e606e781bb01c140e070384934f00824884f04d322f5826141cf91cfe86e60374838e80dd0073189210e76652d8e7aac13212090cb88490050f82898144e0f6a07b78245812bc5868432803428143c4a6a1c7eb29740dd20480472d8172116be58241cc410e2d1c748e3b471f238fd0dcc0dcf06eb01bb01c140e5f06f3839e80e124499465b334f269b41ee90d0257104f1fa2fd81b3686ce46cf2367d1436423f03430343c0d12068a0240223fd0d6406b606e301ad00d3406e103588236cb08489e703c824be845940cb7674b027ac1e8c85200299214110a32700e080285ca662d159ad0ac28560437302a3c08500e0e0f632269d09a885f989ff0624a5315820471d238f91c7e86e606eb01bb01cbe0e7a0384abf982b0a1526085c1a06b94d608d0a750a8e181c1eeab0423ec685290a76854704016b35a15850ac086e602a48383808248429134f05ca432e23ffc181e060c060d0306c0c1c0668033481d681dcc078803da01f041f6e05d402eb0199019960faf42788257abfa416803c7e8d9b436821a181a2e0d2b068b0479c08f484648acf348f0da15760050d92a7cafd8d7ed46851137abf345f6c7dd55dc8afcc0fba6be7a1a0474415e5208028d0a253914b0d513006e9037c039bc0e7408ff424030658843cc32a46e7837d91c8e06e6210f81c8008248549020c8ad78200a3ee90d02579446f7237bd0df086f943730373c0dd20dd606fb01c380e200e4606ff0381c1c4e0721073701c2018f657a70209210050904d2c34555029b814ec0579457b22df8109c421e0248a13418e3809ee950f0401424121524157c8ad7420c8111808340491424e14b0d154e0a6a0537029d888921ed14280055ac79f4100511fe848060cb011881f3ec449225ca76841b748d0f06b301ae41b1e578002093087d11d40e4746e7c21e8200a152408d40419046783cf915ae8634039021c850dcc0dcf06fb0396a542412091b968dce437421b981b9e06e906f701c801c8e06fc047fa1201aec2049144a50251c57bd08682414100517ec5730050d95d100ac0cc0146e5a37390dd086e606e781ba41bdc0e0e03960382c1c3c0739037e023fd0900c1de4214029a814ec41b404cb89a78200a38e90e3c8e3e471fb5ca90dcc06e906eb01bb014d40a7606e5838280df20709047fa1201134ec15672970d0a050f0e5a97446572a1fe9bc2ea962071e824121971ae3a85aa05ab03b7c1e1607be1f5a82e2d14ee2e2aacda1cb2ae2e8a7a076b01e041eb45614ae235710425801d880efc078029781584614a55c29143e0e9b076783bf80f595bea080285ca6b81a29fc0a800ed707add60bab7fa14241df40f46a60556f843ae01dd80f180f6f2b0934bbdc56412090cb8d66945130289c0a280a2a03a703b380ed00eff07b50245809180cca04af013c40874423f2149a286c0900d6852b35a1b981bcc0e26038c01c800e580e67039b15b51151e104f453b4a97ab65216f017168b8f453b0e2310dd20724055395acc55f41ec1167444b96b2081b710d0c0dbf037215aa817168b8f453b0e2310dd207242b5982af90ac28aaa228721cc11b9e0deb11dd054902a4015a0821688da463d92f100c0844ff09fd040142db15a1c0a78b88c42e101ba41c3e569342a481520821688da463d8181013de04fe627fa2678084c09d707a3311903c841005187e0abe42b0a2bac9376060602b522b590c2c8419139908da84f3959b83c8438e90e3c86e603748372c1cbe0e5b22871316914ec09e705c7ae3f00f2085b6250001ec1889244b9436e21a181b7e06e4090f542183730372dc454372c1cbee2fa09e25662474781d841d8c095e223856088200a1209196e865c6b11158d111740460023083b9cab26895f047da37b90df086e6037481cf82276900d02d6016c8ac1e066a622481db919d644b9436e21a181b7e0662428c932b82e4a1a610d3486860344836ac0db80d9e032b232b918cc1de722800ba6ab0921001080c07592b0890471820486e9038f0392c0e500e5603988e3501614560a184495562a77d587d1d1652efa9eb561847739565914ee439d437481ba24de5585511740439ab2752efab2d095e1a92b4d3a97aa14ea14bc1b98390419711cb60e7f250a913b84af48af82e522a9e197527c9ac06c12c437481c7a393c1005090485ca432e2d494823886e9037c0392c0e500e56073781ce8ab2e84b404b5025ac0818081b05d582ebc886c55ce2ae822a3c16be48af455382c2c25b68b1a42348235c0c7c84914342019c80ce00b7e22412e3b51cb48dcf06ef038680e42088f4f19a138115dc0a67aa850b0a2249c4498241356c111ee08f62adf02c28889288eb20aba3be909228640023403bdd84c8c6dc6c770a8f05af8235c95140ef7458581e1116348efa462f9099119140520236d8654aad5a2a3c891a92db459548af8241219711614444942de02a9c11d641574248a193916cc0d06067b02e2dab2a872c43730377c114c89e73c9734d3a5eb38e7a5eb11051dad057c8200a1209082004110230011841234091b074581d881ddc555c459b8168012bc0a1b023f21be10dd2557c497d3076d15f504b2aaca047e46f721be10df286e60374837581cbe073e072d81c201c7c100d021d11438aad48afa3b2105ca697b904bc160e50a70ec90a6f023f21be10dd209e703b2304b1a5ee0afa825f0a1b04af153bd14ed541e0a7554e21ffe0a7a03a901da41dac078107ad03dec1efc87c103e202578aa900f76459f54d282ac954f1166e5543429cd4d9895ac5818241217190e5886e606fb01c022db553bd14ec0b4f1c4e45e3820021205aa44880e043b810f010f44a8c457f83a9da9ea85a20755312e50db88dba43430343c0d5409e703a531280f0e41205aa1854bc24f93534189729da1036e236ed25f406860344954240dc80d6f09f6352c10c840c360523814c9aa1019ea080085c9425854bb85a7c9f285b7926b8200a120908c00461074581d881dac54bc076d22d3c08fc8dee437c21b980dd2073e072dd4bd8583c5a2874781d4495188afa20962d49608f5539d09600e8f076301e04a97849f245a78f06aa6f23a2c0ea24a8c457d02bfc1d4e8b4f1c56437eaa68a29e81dac54d245a7d4d59b3f240351cfe926069a70a1b021d0d9faa11c52cda084286ea6742d3c168e3e3e080284826a5aa118008c207622a5e03b69169e047e46f721be10dcc06e9039f0396c201a05823b210aff8f0104b102590259812ce078002e7544baa2d951d493e4d48c05a7812050b928cb745a383e3d66561da1225cb08890db88dba46dda15f80d0c0d0f034481b200d9806d406df8371c1ade06626a10830980a320631066fad36d3b469e0b02d702f7817be04894f02859485a782d1c1f1e9da1225ca190825f406dc46dda1a180d120d5f06b3836fc1ade0f4a4240b11b40a4409eb0299214110a30514a080085c947ff812c0096204b204b30259c1d1c076003c003c280f0c878802e701e09169e544b4507014281dec843a2a11b115d14d40d06a895040042e4a3ffc0ab254424258012c40964096604b383a380ec00780078501e190f11509a1436763e0cb88dcb437421b980dd20718073f84034d6fd50f915fe341042848f4787ff950e81d5e0770a859542e2a1ba2bfe54642bfc9be847f42a14a3b7893e48b47076da8bda11141d681dcc0aff26fa11fd025f410dd2974d2dd82e70286c31e2763e08740b4f700b0cb74331230980a3234db6227218640b5c12cf565b0bf605ff82fdc17f6535e459b82d3c168e390e03b603a9c1f2e07ca03d703e3d09e21e3f46cda1b391b3c8d9f436821a181a1e068903450345c0d20069c035081aa40d6c0dab06e3034f81a8e0d5a035a036281b540dca034d035381afe06e1035883458a7428afa06238311825f453d229ef826a88a0489ef692b0cb7432e34f216c7886e9072d839fc260c0662467581908148e44a40cf50cb7452b814a00a3205181c8ca19896936865105b7867a8240a32dda764066243210291c0cf4853242db02dbc0a1404894222026f9096c04bc426a223281c1e84964374816b29d1418c419be85ac02d70d26d148c08970299227590a12098622ee8269d128c8e0f42db3864872d8b8ea9b00229c25f4525f02b114e641e4c9859a0390482465ba1971138e44f744d501ba40df80e5b073f94db00b02537c0627218710cec0ceb0335216c8171c8b7e0248a124869368f4a4affa14246cdc09ef6cd30482465ba19710c400c260331233ac0c84066a42d902e390b6c0b7e033d212450924d9120800d0966842a295c0a1408861ce011409102c845a431001081258c215825f52a86a6b69d37655606e8a9a7a2be85bc54d4214b412fa434c234d90d0c068a03548353cf1a4e4ba9a2410058b3ec9f4037481be00e0c0e0f227b90a4d0900cc02134f532e04f314cbc3c7e8d9b46cf21a180d120d1b034801a68a66c53355c7b87aea9948400a7f681db01e4c92fa0c2cd004897d525fa7f687ca84e3913dd0dd2459f42c1532682010201c10cc44760ed80ea703e501eb809e24df4058304be830b34496a63286e9073f94bb6986c1ba2986d2fa4a53d4a0295b43da870bc89e604f384e4c3c84287e583410050904846009011d37960d0b3e0ed91d3743742777c0dd20e7f0806920b1865c1d481dace52a12bc043a02e5304b10dd2071e0398914380ac0856142aa50a6857f1280e92fd282e4f941ba4873b154a12de096e695b38e7453b8e2961cec372d1bae86e60376382e86cda1b410d0c0d17068b484586d5a1b610d0c0d17068581a601a4e430a8a663ca15daa0116973c222da0b948b8a4396239691cb686e606e781ba41c8c0e5f039081cf020f60cb6432d2466c0bb890f202f5056aa960937a8374812090df94a121b368d9e436821a180d120d17034801a681a2ce722873b0472160e3e5aa4ec52af48f3a342d0d0c069006d5cfdc82e4b49d8184e088b229983139116c8bda034821a45174c8686068782efc9b3c86a6035f036fc1b0c136d4a4109aaa940078fe9414295814b60a5f099aa51d80dc286e243448345c0d100d3708f3b9c88241234280cb08e76439e21b980dd20df6072d90e7484a4e06823cf17461b368d9e436821a180d120d17034801a681a2c11e770df06a9435521a181a1e0d0b03488479dcb7423bc135c04f1293401f79a2768afaa273065003408229ca474512e66fa0156425f40b07a4810c27044594944a4b486008f69524243430366c1b7e1e3f09b3941919ec64fa398350400452b82858a4848686068581a981b360dbf0f1f9151165d6b018420f11f004d541a40a01f4192158e412f026605f5c84708bf6a24b0afa057f81f310998523103e8a5f5ca2fc5229a44341574553816f00e54a7c546e7811d81b9d295e163c4449225ca76840db8868606df911b43d54100109028c3f03d0346481e5ed1bd03d5347910dcc0dcb038501c380e5238d544d59055c1bde86f843e8a373c0dd20c8a039081cd01cb606162224912d089729da1036e236e91b7692fa03430343c0d1206a606af8359c1b7e06aa0349026a813d651eb4473011c8912688164244a22b81054642e196e85045b1e828fc0a500662685db4b18240a1209187e0dee039001cb01cce08ff42402e3550c2c04620234037390dd0ca744248a373c0dd20a6a024e02df811d60e1e070b02e2d0fa2c44904d5816b089729da1285d836e925f404894687814601a74125a08028df646fba1bf11bf486e606e781ba41bac0dee0396037ac1c3c072a03740385c11fe992820ab81ea9135608db144d023b90fa2883b021311124191409d744ed312e5147e0a6a061701b71565a8b8f5a6d81a180a3005b617042dc1a8c6237dd1b9e072a20ab946003d541ea9a30e86e603949055e8c0412091bdc08ff4240211a0092288eb03e8b1126381c30fc17ec393a462382fec858a8d9b4367236791b3e86e903430343c0d12068a037e038581c3e0722072d839a80d4206a9035901ad81b8c06b4034d035380dc206b104d58185825f4514303d0227aca298d15343730372c71aaba2087170dee0707023fd134e88db04c3043643d54120509048f2f44d5144e08a048480428c011a0edac14589d2c05324797a26a8147e50bb09bd143d0ac10d0a2539065882c1512e8200a37b90df286e606eb0372c0e100e3e04d3b2a21c3052e983e6410050b948a7f02a001ef81f0c48ad1eef05828b3f09ae283ea78fd9be80d9b4367236791b3e86d043430343c0d12068a068b81a400d5206b6068f8351c0d680d8a06a7035fc0dc206b1068b026a8a20e8c270445d064a571142580b0250fc079323e580f900f7703aa01f30825b13de080285ca6879a29fc0a800ea603df03e181f1722b60904865c6875b43a50b540b5605ab83aba5eb43a581e5f09b20b94865c6852a29a80d0850af286ba18301834060e2162a1ba40df80e1f03910396ca176193613b704004240a1729187e4fec45d510b150dd206fc070b0387c0e440e5b0735026ac0c2c50bb022ca22d96c92841e025001278102c947803d5220a8494050f2090284824220811100912849c0248a2d981716856c4577815e04edc17291d6e075e209621ba41c1e071e03988bce1b17c15202ee41209a10e8eb703af0245c825886e9037b01be01c1e071e2149a269d5e703645513504004240a32dda10ab9c002220221808b48489440b210800ae28570430d01288a2c41209160f0b260800acd8422ca22d90a30041e1e16a20a826e5410da0f23e0a07c7404382e4a309c11165064434821a450d248d2743430343c0d120d17035301aa81b4e06d804d50313990be8bda05df8602820021165116c841e1e16a20a810565050434301aa40d840dab242fae221189c89aa42b701aa1158c8d170d8306a6035f026a890be86aa46aba343c1a2e06d606c3831397110856e158d065c479323e580f900f7703aa01f301f34c4f7468501ba46cd0381b16ef12b7c8b3e8e16070f8396c1cfe42934240316b81356065a465b3407c0cd4867203388a2d80b8ca5b34264011440ae8276a0cb88526067b415684e384e48a006500427f9a3428a022868627fda309c1117403e0d300dbf9fb10400434801aa41b56149a422ca3139089409ce1e16a20aa42fd3ffcf1fc16a0169e392147cd2366d1b3cc0292016cfe69f0501f209f604fe0243083e580ea84afa1f350f9a47dd01f781d7e0f8e03eb016087217168a0800841e1e16a20980b04eed20d0c0689035b01b849f464f630a65065c466701f799f5a1f32184e088b06272f72022cc17290cb8cfc845db0316818b60666066701d780fbc8caf42d4129c99f9205820f990559972f0481465bb3e8c9f12048267b1814c90d6c8d6e435c21a181a1e068a06858366c0d540daf256c13da49f604fac448f83afd9f5a1d520f7c0f8e47bba16a1e50412090cb8cf8c42d502d5816ae07c843eb216a65eb41205196e852805230291c091286624222030989f28045944e58273c09bc92d1189d06914693a343c1a2e06aa036c0d2c509cc313a09028cb767bda1a411a4e947643430345c0a320518035601b600cc48489461b0225c749613aa9ec60532435b235b90d708686068781a281a160d9b0355036bc95b04f691ca433d950b503ca01f2d0c270445831399b3c4316729085a895f50481465ba14640a3006624244a30d8112e0459426c826dc3c38927f189d0fff07d781f640eb00f7f07d313b51166e4f4746cf21a240d3406e1097d04cd67a34e5cdc8f43ffc9e8489e727738f2a87ff93ba41e54c4f7437481bf09dae4f3003ed2e5cd0b520d9b436821f250d0c0d1703480345a5d8c3ffc17fe1e3f45fb81f251b3686ce46cf216900d0c0d0f034481f390d2006b6036e0347c1a7c0d6b06bb01b241b94069a037093c40134e84d4579c0132089fe0f4e5a4b8f3b865ba1c211bac06f9277f014c99de6ce48028c823e90cc488db032102dbc8ec885944224811302a9432dd1ffe4ef8033133bdd0a423d3a1fff3926196e8cba03188d25852541205196e9099428d012500cc4b64943210186816dc19ea1ffe09c725a281f250b5207da5c90a2fec8052402d06cda36790d0c0689035481ad81b5606e19d4f048242560256c248c12091ffe4eba44a7829dc0a7404ac04ad812451bec86fc46fd2d9a00dcc06e906eb01f691c1c0731227b81a043c7e8f2a46cda1a180d6d3a321ffe4dea03ed21a043c7e8bfb06cda36790d0c0689034801aa40d6c0dab034d01b8425f44e86079533a7821328a46044b814c908b2851904db84a0c627432dd08880518022ca14c913960a471a588662865ba14580a648a470290019893c1c0c2603190497427d43ffc09a8b49307a723ced0a4077fe138e09e7273e812011bdc86f94373037581b9716aa08c539ee167d1e02135c4df4097d032dd1ffe4e4145fb078fd17f60d9b46cf2367d0da08686034481a281a2e0690035081aa40d6406b606a701b840d620d1604d5113dd0dd206fc2724014c99c9e0f3b672a211102132b64402909263820021165116c84dc420f3203865ba3ffc13de45024613019890a443d3a09048fff028b014601e769099423433c78200a12091ffe47f426fd938ac0a648516028c03ced213284680235012700922ca2a46fb21bf10dcc06e906f701ba081bc12090b948fff051f9381521ba07c9651aa1b981bdc0e0e071d023fd5e704e0622870177109a8c4e745eb837390dd08561455fa3d391b9e06e90290838780df80e16084ca26ac0924049144a382b984edcbaba51541205196ec5330627a18a10cf00c261da68e37d0940116a0d6c86b8434301a281b360dbf06d7bca1834c21a691a6e868603448345c1b560d9e0371078fde50c17251ffe0650050f130000f92cc1402660303895be07ce662a335990a62052a052d0297825f48956025481a610d32869a469ba1a181a1e0689068b81a400d5206b206d5834681ab406b406db81a200d600d9e03711360908c44dac07952279c58042dde1b34023fd8b5c3662046d91265196c8f3b43200317c9b0a04fa45d3278390bdc282e1ffe4d9b04f5936919b3c845604550eec47a7417251ffe0ba642f702f6c140e3d3a0b928bbb05df89be82e4a32dd9b0a0ba64862817b00bdc04e946272275909b00c260225027dd0cc490e0462f8160019d60826065b2b2f1621c1725177e05de13ef040047ff812011bdc8def437d2b0094a2c86e606e781bb013ce064003880397c0e7c0e27073d83ca9196c8c5f07a7227b89ab40f3b66b38556440b4119a2a9d3195138e4c9b427a1355c09008dee437ca1b981bac0dcb071f4c0182e521971893f14d208028fff2697823fd1bdc8def437ca1be99552251643730373c1bac06ec06e5838281cbe0de70384039ec196c8f4e4290134f00824cd36441dcd038200a1729102e083604d3217e04cbc10050b9488da4209227e818ec44f8134d040142412172999b44d154245023a894748412437301ba11baea4fe46f3038381cec06e90376032d91cfe07321b520236913f40c7615fa09a68200a12091ffe4cef0209220ec1e9c85202681928e9092286e6037e237b81c0c0e0e073b01ba6661410011ffe0492023403ced0a2c0a0f0a3b05269785a8827022ca225c21328698469ba1a181a2e06b6037114708200a12090b948dcb437421b980dd22dc44703038381c740e76037e010a0109e0cb64248a2afd134c846802f504c287ff8209811ac046a046783ced0a2c32fb420023ffc09380f4e4507814809982cca5461b82268785a8420041f893bd0d58c860792f07318faf040047ff812701e9c85202652af0b5107e041e2659014c9266a8622037024b59277c3ffc0d6c86b8434301a281a160698034f01ab00d980d261e71a40885bbc52690d208d26434301a280d300dbf035c04265266a4ae20802848242e5219716d4cad7b16010b7786cd006e9047fa120171aa0e16070d838ac1c5e4c5a026b131cc49a22dfe624ca32d911ac08cf020c820d8106e26334f6322afd094806e605f79123d1cbe05dc433902f3d976410050904865c44750213c092289a7449781c210a788dd60527a39e80cf912661ffe0f2a44f38b0085bbc0480662d4c018200a15850ac0883747a10401471fb046d0dd80836038484d4832e3310d978289e703748cba858042dde1b34038ac89f645ae1c6a8e621196c867204d70a3e87ff83ca9960810f908d904be89832840047ff8160071faca6a211f81ba487168480437e038f908c438d506eb03ced1cf44499465b2190018be0f4e4507814800a2c4c1a499aa36fd0dc08686068781ac80d6809f762efb203a405053282002421808b4909942253975853b0e3c10e7c8e7e473fa1b981b9e06e906f7038381c1606e80398823fd0900840165e0897912088e52e0b010e2e968acbbc25fd2e3c11cfe86e997830fff04f38b0085bbc3668047fa12014ae407ce42ce05dc830d61871099abca1a5f223e9c97bf2fa214ac4fde0fb8af23034082ffd6d752f711f544bdf07ddabc9e5514342813ce4aac97830482432e32f010b540b5605ab810050b020b8b4396239691cb686e606e781ba41b960e46039081be011fe848065e201049083279ba080284260214057a84f3c47fa5d823428977809e7942f137a46cda36790da0868603448345c0d20069a068b04be821bb2a8697528bf604f38160493e8412c4374c4f6a4f93286413cee0160cb88fff0314833381f6c07d965cd01f790d020bff254702cf9111434283d58858194e54b91431483bac0f880fb609c98f2f8200217251ffe4b61453d814f814fc0f7b07bf21f001f0e079165c022fd817fe07c646854afa865bb2db51a144b0616fa82add1aee86bc46bd27e350d0c0d0f0344830d81b7e0d8f06d70198924cc44560f8c8b3e065ba2add1aee8d7a4fc6a1a180d120c3606df836b89fcd2d1596904b5965aaa3b781dde8bff059f49f283cc21e5017fe2fd393e505c9465ba4d7496988b9e0304818280fb88bff272f14c747d503eed968f2a8a1a152d0294324b115e4f0fff07d701f600ee013931e5504004240a3ffc962288bb022f022f8117e0ede03b821dc81dd4040404838242c1d8ecb2d1b1832c196f7c32dd17ec05fe09bd32b7c1b3686ce46cf2b7bc0d0c0d0f0344836380d940dab06c501b241b340d7f037084cd496248a860587a16250cd8128371054ae295b94b0107ff92c2c96100fae03ec2c7587d383ea8236a1e5293e4ae0d656fabab883dc3ffc0fb010fd1e550fff05fb12bec1f5c07d809c90f2aa578816048258c5230a46129c8698c06e9037c01c12414c12090cb885aa05ab02d5c0b8c858103962396d0dcc06e9072301cf072b2919b0cb505c9465ba30582b14be685d5c36996d6f0edb4763b2b591534e1c621ba12fa739104004240a32dd1ffe08bb022f022fc120e090b076dab7bc69de855a281d04004240a203810ee043c043d012200eb2075a03ae03af926f48d0a06cda1b390d0c0d0f034801aa41ab40459429502968955a89e703a5278e969624a0e6d4c86e902c0c59f8685ca1b86f721be90dcc06ec072f81cf81cf6dad617ff27ca116cb9c008b505ca432e21830183606690f19a1c8170ea1c8a0874423f2149a120111ac411b02b0a8f518207143a915c10dd9157075903ae380292520482827f07a0a543040184ff04c282b0a107026a41205090485c94248b28e90938094a04130122517168a2e02d6027dd162c8ac705e38a8e86e5a44060ef412090e788e7b4f5521ba40dd80e5b037d1e7582e52372d1baea4fe437301bb01c7407321a51815850ac0854805f785dc86f721be50dcc0dd6072f838fa2484100508248549055f238e91c7c86e606eb037d80df2c06611feca49437ca2a3e51b4172911fe8dee437ca1b981bac0dcb072501ca41c7c4344458502af90b3485e63b53040142412372c1becd40a582e2afa1b960df6072f9143889ce870846eb01be411fe848052b90161a21942be894320aff22a921ba4698c3525037c01c101c1e073c050d9285890523e6a0d3412fa8c110d0a2500b0cb82c0c7f791f0953285c7a16c89934160a5084e06829b521f28aa4b8b4037481c780e6314320b044801450d927d072164505250002cea225521bc65bc536a2bfc14e5b49417290b780b8f43962396d0dcc06e9072501ca41cbe071e0585477483742e1963d05246119fc0539053b040351a14073e473f239fd0e8286e606e781ba40dd80dee0707038e81c160e47037401cc41bf649ba457d0279815fe49bf22959274d0ec2403c0ed945e864e7a1e2480781f2a26c249cb42848e42c7a55272580783e5e8bd82f9a1c6a900f053ea8f4a43ce312e53b4233fb88db47270e9ba10e87834e2283e5525cc2e541725196ec995431503158197e0660077501e301f140b9b065f03eed194e86dc46dda1b790d0c068903450342c0d3006d40349036b81af609e6097d0cfd88c028f97442b114380900c4e704d3a4112271410010902c986445d81178117c08bf048781d840ed4077202020241c12161d376c6105c9465bb25d10c12060a033081e240f8407dc4625236b90d120dbb04f311e680f94b4d317cd33fd8278c97285e58c7b84539259d1dfc07ac03dca74dc0900af9a1c6a9203c08c4cbc29262487c249eb250c929c495f02c09237ce9bcdc6c7080c5d9242184be8908ac82e4343035e93f1a8d9b06df81a241b5c0628642b01e39ca54255c9292078e1c45116587cd4285c8968454162da81a1882c018a2080285ca42a001504926a05818e4f040142e5324d114fe054002a0922b41eee858191851361249612172495c2158924449232495a4d84160ee2fa1e0c0f9a57cd0e35470be0f4a43ce2283e21951fd086ec10050b948a7f02a003e39915a0f77486ea807143a1217a080285ca4453823bc8db2477f246d922b112d4096b03b083bf80f1209e624762215891e6b8581c0d05368143645c4020021205292e078e4340923d113ce077a48d9043e4184e088b097d121a031447abe2cfd23b81e0cc5d21f05104be132446e80b03099290f805811d5a1237d237448551b8d8e1018bb2077a42241210c9176ed3e1e0cbe0a2097810ea132410050b948a7f02a0015040ed407ac03e1027980b023b5a1b2890471890486e90396239690e3c06e606e781cf80e4248b82461122bc7bbd21546e36384062ec8112090860af6497d030b83f1b20ba10ac452b486ea80713fd48c1e0617015a96a0a15e6087522b68b861726160f039e0b03213a911e484c22e0010010b92c52e022d222580898397e2449a1a181b560c4f4f61218600dc086e245d32343c1a2e382a068f834de43ec10011a160d1e034c487d820021a000a621335566a914b81b7e86e0437121a181a1e0d1703480347c1a6e045a444b011308ada205a70344872429884cd51b7e86e243430345c0d200d3770df0cb762e8a4be90d308d375b4781a181a2e0dab03711e89822ca1b59083c089706878f0b58ff212267941010e11164d3a184e26ee43e6887a90aa45d91b8d8e101908612fa209b08b6a42385c9829884cd51b7e86e1434301a240d11211613cc3526905706904693a1a181a2e06d88b5f20f70fcb8ba68348035de417410010b928698434ca1a691a6e8686068781a241a2e0d7706d5835d81b3c06e2055d3177827e60c4f45ef8211855342aed8c162aea8a4674de143647a0905147d70901480443b303d9c158e34c6208e21ba40df00704070781c780e780480447fa1188902c48154340c810a407c810a40881eb96df043400f73480e23eb87b9828487a2954f25de408d0338b1ebf06b6435c21a180d140d9b06d7b6c6a3d9120010f948ac7865147d10563c7ea86138222c603084de44e706268415014615e54cba8691a8a663b670d0b4344234594042868603448345c1b5606e103683c0d9a63104710dd206f803820383c0e780480618711f5c8fbc86811f35430e23eb8e0151f3489e707932566a15ac41ec196c865a637d2e56518ed1f0a0b94c7bd5a631047120f606e90a460e5650df00704039e02e9c0900865a637d2325c6d16e356139c0816441528b19c02b15f81f3489e702848da08793444ed171ec54f090545d15c0d14da8200212050ab2479a23cab1e488f1a380548dd104dc0df00480447fa279c0f309eda4285011a878f412091b969531495221b981294be5a0b928cb74304818280ee485860800848163c7222ec08bc08be045fc5e2a3c1ad318823886e9037c01c101c1e073c024031be96ca2e356700ac78004f391cc83409f2b857d115490dd206e8037c01c101c1e071e039881cf013cd1dc682aec34445f52411857f917ac8eda87618ec5476963b121da869a61db28a5645ed8ec533cd5596a2918ab5c149016de251a8e52853102950296814bc12fa559681a610d348d37434301a241a2e0dab06cf01b8825d2473f23a311c9c3a6e0a1b201e03e69886c23e11c6a91b683ce410050b948a1e237f229fc0a803aed1eef0f06624121cb11cb486e606e781cf81d0c47351cc9878e865ba1971195c86564ef38198919d61e3e033523bdd0b64051c3b990a1b2392a3ddd087514ae8e0487890783310d88e3ab99303c72142477d4e64e38dc223a37741e390d02043a0240223fd1df4c264429011c241dee851602992acb40d6c8cae432b21a181b36774e090489ef02340124511d607844ed0c464a37fa1f2969a700f28ddec4360e9b8120171aa040142e52d97909e8107b1caca1969174e05f804d3220d8261474de37642d98147424de700ac6e862ac300f0c2cd156113ce06812292300f06ca223e11c6a911291e94879c625ca14800a2cacb6679b11320b928cb743150315818ae062c065f819801dd4078c07c502e6c19760cbe04f311a69141c0a5e052f91b0515f40aff07cbae27201e51aa88c020ca707dda17290cb8c6a34e9ba372d0dd08dd7437301ba40dd807a9473b039fc0e640a0f083d83cfd196cc5350cb50856235183eed194e86dc43430342e3474d9440b02411c629181ba40df038d5079fa283c3d4d191510ac0a1b23472342d0d0c06dc065583eed8be0468c1b168f97886e917907cbc1205086410dd442d0217c1a168d0e43442630c14360686068781a24195606900361036380d940d47035a036280d920d9a034d035fc1f7692fa2329015888cbec64d022cb19a5125409260b110fff05af02c39156c23375c38811881e5c848044f3b81b8240a3ffc0b02411c5a6308f840dd2107b03e82dac116ee893f025133f18445811658c9a0ac605433888844d03cb9131c09e71601023fd0f5288db46f50a1b22f9918198c7492fa434c21a690d0c068906bb81a2230ac10018c308d0b468721a181a1e069006bb81b701aec06c906cd022d908b48abb455d232ac105e084607ddb1891089852ae09028fff0553216048238c5231a6301ba43a6e107b1b58212845bbd18210d120d7a055da2ae908008a8b040b22a7c0fa08581226f074dd1f0c1001116cc58308b50692034d39c887cba10e88bfa45fe4655a1b711b7686868a8d362d1f77053102950296825f4ab2d034c232ac0d0c0fbb5c4c3ca0857d02bfc8b023e5e15f40aff1c3b0f979c5f076c877f45e9877f01eb0717c1eba1f1c078e07cd2e22a151c160614a42c1e14a41010120e090b6c6133c6080144dc0b9304004423898f899aa49162a0c342d1a2c8686068b835dc1b5606d056b70b071e0d0cb75c0d117190d0c069006d58e1bd0c508d375b478184891841a601b7f15120b043c1a1a2c9fea5c1544e0897d21a610d348d37434301a241a2e0dab06cf01b88f79c2538248c36b90db08689068b81a581a4f16a2829c313e1cec8e7a4373037581cbe070889cf0479423d21001116c845a420b12d0a2cfa1ba40dd116120e340e5b089da2e3d0904865c5c3c2459519f6720a08008481457f8e1012374371b1a8f84f51116c890608420249889b4234e421082059113cadf91a1d388a7119082f709d449d193f34c62287395a897d386fa2a921ba40e3c073122bb2d4d18a1c0a960ac3040143740383c0e3c07311bc7810498a1c4497134d04814244a1108210888af42bf089e82002366d1b3c86d0624421a180d120d170348034ac0d340d16023cb155840b4e2d1f1b42bfc717c3e6a0902846e22a5848984bb09f7824121bf01cb6db0e71008b7e6c630731039e1087820021205124c08c6096808af834481a49cb7432dd70deb71e26cf04004240a1a401a5608b6422d211e908f28926020b01084093c438218ec06396d410dab436c21a181a2e0d2772dd057e044d046c822d410050b948a7f02a002af87bbc15858a2e158285283c9a1bae9495288b148c09a3056142b03146d08380bd7716b0401628a813490852104a0802c50d0b9505ca6287015850ac084d2454b017e42ee4a41c2e541551a58410050b94c4915a5181550155434d50ac334f9437481ba1b1d426e988ee12f23c5a481e080285ca44bf825fa0824120911feb2ea891d04ca0bb906e8070781cc6273c17290cb8865a465b219c80cd4b88942e522e9c17ac099709a30dd60e8138f00a7909a75c3184d4850f047e823f304b437c41005729623fe1a2e061828093c0809051eac0fbd0aba5c0fb80382002172515f63827224d8e0ac70082aea0b503afa0b503bbe0800848142e4a22ec08bc08bf048583bbd168e0edb6239912e50db88dba43430343c0d9006cc06cd8363c69d434ef45d322ad8972c32dd195c86565a51218c59e4512c00b928d16492b940582e4a342d1a2c8686068b836ac0db806d0032b232b93bce05e0247705b63ca305c945cb049dc8ecc1465a58c25fc18ec27fe0b7c061e0af90afb1c13c47986070143832d410a42b0416f03d6311d21cbe17720b780aa70b310b4e696534a37177050e5af904a409230b5f05a582a3c1636926f22770d9b46cf21a180d120d2b034d12788241217213b2ef00a0dd00e0f039887a2120f63863134f0afb02a70aba820021379105c26ea168c425615f642b5457d9efa8200a172912d44bda09028cb7428b0acb50a4205220244a19890b5c4cae09028c8a0ac1214800db894ff5596a1a18098c098b028c0146428a4b706143436f74806a1cf90e8286e60376037b81bf6e3560c620519259d078407bd10a514fac3ffc61968b3a03c203de80edc0eab03e723e7c1f3607d103d802578887434d3852906e84374839fc201ae2d21bf69d97437601d04806c3ffc7004441d6215ac32d167405820f9d0fff215aa1b710dbc868603450342c1af6442142c0877082c083ffc0b0033dd0f930fff220d108883e741001090285c961ec2215887fc845e045f8101060ec333f476da1b710dbc9efa1995891940d0c068a0627a1ae80d900d9b06df835ec164e93f305ef8552a1fe210e9865c1205196ec2b5615a0e28c0db88dba46dda1b793df4159a21be84be80d0c0d0f034481a281a160d1e035c8363c1b2c069206b7836b81af6045a445b218a167ba41e544830128029988532433713eaa1ea90f5184441dba84443aae0800848161d725668236410fd087c90ae8856ab33f1865a2ce8167c078407bd03e7c1f3607d103d802578875e412f497d0e1a52802088b180c2309c6d8c841e044b81b59102c84894687820ac16b6d08213d50dfa8758c2221ef543aa61110784a1cf30e99167409e71e4f42b5436e236ed0d0c068906cd836fc1b5cf28612bd0e5a0904865c437e0396c212085aa05ab0b8aa1c623b380f608b3a1c492e28c70c21779097d109707af5088e1c3c10050ac2856042a4a407a1bfa3b781f368b3a1c4925de470c243280f91434b86e70a1b829f05c9465ba1b711b76868603448366c1b7e0dae1c040c4fa08e2d4940dd206f8214a0c32c856a8dbb4344836b8189e8c2e21a730d901436e25614d40a6e029c81a101a0c100d473f21d051b9e06ec070f037ec080284824240223fd346425b3420921270129408262e070f26476385de4793c3b981f3e8b3a1c4925de41f2cb8618651040142e52158569ae15828660433d450fc328a19c104bc8650879044f3c336a194227a80904865c45130289c1436115871174328450fc2bd855f215200bb88bea82af38d5064fb0d1827890c610a740a7605378279c13d43ec6201e21e590eb40ee603c401ed00f820fb78603065c6151a19a00f680fb721872283812bc04824bedc2cca17d214e814ec0a6f04f3827a87d8c403c43cb21d681dcc078803e0843f4236410f9097d0526923ce3e0a825f065c6151a303c0cd0075a077301e200f82095e050dc2ed887e846c821f30aee85b28cfe0340814c4266a8fba6168236fd0dc28c0e034301a24858a8d2b034401ba472020f9f48f382ceda5750b3885a086500453904bc83b60796497d10a16148c3ee93cdaf82a0904c2b907dd23428181c42c5437481bf01cb64252080286e8070781c78134e856042b0a10a5586c168071470ae223cf04a60b410ad683b6120a02d010ac8195c863106332904836e236ed854e8686034481190118e0d0b03490533023ce116a0db8927e43430342c8f3c12090cb8c29742d502d5885343ec645c5a14e6090c29dc0a70412117154294429c10368848508d82e542578143623fe0b94865c60a62279c1436060c060d0306c0c1c0668047fa40a60d6417290cb8c14c44f38286c1834060e0334017581996426b46e5a37390dd086e606e781ba41bdc072c070f01ce40df8048060ef229aa0da41e5a0a6417290cb8c14c4306030681836060e83590eff078581e281e34077a608e2286c13ce7abe0b94c23847b581ee00f208a1b04f3908fc11fe84806123a372d1bae86e60376038381c740732179c017710c0cd8ba848a42220f610401423b03d190824846a20a18f3686f721be50dcc0dd606e58397c1c7ce2fa84628fab83a5411c608121ba40c08060625c305ca432e3074918b6062e0797a286c13ce420f2112023fd844442170fa3421803e8accac167441640c51366a0803048246fb81c8409228b660497056ca10a237b90dcc072982af048052b9237dd1b9e072a82af0dcb46e721b981b9e0dee0396037ac1c3c072a047fb077914d407aa60ab832dd0fa2b32b059d032282b048c4f431421b711b748dbb4f7d030b80d0c0d0f0344868c81a3c0d6706df81ae41b1e0692047725a810938067808fd812050b9284895b24a1108401885e1151d048245c7a2528a98c1a610d348d37434301a241a2e0dab06cf01b89e50c17290cb892fa20a62183018340c1b0307019a00bac0ccb03cb2286c13ce41ac46e5a37390dd086e606e781ba41bdc0e1e039c81bf011fe848060da229a8149654c6090489db4d190251c4b66864e0553816f1767506310db08d1706939065114d441914200a37b91bde86e606e781c380e4209db427621120109c04594209211040a922b5e11fec15e0901418e437481be011fe848060af418d9c808ccac7cfc12090c50c16946f7237bd0df086e606e781ba41bec070e038801c841cb6417702e422e3d16cc049142530252c4edc100514d40a6e04eda13b1109c041244f701ea10a920ad7498903cf90c69050211fe848060af03e7d16742465032b21b710d0c0d9b06dfbc0d8200a11d84ae4841246fb215240832dbaa0b78c072090486fc070f895c813b69a3204a3a5b39c85b6f786cd836fcf61412090cb88a1b201e216a816ac079445c5a279e090c18d08280b8cb71cd0cb74627a18a1184c0611179babca80cf012476c7706e98239396e5cf08e700732086861010a36ade06c271e07cc2c1e09041ba41cb60e7f08069d908240a1169210c044a0244ae5f821081e3f256f388d1cb73525208e21ba40e3cec761cff0386080285ca471d238f91c7e86e606eb01bb01b960e5f037c81c24082488ff44278a41c4d3c10050b94856042b0a2aa80aa805481b48841289898dd79c7bad494201a873e473fa1b980dd20e3a0398b8bb84d7010050b94be32442b0f90c807640e0453f815001d4c0ed707ad81ef81f0c0f8b058382578157c8e3a438f21b980dd2073e0806b50aa021a1a048052402d097d0257a06c437d9720e1bf2080084014240a120980a84038440f010f810fc0440048f0247c1d6e075e058390284280236c646d5a1b590d0c0d0f0355102dc08b28886022204add0912883f05230784119acff0a0800848142e4a1729112e044a022a01225785a8518041501050137cb427460f018440b580ba65c76a44ed0bd80548696904004240a32dd17f61e3f46cda1b391b3c86d043430343c0d120d17034e01aa40d6c0dc6069f035681b140d9a06e5035fc0dc20d1602b10fc1480d888970225011500912bc2d428c020a80828249f44df24080092c89cb04e7030780cc485ac0299215b10ca40721433d2373c0b6c0e5a171704004240a116579c688860222016d8102c8489441f8291809d089d6481101364136c0c2e0941a782d15ee8ca61dad2337d0b584416080284824230011841236048e03ba03bb811f68b07050d81be1210495274374816c80b84e2020fac0ebf03bc01e381f7407ba03ef3e3b9a92be378a6d2345929ae43f60d023f45429c829d80d080d062014900b4804e8600085c94da8348246c90d0c0d9b3c7f069a5f0e90f982c101001090285c9461f8fde87f8e3fd2022ca1120112e044a0244af0b50a3008260415010507fec14011b63236ad0dac990a5a13a1a181a1e04e404e5827380b5806d2035504b4d20400611096aa2e99665a85ec032082f9d0b6c054c05c5a1cb10dcc0e460735be448200a32dd17ec0bfb0f1fa366d0d9c8d9e43430343c0d12069c035481ad81b9406e1024b2408009b885ac094181989139605324329019e90b6c0b8b43962396d0dcc06e906e581c7808248aaa0ac104004240a110408a8088602220f0b50912883b041f82919fe1c19711dfe0f0b078d26a29fd1030fc280210b90ca6adb1909b209b604d7836ad0dac8686068781a780d581e1043688371c79c689d642db0431517740630066fa17910b58054205c5a39691b9e0721039a16008200a32dd17ec0bf705fd878fd287686ce46cf21b410d0c0d0f03448345c0d6c0dc6069f035680dc20d161e71a408813ac84e842db019890c4004d902992329819be85ac05c5a1cb11cb686e603748372c0df0071e7d9304004240afd7908a8088602220f0b50912883f05230fd9117ee0bfb0f1fa50ed0d9c8686068781ad81ab404e8426cbf468a00865356d8c84d906d7a1a29fa74100109028459444b811280912bc2d428c020a87e9a14011b63236bd3214868a04e581ae1fa3478fd1b368686035481ad8493e89cb0bed853282e5219717d888bf60300078fd1b3686ce46cf21b410d0c0d0f03448345c0d20069c035b034f81ab4069a0370834587d8c05821f908fbfd0bb40c1a060d819a47dc40a1b022ca112877688826785b048142e5232dd0cb88bb706678fb8808b288971e5ea12250b5805ae0495817210cc4872c472da291c0dcc06e902992372c1bec06f802850142471aa1e660800b871444d0108008b28886785b040142e52fbd50968096a077f8d429143606e9070789a68200212057dc40459444b811280912bc2d428c01050092c85ac02e421cb11cb686e603748372c1cbee3ca080084014240ae640110c04441e71a2059091285b6041d820fc148c0b8f427421cb11cb684d9037301ba40a648dcb037c01c78141c04124240220dc2b0c12097d781972280210b9087c846c829b436c646d5a1a19f57c16a816ac0f0b03ea03eac0b8c8b0703962396d0dcc06e906e58397df19c1001090285ca432e230fc0d3c06ac0369036fc21ce86d64687834e80d5406d106e38f9d90882399004430111079c688164244a16d81076083f024e029183c20994d44eb2160819ac0c26028c826bc185c10c545c7a2ee80c60072c472d2337d0bc886e606e7816b00a840ddf072301cd0114c0af7460d81859c74c1001090285c942e5232dd0cb88c3f022ca1120112e044a02c101225785a8492028c02098105404140c8524080137c849642720273813960662460f018440b58332d4675833b8174c85c842db017b017ce872c472d215300dcc0dcf0723039ac1bbc07210447815b118360c3e0af90c0f075b03b9c0f120f6a03e103e9c1f6c095e05838d4941436390b1a852d3180dd2071e717d3e2743ee21a0427ee8dab436c21a181a2e0698069384be9cb74f8881f1c0ebf03bc02579f0ccf87112ac12fa49c621a6923de78fe293493770f1f91b29f098526926ee11b24f1f82fd9f05c255825f4938c434d22fd80d120d9e0f1f81f59c9d41209196e865c432803428765a3ca0450f82898144e074e074f81da01dfe0f5a07ad83da81ed60f6f03dc02c1c12bc0a1e1e5a810e8181c39881c7ea1e410dd20e5b02e422e3d0b5805b61ec10f6dd112e044a1ee2214c40a540956097d222a8271890e0434c21a650d348d37441301a181a1e0689068b8b10d0d520dab06e5036780dc406401ee4031390cf449620b9290c544e702efceff412052934badb5cba052ad0d208691452b81a181a1e0698069d0f2d8244c17257b4a0458434821a451a4e91b243430343c1a2e069806cd836fc0d5406d8097d04cd47ac6e6ea0b928886022204e317b208531052d04be90d3086860354836981b560dc61e90217b80c048bbf0308826e91394313a080084814a4d2eb6d0d2085290343016f01a160698034f01ec1102c9e11091304004240af55d0d2086914693a46c90d0c0d0f068b81a600d3c0d9b06df81b901a7406aa036c04be8797a13351eb4a221808883cbf785b040042e4af57c785a883f0f082309820408c4e45df90c58200232dd104c082a1621a40800c8011170cc5040042e4af3757a868a5a097d222ac08ac0698434301aa41b4c0dab06e30f481107e05ee1e16a18091054403e08008481465baf3fd0d0c069c0354836ac1b8c3d10022ca221808883c2d441f020fc7a4004894523025191a7c86a0468781a280d9c06e0035704cd42044102344eb2198909b209b61c3310c582e4a32dd0d32869a469ba343c0d120d1706ad036780dc41022099a81989184c051975770400465ba115008943cbd5e16a1a651a6e882604150343c1a2e2c434810037280dc40640223304004240a342c0d30069e06df81b90266a3ce3422a0225c08943cbd4244af0b51a7685180413020a80d142c4346ab0190009b889be44e5827380cf44b5608008481422ca221808883cbf102d04004240a500421f212fa1e66a1a180d3c0dbf0873a1b591b5c8d0f0344834e80d1cf31208008481468d81a701b5610e743702343c1a7c3cbd022ca2218088808664244a20f9a4f4120508a80897022501225785a8518046504969e0d0ed2514bc0a5f1e54a1a411a4e8686068b8366c0db0140776a908b6422d2e5b9738039e103430501c1b563c0d0c5105ca5e4c22ed8176e075e077702c1c12bceb9a0b04f2421ab48d5e46878345c1afc0d8b02b124b18200217250b948cb7432e21f910ff23b6642ec81768181e060c060d0306c0c1c075a075b81dd00f6807c107db817500cc8095e050f0f03110ac3c4f434821a450d248d2743430343c0d120d17068581a601b360dbf03550369c0db014da099a8303871f839695d118f0b9784c083b1d218ed510f2cbc2d5dda020a8204006624f08230d80bdc0c4e4308860282002172578340c0e1c7e0e5a574463c2603cb2eed07854bc2e441d8f0b5110c082a022ca14a814b412fa434c21a650d348686068781a240d520d5a06cf026f92026861102f70ba69cf3840182002205928ae219a21f210b9097d0e90c22cc100513ce3bbe020921320134e8e0e438421b981bac0df6037cb8d58a6d2342d0d108d16434301a241a2e0dab037081b40266a14071010aed4065bc1209774a3c015a69a372d0dd086e6037481cb00df8425221242e3e1f7c87e65dfe83039cb5427bc77d23bf5045b21169088239e506073bb4865ba14c425f48698434d234dd0d0c0689068b836ac1b3c06e276a70bf61c7e0e88c77c6bb49452f39fc82002100576ce39fc42950297825f48699434d234d91a1e06890345034681a8e0d5a035a036dc0d1006b006a781b0013d6056207e3a3fbc0fec0fea07f38eed80f2c89e71ddf010491076081644433a1f86e5a54c50dcc1e9f0aa9a3838196c89fa09a93bb41dd887a88200a11205130e7be08008458444302059131624bc48900408810968a07430c8239832441a411a4e8686068b8342c0d300d5f035f0366c1b7e06d802b104cd41f8ebb5445fb010e876ce0fbe5c7e01f9972d289ef1d118e85c13d63a4307dfa3f391f9e87e947eb21fb11fb68fdf5db8027b81f8c87f243fa23fad1fdc87f843fd23fd91fee87fc47fd23fed0ffc0ffe07e5218807e5c1c410e228712437301ba41bac0dee037e01ba9b3fc10e9d4fc10050b94bb52453f815001d4c0ed704af0d4290dd2071e021d0abe87232391d0dcc0dcf0396039f8ec84e89dda6ced40314425787326ebf2744e496213b48a6713bd0cb7434824d9d0d0c4b520b92bb1e429884be90d308699434d234dd29648686068781a241a2e0d4a06d5836a80d100d9e03710501c283624c343142313d0bc41ec202f80d94030e412090cb885aa05ab03ab81dbe0f0b03df01f501f560b07050f02e290e58b98c1cb7095e76390731717d3b111d82a21d81d1e074e03a881d681d7438025c4e02fd9c7bc10050904841002088118008c2091b03ba03bb8160e0a1e0a6b047e8200a120975f2881e040f824781d6e075e058382878087436b371fb040142e52ebb114fe054007ad83e181f160b071a8521ba40e3c0c0e0abd05ca432e2eb6d176e0ccf0583828783d588e76439e21b980dd20dcb072d8d34c0b908b663d55048242e4a1971750c8cd603400eae1144c0a27077f83dac160e0a1e061301464087439881c7ea1e410dd2149a49bb8396c0d228d2749b3a17211a1e0d1702d60371c0db00cdf462721778862c28780b043aad43c539938387238790dcc0dcf0396037dc1cfcdbb60b94865c5c3b23068183605d4021d0ea8d181c3a2372d53a9c045b211690890ea76181c38fc73b70c0e73e705c9434821a451a4e868606878345c1a16069803530366c0d5406d8061301464748609be49b3a313909bc8bbf086289aa82e5232dd0cb8b9ba42ed0183018340c1b0307019a40ba806640583828780fc887f91ce9810e8181c0fbe5c7e01f9973b639fc43482349d0d0c0d17068581a601a8c06a606af81af81b360dbf036c01588266a066247e3a3fbc0fec0fea07f38e5a513de09eb1d118e89d74523a171d2183efd1f9cba4a5cc3230d83c3884da189d09aa1d1ca1f890fd487f107eba3f787ed410010802848142220221809128816424e020ec2a62104a0802848247e7a1fa00fd287e047eb21fb17420883b02092372d2a6286e604a581cb05c7ce640741ee87e0b928c4f4314230bca0441524283e8561560b86f99cf48e8400fd80fd603f483f3c1f9c0fbf4f3a0223d0ddc8dde43730373c1bdecc1274183f6e090288970935b9868200a1e591354147803f121fc40fe087ee07f301f851f8c84c804f7210490e248dd60dd508b6422d21104089039f342a48e7940ac2932772d104015cf48e5d109381531020922aa80ac08af6497e0e3a8200a20ec0824a8982a63141f42a4837bd22942b5e0dc286e243448345c0d100d37732104f40f3e87aa8196cb85a1cb4231fd0dd239be738c933546dfa1b850dc4868603448345c0d200688069b822d97320116a6dec08b6422d2e700280e36c86dd10d9e436821a241a2e069a068b3990824121725196e865c5ccba2898144e0eff058382878087438fd5cc401ba40f208e5b0a4d24ddc171e86904693a16d80d0c0d1706df81b900db0133503312439d148e0c36033d2313917b65022732605821a630d28dcad42c1c143c043a292f04004240a1110110c53220dcc06e906e58d34dc7ec10e813ceb5f2196e949a4348234990d0c068a06df81ae08d54100109028d9e436821a241a2e069a068b012252108205a110c52ae1ffe078607bf04de80b521f26116c845a422202218a664e3f072080482437e0396c0b908b8f45b3012453d54094a065b223fd18fe8def46e78e6e9c73b8f78200a17290df00706070781cc40e78365e447fa1771196c89e705eb02699109e265e3a6e85816a4b0fff1c9d212c00efc078643c403c5c1e368bff03c122c1c169e043a050db92287ff8e484725c1e3f09bd01e381f7407ba03ed21f781f348a1b72490fff03c083d681efc87c103e201f1917fe0a1b07bb22c1c0874390b71ef0fff1c8f2e4387bf43ffc3c7e137a03ed22d3c7cd432dd17fe1e3f47c7a366d1b3c8686034481b700dc21d91195507c645ffb885829c829d8201a873e473fa1b980dd20e3a711706e9073781cf1c78c12090df80e5b1a6905c8838f34cc85af82a3c0b90856149938e5b85838d3186a14b525037481c79c5dc31fc65b419711a0e06820cd50ada5c74a1c8125ae40360b90911115b5352571150cb746d5a36b90d0c068906df836ed98341205196e866246dfa1b890d0c0d170348034dc284e22da1434d9fe0b948b5f054782af92a7c0aa702ee22c2c17962c6a1b5686d646d7236bd0d0c0d0f034481a280d300d6606dd81ae0497219520b94b88a1483810050b94856142b0215200a9234fe0bb90482437424a910dd20b7e037e0e2014d1e12460904b4d3437424a910dd205be05bf387d837481ba1c4541a613b8486863b731d37437421ba40b02d42a69a68b07037421ba5a85436ac97dc1f1917fe36f76fd50a1705ffb4108c6c062882c10e1f07114387f437481c786f1e769a71081006192e1772184ed66a0c240b5a0acd0b4f1eed086a0437041286138c4e8374b6a6899e065c872d84b61c3c41bf1b6041ba1254886e902df0da688b2c257828bed3c20dcc06e906fb01be1c2fc2268186e15c608008481422d222d9110e088a2991048148430444045b431a866fc4cf8806c44fc5c7410056d38172a0c20ce720990104a0b4cdbe60904865c45130289c29e425e8146ca002080089e61c0d04374709a38121c2022aed1574854404230816829884cd51b7e86e243430345c0d200d77069b822d91574888a044391269c1624be90d30869a434301a241aee0dab06cf2b5b829884cd51b7e86e1434301a240d200688086e845a873b01cc9bf5cdc6c22d4e0a159aa8c1f404311f9703f0d7746bd27e350d0c068906cd836fc1b5c7b0a08008abb455d21518996416a1601480850c240cb743442b7fd3fd486890617a18782e4a32dd1aee8d7a4fc6a1a180d120d9b06df836b80c50861003091f3899753480854d9048854d8ba68200212051ffe040604070203c10ec0877021e021e809100e8b074781d380ea207560757a1d681d74040204038121009e2dfa620f6dade65d4d07e0998095e1ba28df8d0a623202266b37cc1beea2cdc6fbc0b4f1d4f05a8459337be42ac8286c6f8237ce4806a34285f340ebe4755216780e9885090c7286360c58ccba86f86d15a13ce074a5b7e078716cae06861809236ac0c2218a26d4cb2ea66d511a4421882cfdb8dc3a9d6f1cb7b9468501439b16c3af96f3237aa04332286c1a36868e5b7ba1a180d1209e706cd836fc1b5c10e70e950957022ca1a410d248d2749b3a1a180d120d1706cd81b501b7e0dbb036c0313d21ce1ec26e130539053b040350e7c8e7f437301ba41c741da642c10dddc2e54dd5c6ec68a6a029c829d8201a873e473f239fd0e80874143730373c0dd20dd60376037b81bd60e1e03740385c1bf63774223b3534430302f5c2b0c12090d208d2743430345c1b360dbf036c0313d21ce0c2e03a52ccf0135608ff44eda251d450c44750d208d2743430345c1b360dbf036c0439c0e9489e7050db6f7868501438223a86904693a1a181a2e0d9b06df81b6021ce074a44f38b6210b0406e908b2ada79b4d421586e1a37111ba0010e8753cdc716e440ebe468501438223a86904693a1a181a2e0d9b06df81b6021ce074a44f3874dd6d4c8dcb46eba1ba40dcc06ec073f839d80e64107b065b219696d54b8020b3c0eaa4e9ba1604eefc18486cb8198a223a869043492349d26ce868603448345c1b360d7a036c20e5899aa36fd0d0c0690223b0b3705a782d1c27c83a9e0b928cb7450b8dc08174c8bde0617b6ec82e4a32dd172c05e0030e219d832a4146469628c263805366109010a1e69d132ea666f069043492349d0d0c0689068b8366c1a9606d8298d35060b910662466b8654837301c8056bc1725174cb6d203142313d184c048142e4a32dd174c8c2f02f80266d1a948d4b434301a241b7e0d6f0331214400a2214ca08008dab46d721a180d120d0b06a58266d099c898a27f1061104b7916b83142313d0c224316171e85be05bf0da68248c16f0171e872c472da1b980dd2073e039e019696d5432da0cb4b6a4196d06e9072d839fcec841be00e7808ff432d2236c0c802c9a0b94865c432603269a4ec1ba03a6eb6220b94865c431d018e00bb88c970cd514bd09a034cc826401325a4a473ac32e439d91cf686e603760372c1bec06fa4b732f9a201b0dd7498985dc834c2d9410d0c06103a2d065c437e237ed0dd206ec089c21d058c54415924fed9561d960f4708da8f4a9b3104808685040350f8c873e473fa1d055f3406e6037481bb01bdc06e806fd812016cc40462660704004240a11c0093ccaf6084c7ab613d6d8f61bec86fc437301ba41c1c0e766cbb27a6090504824f53811a4248c383c0e62afe61a4e9464468b830bc0db0313e20ac927f3c39040042e4a12c812cc76ba0b02765e0b928698434d21a180d120dab06cf1ec88200222d908b2841e113d0582482304004240a14a80a480489443b810f022cc148828241ba0e9bc18d032a41be00e3cd3f60904865c437e0396c1cfe0491497f05c685b384918278b62c82ee215202b0c1609a74417250b94b60c467f029d81a14100d524c23bbd0e7c8e7f57cd02e58177406e6037483b6d1bdc0e0e037401cc445ec048042ee2863d48ca1277082201959134ea2e80302076c9acf8d8201ddea2f66b6905c943280d6856c0435ad099ab5ff82e4ad7d914be249844f383b1d28020ba648628313d1b5686866b770a860241217256bb0249859750b0080d001335447fa36fd0dc086e143430343c0d120d8e036501ad00d920d9e119ba2e9918be237d08468124511d60ecb51a98edb82e4a279c1d8e940105d3243146b7686860359036380d940dab036c8415821968c4f4886a1b810d000a56052d8343c466e8d5a035a031b96a001df9426c04e986b381b200d98237d056d8160469de8f8a0d02246654822926113ce0ec7430cb4db82e4a36fd0dc086e143430343c0d120d77035a03678156ea37d174d076c42c1350382e4a2e581774351602c0b59984458ace9a930d4290dd206e8037c0383c0e62073c1a9a01db16b068681052b0297c266a8eef4370241ec0cb48d0f032001ad11c24d5486ade8a8a065bad4d91b1c8d8f43430343c0d7406c806cd836fc0d7806d6055ba313d20b01ec2116d105b9a9c2279c1d8e90ee0308818a11b5686d646d721a181a1e0689035f01b101b1e0d7a06dd815886ab00eef489c2317c151416260cac9277113229194156e889a154d06100543818a11b5686d646d721a181a1e0689035f036181af40ab744458120111fe8acf55a8216b0158c85c8454d01cb11db686e606fb257295fc88bbc777c8bd869703bbe080285ca43740383c0e3c073102ee254f90c0805604557017e40824841c134d1d37437424a910dd206fc073f8d41489dc34ad0d2c8d2e434301a240d140d9b06d7035ed5adc2be815fe076c421d0d40c1dde86811a8521ba40e3c22f61a6534ce837e0396c1cfe113b45c7a1209697619720874d3a2092288ea082505c942f92384855704129a698120111fe846966550482432e21bf01cb60e7f089da2e3d0b6005b1697334d369d10cb747ff82c9d0b248cee16ef0c87054f0b27824125358297a34cc4240223fd0dd206fc072d844ed171e849804a50491865ba32e8184c187818970aab02ab01771152c104a69a01006171e8b6625b30434021b041286330d2cc65741cc40e78d2ae0b9485420a9f017710904865c472fa1cc50dcc06e9039601bf01cfe113b45c7a2d980b64113c09230b0f42c4a16b018be45522698177223404b9669461582184c137a0bb88a96480f11fa2817081644c50ba682e52d28c49e48cb642b02158517de05ea0bb914210b9505c9432b232b9190e4832148c251a0bb88c6f0cd5048143d701db01d4e12260c680c8a195530cb2bff26470bb905ca44bf025fc5b6617721a2e0d1623cf04824f55045950dd206e8037c012013d7834655a41264a0f4b4120952c412460904b3371a2b22be822ca86e9037401bd00df00480447fac59d0d02346a1a35a7a9c09228df6437301c6052c414f209e2d19e09048a66025228c782412d18c0a7895773b8723e102412c32c15fe078203e503dd81f2e076c07538a5880922849c673d040142412d07c1dde07b907dd83c6c0f8c342957cd0d074685e049146fb21bf10dcc06e906f7038a80e30072c03740120111fe84760209211a868708a6602c09185829e2d0cc0cb88a3e433a1343832e228ec0cd48b7a32a108eb05bd823fd25e68dee4373339b9865813c5348c12051b5686d643430343c0d300d3a263b0d86159f068102c333f08241292ac68228dee437c21b980dd20df6072d8124516f60b5f0b8d10530803040042e4a32dd14f6053e07ab81f001eec8ab74fc6a35dd1af48d7b434301a240d140dbf06d701b78e3543d3d2b043e7a1b7e9df2034303d2d0db8cf3613cc10c20c61a313d493c18720a081ea60b928cb759a80cf6d0ba205d20315031580cc0075c07cbabc9c194e86dc436f21a180d140d0b06bd827983fd8630e080085c959b88cf39096204b204b30259c1d1c0efb078781738326e763e09e2cf12196e8cae432b279110c6406422501049c0923083e041f8a0b820021725196eb39a11b78c32c67588a7b029f01f001eec87bc455ba63601aee8d7b431421a180d140dbf036f032b90cac8cd73b23048256d708b241d4e05810ecb84595092286e9024e046400de806f80240264a0520a236a0c24a412671c120a09048e9b07ab83d9c0f5caf2519b92cdf1671608ff46f721b981bec070019b484918200a120911d604760248a37d90df886e60374837b80dd0048042092118808d4aa7a080291654eef81ba40df00480447fa118808ec1024553d177961ad052e02850142431e207a207a38cd690dd275820b9488eb05bd823fd50a48dee4373039280e52073805850166117de0ae70871064e8200a1ba00df00480447faa419619684760209211a83ccc1001090284080204822ec08bc08bf048781dc81dd4040403b622cf86680852e117aa3188278a2ef876dac1d848ca195a0b948e0f0398876995e70785a0b041165437481ba00df0071e039881ce80900b31f11ff0c4f493fab4d859d18d88200a120911ac1ea702092124508500df6455f21b98162e78c60802848251f08765c0922894a0252023a82aee8b8f420921cb11cb48419041b8465c0dcc0dcf0aab82af9193c0721056ba46e40aec778a0cc48c860ca928860905040042e4a29ec14fc07bc479ba18d01674ab0a080284824248a37d91bee86e606e7837981bd608da440b88ee83dca3d7d0d020b3a553d04e1147d088b57910482465ba122809243166467f81a000d020a56052d8297c0a60319018f9ac8101dde07b907dd81f701e360ebe03e3019891b7e86e04370a1b890d0c0d0f03448345c0d640d5a035a036dc0d100d9e069b8ca9c1f34b2b9437c21ba40e3405826577045a4fc3045994658a3f829e41005090485ca4240223fd119e049802c105144227684124374810a00e3c073102b022af90a904b6a0ab221505865a2c785d5c2f9a181c8161864fe328703d0a11a009008dee46f7a1be10df286e606e781ba41bac07100713839b81cb6070802e52afad65108bcb04bf84d496e90c7b82e4a172964b48c5f031b02e990bd8327b0bb904824497824d80932c8060cb8853c5936a37bd0df28dcf06eb03a180e10326e0f17019a90a4c478a64b8172a0802848242e52120111fe88cf024c011d85ef2041246e5a1ba10dcc06e907070978d3c5c8bca02f484d48200a1209647084620467824bc5ef2053c5921023fd08ec041246e5a37390dd086ea43730373c0dd20dd607070382c0e54072664290dee437c21be50dcc06e906eb038281c940729038432148200217250cb8848046f7237bd0df086f943730373c0dd20dd60705039280e520e86072d81c203800053c590a21198102cadd20335219f05fb8852607ab2236c0f30898b0505ac0540c908bde49df05ca432e227dd096c04d048df013510bb88bca05e5878b80cd4867c17ee2149808ec265e0b02c7d212ec205a269c36fe09008def437c2373c0dd20dfe072d8700049bc12090cb88936028f04c782e34a32d6c8412091ffe0fae03ec03abc0ee0078603d903df80fb4933546dfa1b810dc28686068781a241a940d47035a01a201b3c31a2079dab00d119e092f16bd814f1635607c958db8b3ad11b631880200a19711ffe2dfe4607020ec109e047604d3a3d391c1c87084373037580e2c0738073d019690c80067c0505a293d193e89c702f6098e8200a397d0e6486e60376037b81c1c0dd7047fa1049109e0c0e134f0fff16ff2c69d5d5cc69259d68fff023b01f390b3861c608d00a370240237b91bde86f8437d21b981b9e06e9037601c401cbe073e071381c681cf62bf00a790fff057d0c5bc0fb48aff18c487c9831c866a98c0ac0382e4ab7cd498694da04c50133909722e9a08028482446781260125e2d7b029e2b1911cbe8732437301bb01bdc0e3a06eb823fd08248428485528cb146f0b6400a78a8fe0240211a461680aff1f350482432e2c34114cc092f049b028dc1474051e024c812011bdc8def437c21be50df486e606e781ba41bac06ec06e5839280e520e5f039f01d101bb40e070390839b81cb60708071f039ec0cd48ceb1882a13c40b94b139457d0bcad0a9205483d953135189923ffc62621eca1ffe07d84583a8cb989821609465c10050b948fff07d701dc00f0c0f7e079dac4794a2c8c9702ee23028196c85ea05eb02afd1074901e0b928fff03ed2142862242b3050c7a36ed172c06891482236b898e4c4190b800aa717e1010050b948b2f42cc2326c08ec05dc57d3841287ffb07287ff8c3b538000fae03ec01e180f640f7e079da1f2509e20aff18790c3740fb4864c032d296790b8046221ffe30ef059f07da832601619868c3ffc61ae0fae03ec01e180f640f7e03e723ced0f9284f1057f816701ffe30dd15fc87da82e4a1428431e8b960f2723099482416f82e343c1c1f1e8f5f03e803b6d164c7a302e54b7b55dca3071183a2c314619007d2459f0f8f9863016707cd41678a9941209617684980240237b90df086e6037481cf80e34c25a0b0428de02e4214f10e5886e6039f30958200a120915f428de0a28814f151fc0480447fa233c08d004980209244ed0b908428021301ba40e588e5a438f01cc41cde06e606e781c280e1c0716072301cf983c414f108028482583b8120111fe88cf02340126008d22dc4421401099843c3af916743aaa160e113b42e421ba40e588e5a438f01cc41cde06e606e781c280e1c0716072303a194ee4160947f43bbd16743b6e1ffe07da459d07ce87ff8bab85f342ff9423b0c0e40a78b06603ed2c1606036bbc660ba88cf024021be10dd20e5b180b019715faac03e0cb8af1617b7219a916cebdca0cb888cf0240237b91bde86f943730373c1bac0716072501ca41bfc0e4f074301c201c7c30400527a19f019f6300f42c302c2980e419711ffe052603352bbc56068afa05f9d071a578a21ba4119e06f80901065c47ff8c06d119e048046f7237bd0dcc0dcf038b039280e520dfe05850c0841e548526033522dacddec1971138e0a4f433e033ec154e2cbe5e2c2f955edd257209010c270445b00682c11b628240a4add11361226196e866249419dab832e2c011198c2f164467812010df086e916f4300589b3845987ffaffa832e23ffc0cd4af6e4467812010df086e9072d8b7485de21f6a0cb888ff46f7237bd0df086f943730373c0dd20dd6038501c380e2c0e4a039481ce01bb40dfe070d0393c1d0c071a072d81c201c7c053c57e8abf585fa8865c4663033ec4bc6859942d88b0a832e219f05ba419aa1e4c8b3e0f310fff03ed2bf15778c10050b94865c43352bdb916d4093757ad81068971cbf04154e059a42c30b0a832e219f00cd4af9544678be8016142fa3049ba3398154e040142e5216615f4e05dc45f502fb80bf00a4f455fa158108380aea04e3026ac4ed41729152c083a45e70abf8200a1068237c193a0b948b6a17ad815280bb88aab5edf073e527721b9808ec0dee11ff040157c2823fd1bdc86e606e58376c0e2c0738020921558149e85ca4228819390bf010aa0802847602092372d1b9c86e606e7838381c5c07390527abce0327410050e848e8643730373c1b960def206f0401423b016596f0c2fa855fc10050cb8af57047fa37b90df086e603748372c0e7c0e5b0209219a95ba40fff03ed23ffc5eb22dd25de311e9031e058e82ab0161975cc1005090485ca432e23ffc08ec041252770372d1b9c866a43730373c1bdc0e0e039601d081c5c04804527a1260268607da459f01f255e7005dc4303013510bd20bd619d504c920790cb75795019510db88dbb434301a241b7e2f2146d70198919de313e2aae2b6a196e8c861284066287dda2cf87cbc1ee5167c1eba0fb88b3e0f9505c9465ba366c1b7e06e405d321989185e067a55a6893d87ab419710cf8bc4608028718481d871a8200a19715e0608ff46f721be10dcc06e906e581ca40e340412429e233ec9424100509048fff023b010491b96a4ab03730bbc11bdc072c059581201093005c603ed22cf8154e1f26167c1f260802865c575ca1b981bdc0718047fa14f108ec0cfb176704128200a17290cb8ade316f48b83c5d4aaeae17600bb1d198c064c032d21961179605dc540c82fac0a788cfb17670104908ec8de21b9c86ea52558373c1bac072a0393134482e52b7d95d64065a432c22f2c4b6c177208028e76473da1b980dd80dcb037d10378200a372c1c940729020922c2808ec166a0b948c9a165e0b9d42ee4397d0e628732437301ba40dd80dee037e0375d2dcc10051ffe07ce572d0b7d95d02ae8f473b239e91cf686e606eb01bb01b960e3e037d0104911fe842802ce01f25180cb34a0b948fff02ce01f25180c065a45f7817e05d042bf94384a1bb01c7eb34a2666397e0b948fff17398b9d40bb8873046e781ce4193e059c032d230383e4c31bc5b561962080285ca47ff839d91cee8e7a565e01b981b9e0dd612cf0965c1cbe0e86071f023fd082485dc48f4810a018de0cea42ce02f28157e1f26080285ca432e23ffc198c2e3b473b21cf11cf48e7b437301ba41bac06ec06e58397c0e340708037d010490a7888ff4427810a00cf80cfa02ce01f25590c05dc460509a7970a010050b94865c47ff8b864090088ff4234011a40b3807c95711a30280cb48cb6433e017a80a78adc4438d210a00dd2071e157f05ca432e217711cbe86e6038c01cd80a788c7f033e0658832e21be14b3c86e9033e115787ff8325c0cb48c0602ce07c9824121261601cb7ec5bf02df71700046e96fd41725196e8d6706df81b901416866242f8067a82ce0eaa8a3705c98200a104949a2b5d60b381f420b383c9e1a1e347e0b383d7e0b383e7a5ba2b7621eec859c0f7904004a6d020590970133a0ed8859c1db72bea56f1ad8696cfa325d2db4233d601c2d992f1c1729149e89da42fc10db82c0ad9082c10f978209217192202372e1b968dd7437301bb01c1c0e765ae1065c5640a19a908d2073e51ba848085b39343832e211a009008dee46f7a1b981b9e0710039f0389c13dc066a431c89fe8200a104924e223ba09028cb7434c01ae80d900dbf0372012250cc4852105b7819e90b28861a0aa50401437501c20082484ca134f05c945cf863c03e54b2f021e40cea49a581d091d0c86e606e7837d80e700def165f0480824121971198c28ab433e033dc0a78871a471b21ba40dd806f8072f012010930171a0904a8de029e2a3f809008498089da1ba41c1e073159a70fff07d701f601d5e077003c301ec81efc04f116bb014f10e30871a437301ba41cbeb352147eb5be1b968dd7437301bb01c1c073257f30401424123ffc580684620467811a009300469079dab44d1cbe87304398a1cc90dcc0dcf037481bb01bdc0e3a039b039d81c3c0e2e039c81bf01c2c0dd7047fa104911b6042812b9020ec0f9c8f4e45078b51515f40aff121507c982e5219715a788ba7169fa19f1209cb205193e0c6f596905ca432e2b4d90cf80c9f45f72ce68240a1725196e865c47ff819610cb48c5f063fa331819ac0a4f44e381330181c07c94bb90a29530e206624647030bc19de2cda4f7902e990d120a8a034d034fc1b2e0489497d02d7859c4251a0cb8ac64164e23318599aacfd083d819691cec8e7a473da1b981bac06ec06e5837a81bec0708037d023fd4ae4289a134f040142e52326817dc2cf102092372d1b9c86e606e7837b81bd6a40e59a886e9070b0387c1c5e2ce6047fa1be50df48dd603762bfb8200a1098520289ae13570b1646c72363d0d0c0d0f0685853310d78a40a0d480d6a3dcf0481434901a6945ccb34465bc383c0e78afe60b0015820d109fea4344818690c3c17290bb88c6f165a2b2f021e40cea49a581d091d0c86e606e7837d80e700def047fa95c864fc10051cec8e7b437301bb01b960738037d2c458200a17291ffe241752cf0965c0cb086e9047fa10491cf48e87023b010a01bac11e9067521f391c7c0c1e05e502afc0c50986b0f93040142e5219711ffe2c81467d019f058e82c77047fa1f2549fc04124427810a0590c05dc4605019691cf48dd6038409a78603019690bf48e7643730e6682e5219710cd4ac71439f239fd174e06e6037481cd8abc43ffc0a4c11b51e5506fa55f8a1bb073dc10050cb8866a439f239f91cfe86e606e781ba41bdc073903740b11520bc3ffc15f42c39162f82bfc3e4c17290cb8ac5646030b10d0cf80bef033524d082b0410050b94865c42ee230285886867c033521cf91cfc8e7f43730373c0dd20dee039c81ba011fea432193f0401528b0196949fc08ff473d2104908500dd6071f05608200a17290cb88fff066302bfc0f92ac2843a123a190dcc0dcf06e5839dc0824abf3160b05dc8200a1729583805dc46030b05808248dcb527f21b9817de0e3a0ac10c0a15f9a47a41cf4856146eb0e3e8200a1729155c0c0602b0238e91c7c86e606eb039181cae06f9073d023fd0cb48476021302fb80b8215f209008dee437ca1be90dcc0dd603760397c0e100e7b02e5241ec46a4065a44d3a17e02ee431bc181432da57d819720cb8abeb431c819a90cf8436e13dc27fa1ffe2af30240237b91bde86f8437ca1b981b9e06e906eb0372c0e200e46072501ca41cae0e5f039f037681bfc0e27073703a180e340e3e029e228fc578aabc942848ad707a741aa84df43c6d5ad4309c0c5092d109bd040042e4a3ffc576a84b102590259812ce0e8e03b003bec0f0c8f0f078b017383b1e3c6e080285ca432e23ffc56b4ab5c07d701f601d5e077003d903df809e22b88457d0ac9c15fe0f3b43e4aae3c126e8446020922aa80ac08abe4547815a40a900b0a02ee217d017d40579457b233ec0b8284260b3505ca45b5816d013dc09fe44fda2f5863dc12050b92865c55a38ad900cd48cd6148227708172c048950c7a2dac08008401449ba773108820686068581a98088c0412497d018441076062849b3820590dac845944bb8343c112e06aa04d509bb87ff833ac0a4c218f47a723ca90c8804c629fb058151fd20e50c510fff077781ee41f7607da43e30a3f915f404f102c12691831422b39250a1b5a0b928cb746cd836fc0dc8124f174d0fff07d701f600ee007b207bf013c4566086dc46dda1a180d120d9b06d7018a1189e8611032e23ffc520890c5066b04554795432b90cac8c67510706dc46dda1a180d12069806b7aacf87ff82be851fc07d8075781dc00f640f7e057f81f2513cc2b014200210050b9486340233032b90db8868606858ac30102c85dc441d854f90a92104a0800840142e5215200ac28bce023302059107604124223083a831a01205195c86dc46dd236ed0d0c0d0f034481a601abe0d6606b78ab4c244c120509048fff02310233c08d004980234824b8559c07d8075781dc00f0c07b203ed23ced0a140634065721b711b748dbb43430343c0d12069806af835981ade048942788145809f484f6429084be8299410010b92a9da55520aa9d0a142aa915600aa8114f60a7e031a032b9234016260b928cb747ff818a818ae062c065d832b91b748dbb468781a241acc0d8f06cb036b809f4858942c4214b016bc8aca05658628831a0777465743cfc0f3c0f375541040042e4a12c412ce6ef254b0058155310481465ba14400a24079a431a1e158200a17290cb8a8de0a98817212276a3e1029e210490e588e5a43748a3f80dcc0dcf037b01c780e620e6f039d023fd0e14070e038b039180e7c0e1a039083a185134042602140a77054d62a6745dd0177118fc11000527a19a9187609da48cc09ab82970142445ec07a24d212a62474d81d980f5c97791ebf05ca44f30a7ad493022c905d38a7cc1d4e0c9e04d5a98882002100509028cb7457d0a3782a6205c8489da14f10824872c472d21ba4147e28fe041d81b981b9e071e0398839bc11fe870a038701c581c8c073e07430236c08ec042602140a8a453b829f454faa142419141582436e21a181ace05044289022f813cca8560b9285ca45cb02ee80bb8a9dc14fa2a7d50a120c8a0ac121b710d0c0d4606b38282d22000a4f44e3813304c74a77054248aff1d4f048142e4a32dd53e8850914faa32282b0486dc46dda1a180d12069806af8359c0d900d9b06df835bc091285044505a2e9913d68be602ca224ec16de10260cc50aff1f1f0aff1e9505ca4887a197109ac85260335247a418542b6a0b9285ca432e2177118fc05ec088002e990cd48d9b466b078b90d0c1e2d060f12b982e52a6d832e410050b94865c477781ee41f760f1b03e30a6bd15f428de0a98817212276853c420921cb11cb486e9147f01b981b9e071e0398839bc15fe08ff438501c380e2c0e46039f03a181f34842602140a439157c856044d5a13590bcc0526402d09e60200a17290cb8a69142c10a3782a6205c8489da14f10824872c472d21ba451fc0aaa03730373c0e3c07310737823fd157c8560438501c380e2c0e46039f03a18084c05e614872177118fc09ab4880046603354a4e422ca86e9037401bd00df00e0f038f01cc4090088ff49b088f8452de29780abba8c88200a120951ae29621348a12453d4e1928130e08da8200a12090ca0295854b10124509381ea70c9402369104c08360ed31675832e237d91bf686e6037601cb00e820b8f42e4216f88acc10050904865c4abb812451bec8df746fda1b981b9e06ec038c01cb01c3c0e2e072381d040a788b8f42e4216f80cd48cd602d80a411520ca93a4a7ba10a0084ca43a4c66236a08028482465ba1228519628de0a98814f1147e28fe0240223fd119e0468024c017212276872c437481b981c1e071e039881c380e2c0e4609b08104947c228f60214010984592290e1348aa4180f388f8f431a0a4113b420cba097d1a1982e522af90ac085e602ee244000be8a4060c0c4b6a0a129a42104c59d63f08919a11dc23fe25f4969a0802884f04ed0a4f832e237b90df09082437301ba419f6073e39d5048242e52197109008468024c011a40b90913b439621ba40dcc06f6073781cf0482e8df6038701c580cb4a8af42fa0a284198c293e0904871a471b21ba40dd806f8072f1e758200aa32c22ca9eaa037481bd00df028c642402a230102e1ebc11b504824497824d8a93c1209230a1246080285ca432e21ba00df00e6f039e0905d08248480432c22e9c0ce496d6091292fa02260459824121c681cb6053c425305c686138222c969c17295156865845d38c7f82412905d4b3c06e90240212612f1c313d3f1a1fea0ff618bc8200a120111fea57212d9aa268084c276a0802884f11dd048245bf01608171e872c472da1b980dd20e46037c02bdd128e23fe09048480427e019611cec86e606e5837d8325012460802848242e4a1729196e865c47ff819001436250813e7217600bb4066803ad017500cc80faf43d429a3049ec0fba4331216a01a142819140d2a121146e23830613018a11b56868606cd82e99191e0f9f5429223ac08ec049146fb21bf10dcc06e906f701ba0283e104a090488ff46f721b981bec0e4a03948124516140b7b0b330482479f2a09d0dd206fc072d8a0d40922a831047fa37bd0df48dcf0376039b81cf60658463fa2d7cf65c120509240c261355862882412172511d6094a07cfa2e3d191e0ba6458385dc87cb412090df00e6f039e012010cb0892f063fa7a9c09228df6437301cb0827ca00c29e4100509048718438ca1c690dcc0dcf03748372c1bec0e6e037c01cf0090088ff432c296d4082488ea0248a11a008d231fe0b928a3f13ffa5bb8f4384e08200a172517bc0c8f0627a3e7d1b568daf434301a280d3006b813e783cf9470627e746fb21bf10dcc06e906f701ba011fe941f486527e0047fa37b90dcc0e4a039482c293a0c10050904847604758124508d0048046f7237bd0dcc0dcf06e581c401c4e041244f7025f84fdc4be881349d414ea60fff12c289f0d1f4c8d0a03eb29a303d3423fd46ec16661ffe27bd4787234280f1ca68c1df505c9465ba9e284f428d0a0806a1cf91cfe8741437301ba40dd80dee0374037ec090088ff52b909e900fa48f56527b0323d375c64a008d012464d1826f746438f4b87ff89a750cb88fff03280341c0d04066a439f239fd0e8286e6037481bb01bdc06e806fd8120111fea57203e729cd1191e3d3a0b928cb747ff89df84f080eaf4e4b05c9465ba3428169e0ebe13910f9a82e4a32dd4dee8bde02f88321c0c820c4f4fc6819891b5686d646d721a181a1e0689034c01a780d7c06c603660366c0da406e406c30363c1b2c06d106e3836ec4eb48b4f05a383e3d1d540c2641730fff075781f390b4807c9455d24b5504ec3ffc0fb28d0a4e8705c942e5232dd0cb88fff1396a2edc199c07d9539809a614e801eac03ef29a303d5416f02ccc39d91cf686e603760372c1bec06fa0240223fd4ae407d1464787aa82e4a9c8465bc25e8146c13fa169e05a8116487cc937521725196e8fff12c289bd41d5e271b03ed216a40f92a6b105d3296411b36a4f603430745c33141725196e8fff137ba2f780be20c8703208313d3f1a07ce4331236ad0dac8dae42d201a181a1e068903e4a1a600d3c06be036301b301b3606d20372036181b1e0d9603688371c1b760aba4613209d82e4a9a6065bc1725196e8b4f05a3816a04d22a2c907c7a1908190e25bb0cc50482432e23ffc4db685aa05ab03c2c1f4c85c6472da1ba40e7807a65346096f03eb41005196e8fff135023a3c1e1c881b077d29a3049ec078e4331233584d9208ff437ca37580e104d86090485c9432e29ab41e0ca6b105d3293091b368b1e0343036ac189e8c2e09b0a38390dcc0dea039f01d1011dc866a42520252833f4172517bc25dd0c5e0c4f82ac82c1ca4bc36ad1b5e8686034501a600d7012fa0244a1484813419a93c6c1cfa1ffe25fd134d81f694d183d3a0b928cb7534582e991b36868606d5818a1189e86764d1b22c91f3522c91e950b6702c1113b892c0cb78284a4ac8200a12090b9285ca465ba19710bd80bde0627a36ad0dac868606878357c1acc22c9131b21918191e0644033123e690fa48cd6132ca23ac08ec26461277012010cd48dee46f7a1be116f406e606e781ba41b960df6072f837681cb604124248a17710b8c84c0054b0126841d410050b94865c447fa37b90df286e606eb0372c0e520e5f039f01c200bb8866a43030981009a884c00825040142412197111d604761319893b80824866a46e5a1ba116f406e6037481cb00df8983a09ec22c913188f568200a989424141729196e8c8703208198919ac0f4a5306a989c4c1623fe4c3626221e970836046784654ed3410054ae48476037e210490dd208363b4d0482432e2372d0dd086e6037481cb00df80e7f033523d2d16f408eb0a2405c682e5212011bdc86f94373037581cbe0708130105dc85bd0155859b4181809a884b604bf866f83ccc19404b000cb752c28969549ec0662466b097044b6ea5d652e7297bc4b5823fe080284824427823a80922849804978978d0dd20e0f0398841ec4d3c19710e340e5b073f814f12292171a080085c945ef017c43f1a0ab744158aba87ff8973d0bd80c8f12cb896784b701f3a4b761726080285ca5268819690cb08bcb0603841ed4b2e0e5f420921b980e6c96d61bec86fc437301ba41cec25b6482f0ba64e8c0d9b8240295c847fc96b02404301c32d4235808d431fe080284824248a23b9119e0deb4f26041286f721be90dcc06ec072f839ec86dc4374f9ec17254b208bde02f887e341e94874c3f4905ca46f721be90dcc06ec072f839ed20a417291b968dd7437301bb01cec0732482905c9465ba2e991b3686ce43430343c1b560db70627a19d8324c17251a2c9fea468b82f78a0243ffc49e4a4fe037481bf00e340e5b073f83a284a2c0480447fa94c81d5e95be08028482423b24e19298895ac1ffe25321e9d04004200a12090b928cb7432e23ffc49ec0662466b019a94aa20ba645ef0323c3fd4081644130104911d404760248a1f390930092f08a905c682002100509028482432e23ffc1b368d9e436821a180d120d17035b01a681a2c12fa040b22098082488ea0248a124808d004980497812250a788521067d840980b8c3cee0b04940208028482441d81049119e0491447581290129405c9528e0313d1b56868606cd82e990bd8251d527b0322c7a5c93d065bc32dd0cb88c2e033b019f821fc198a0df4a5114376030181cf6196a0b948dee437d21b980dd80e5f073d817711814196a0b928dbf4370a1a180d120dab06cf06330627c120929ac90960b948dcb46eba1b980dd80e7603990508432d432380c8c930a0cc48cd649bd073c120ba301832d414804eb410050904873e473fa1d050dcc06e90376037b80dd00dfb0240223fd082488eb0467849182e521971181c24d1032d219650d04066a473fa1ba40e621da645eb05dc8200a39d91cf48e7b4373037580dd80dcb072f81c200df404124f44220d8240453684cdc1725196e8ba652582366d0cec76aa0800852009390a068240a28bc204c8c6b02808148409f488cb091308960ae305c945d32192125321b3a0c88919a09048dcb437421b980dd20dee037e0120111fe846904758491828b0221826e4100110be0aba455da2b78105e11620800848147ff822ec08bc08be045f824380ec20ede03b823b981dd60907048588f100ed88b4f123ea2838143c0eef4765a91990c88230c09398656865ba3ffc48c68d0a0806a3bbd0e8286ec06fd88bd848cc9f84517c032e83b728656434307be80d9006cc05bb81608164c8f56461232de190e0642431f05c952030313d1b568dae434301a241ace06c803660366c1b7e0dbb05d3217b048440582122528f890b928cb74593a2c9917cc067946510cb747ff8198941160eef4a2f852f4487e0b77120882c9876dc90f0164e24311db7054c02a883b6d080294bd0a6b02af911fe8480441b811d82094822c1dde94bd0a6b090a511fe8b2e0607056082412905d29ac06e90240244ed093045960b92864002f88160847c48c8702c923bbd0b6c2417489f8b8f82e521cc40e7805dc432d22f2c32c41729154e05bc055f21581171e85e60396217710dcc397e1554104a0b92a3fc0314236ad0d0c06c806cd82e9917be0bde47e105c951e788fb047dc86e04370a343c0d1206c906cf02e9917be0b2702c123e2865ba8f8033141725196e8c2f067782e990d9c8582068781b24164c0edb42de2374858388e890b928d8e434301b201b360ba645ef82c9c3b2e23651db70401454782358157c8428082505c9465ba2f780cec0ba646cda36790d0c068906c701b8518dc1725196ea3180777a342847400ba646cda1b391b3c8686068781a241b1c0dab036481b840c508c4f428708ea447420cb7518da32dd19de0b2646e10cb745a303b6d47440662433b033bc59348c6865bc19d918dc14380b92a34b0314236ad0dac8dae43430343c0d120d67035f01b100d9006cc06c7836580db40d7a11c3a2f7c17bc0b27076da2d191b7c16a046e6a37d469905041d970c77046b8196109008e7b437606fa82e4a2f980be28cae0a0c852914150b36447fa1ca50dcc37ba3bd28d960ac4236d454f03b6d0b021d9746cb0fff11af816043b2e2365076da1649466c2dde090485bc0979a11d811d61b6209230cb747ff82b7d1d96a35305bb232e80c8c0679119ba1411141e31ba191e2c9e0b949e88483d82f5865b410c412ae11e2150c2ade196e8c26119a0313d1b568686036401b301b7e06e4033128cd919ec1c211bac39ea1ffe0ecb4291019180cf48adb0b750fff3be70a9e06458b2782e4a32dd185e05f005ef019890dc08d0f035a08ca414143b2e0a5205061d970cb7436e236e91b768686068781a241b7e0d8f06d70313d185e0662466d8335c2c4432dd45fca313517b08b44fc241725174c8d9b4343036ac189ea2f6443f0cb7450708c1c431e8cba45970cb74fc2276e019ae0cae46dd2343c1acc04fa3beb05c94314236ad0d0c0d9b117b8ba683220ecb916ba1424765c18440c5086d646878363c15144b96196ea2d710c7a32e84596927708e7a32dd0db88dbb436f27be80d0c0689034501ae80d900dae06bd8313d156e8cef033b02c9855341725196e8b960fc2232e83c9c8cd7066d832b91b748d0f06c785888fc185c982848f468200212050b92a166443b810f010f4087b03ac81008100e0484024303af90d02228545cb08ab40c5086d646d72343c0d1206aa06dd88ab914ae137a234c7e12455220ec107b87cb422c410c8086222a1452f0295c0a1404595144069182e4a32dd3f088cba066b876e5195c868606dda34a81ace0d9b06df81a240d240dae022ca313d21a2052a02f802f78316204740505874c868781a880d5489de0b92a274113b02e991b368686035081aa41b560c4f510fa295c142c050a025e04dc8fcb82a28943c172544b613670314236ad1b5c8686034481ae80d880d9b06bd036ec174ca264452f0459865ba49dc431e8656455ba19d80c840cee02b90aa682e4a10c80862224f05d32366d0d0c069006d581165189e8a5e443f05c942f08307c0bc02230111c8116514bc218f4657248b00db88dbb436f21a180d12068a035d036b81af60ab74c588aa6834821a490d0c0689035d036fc1af40dbb0fa80ab7865ba7be834c80ca74657229780a1204594faf21a410c340cee034301b102b9487e84402a21143d11db93c5b040042e4a342d1a1c8688468b261910d0c0d0f03448345c084006dc440b05c9486ea216810be0d0e43442345930c898c3068781a241a2e0d76037081b403ea02e9a41f205c9431424a1d1b56868606cd91a582e4a2e5843ea20f810109f9b90f4243750b928cb74685a1a213fd48686034482f78185e06dc03709f519010818a11b5686d646d721a181a1e0689034c01a780d7c06c603660366c0da40dbf0372036181b1e0d9603688371c1af40dbb413b1efa10daa186015361f8d0ff50313d15748dab436b284280d0c0d0f034c01a780d7c06c603660366c0da40dbf0372036181b1e0d9603688371d04ec86194364186421bb040042e4a2ad80a9c0a9a10c887e343fd40c4f440b236ad0dac841403430343c0d30069e035f01b180d980d9b0369036fc0dc80d8606c7836580da20dc702c202e99413a85e00b13061a10c710dd8fbb1f80865ba342d0d10a021434301a24417e06e10cc52173430d086011534217c50bb202182e4a4b8115749f973ed7040042a702a68102ca176054592878fb4a83b00a127e02080085c94fc687fa8189e8abb455d236ad0a9c0686040b2366c0a8c2e9a0b928cb750a8218240c14062646d5a36b90db0868603448345c1a16069806bd0349c080090dd055da4be83178882f116d205e4340882e541f29fb5107fa8428425a8400465ba43f40c321f8d0627a36ad0d0c06cc036901b90184c066243208291c0cf4a134055ba2f9d10567802090285c947ff82f98153c1e10425085ba865ba84a9185e49623f1a1fea0627a36ad0dac8dae43430343c0d1206a6036901aa81b7609aa1089210010b92842002f8820590cac882704150295c26e41001196e8ab7441582059107e0be743209258820022a6c0c301f8d0627a2add1b56882b034307d210d7c436a0c2205c945d321b411a2e0d1621bb1f97107620e482e4a32dd17be0bde061782ae90cc48d7b466b81a280dbc329e1b7e86e1434301a241aee0dab06cf07d00627c1725196ea0d8055d235dd1af69f8d434301a281b3606de10470ba682002172541a0855005ef87e343fd4126e1577040042e4a2e991b3686d043430345c0d200d7706d581b701a2c0abb4627a2a2c102c884641770cb7465d076e50a127da631968a5e08b505c95010818a11b5686d646d721a181a1e0689034c01a780d7c06c603660366c0da40dbf0372036181b1e0d9603688371c1af40dbb104e82aed3f364696080085c9465ba81e4156e8a86054582a280ac4081645d321078107c083f1045230bc17bc066243188ca78240a32dd1ffe0be74fa401904190e06624f27216e40c620a5e02948295c19be894602d704898200212050b928cb747ff82ad8084008164413810501054126d05d322f7c15360a9e02f882b180b080656456702c3d3c0c052905af21989120c77d2080085c95004a2e5815142014055da2add08400611101082059104e04140415081211b7e86860354836ac0c508a5b137d0cb7499a818a11b5686d643430343c0d30069e035301ae80d8c0db6037201aa80da205e446350198909029dfe44df226a914b40528028c030d809129f6d033d2808824d4931a454d011380c94894642811e10858f85848685a1a210d0c068906d5a017886ea217c0d1098bc034485260314419a918fc46621aee8d7a434301a241b7e0dae099a87e143144120512540926162d05c94fd927fd0174c8d9b46cf21b410d0c0689068b81a401aee069a068b07e91080090dd055da2a2c102c884630cb040042e4a7fa117be05500fc687fa8102c8a8b086e8abb8685a7e44344410010b928cb74fe002ae91aee86bc46bd27e350d0c0d0f0344830bc17bc0618068581a600d8c06c80366036fc1b1e069203312335c19b612fa022d222d93f928a8b3c0304004240a3ffc2998881644830249808420b773c070cb74fdb0217c21ba98bc03442313d0d120c2f03709258899aa1b850d12068821bb05c94fd1a4cd51b7e86e1434301a241aee0dab0344036780c4c8ba645ef8437455d417250c508dab43430342c1b360ba6486e8100125c0928742a8126e82e4a307c0bc205e0055da7d68fc6c1a180d120dab03709f8786bba35e90d0c068906df836b8266a313e104e205a28de17262488793e174c9e2d0ed50d9b82e4a32dd0cc49db943430366c3bfa0ba64657246a082c417251b7e86e1434301a241b5606dc06cf0488031442dbc0b702a9a174c91ab1aef05c9465ba7d78174c86ce46cf2343c0d120db7037083258fa8c1725183e05e0094e8ca7865ba35dd1af686860345036fc0dbc0662433b0ca788fd8ca782e4a32dd172c0c1f02f002a990cc48642194f04004627a36ad0d0c0d0b036202059083c15c60b928abb49d20aba820022aed3e6c882f09a88d9b85d3230bc331410010b928abb455d24134105e0ba6445b22f7c1a4e928b189f1f03442f87c950d0c0698097d1f2186bb836ac3b72104d3c9f05c9465ba366c3e220abb46bd235ed0d12068a06d701b78189e86564657219d817bc77f6080085c9493b820bc174c88b643492349d0d120d1706bd01b6015748bdf189f05c9465ba630c31780cae43142313d19ae05e03c5b06dc46dda1a180d120d9b06df836b83d84313e0b928cb74f7081989191c1ee605d321b391a1e0d47035a02638505c1840150e06284943a217cc5e417251b7e86e1434301a241b560d9e22db040148f121de80d020412478fa11d81e4e964a2b0505ca432e230680c1c0796422909db85bf05c682ee213088df42e99185e313e08028de60707040fc46d41725196e861a030c0198920b02e9a09049ea70248a37d91bf686e6037601cb00e8205c84f580b8f8998872c8f2b865c83748383c9b0c10a057b417293d42197209048e764f4f91678200a1ba00df008ff4240223a88284316818b619620904873c473da1ba40dd80e5b037d02e3d129423fe08029165437481bd00df00e0f03988120111b488363d110658432d22f2c63fc7940331441ec26a412090e188e1a43730373c1bec0def038c812452ad823fe09048a3a0f3a013891c348dcf06f783968207a12020904892e024d012010b90913f0df1083715ad048242e5217640bb40fba4685016a0206686e9037401be011fe84804cfd2794c0de086f24373037581bec072e0aa7849182d8016300cd48cf70cb1048244971e13897a0b8e830906288f168c4f8340861e03144373c6e7419710a4c0cf6067b813b1171e91010e1d05c94f1f832b90cac8c67234f1e3c0b9305c94eec22fec17ee2e9a08008481421e021e827541b981c1c4d861354137a151e0b5f0ad5072c0b9105be030f0af7828f1dcd82e4a32dd3c44066246dfa1b850d0c0689036e036783198195a0b928cb74617819d8174c9e0f0cad0cb74356036fc0cc48c36052384ea825f05dc8657268d027d41260329e117208e2251a267232de233e366e09028cb7428904f68240a3ffc16ee893b02510532831885898240a24e8926c16500b081622082c2c5a107e205a0a2c14ca0c2226ee0b928cb746cd836fceecc1001090288bb045f04f882860eca82dd067a85af058882e4a36fd0dc28686034481b701b3c0cae4ee7865685c7a44046fb41725196e8cd7031806330625c19710e7c07443b31150945bd92a486dda1a241b5c09e625d311f0174d05c946572195918ce0641174d05c943c083bdd1df48c6703220ba685b38cea865ba36ac0db80cae432b2317c0cec0cea460f0c4b88b38718865ba1a611a6e8686068b836ac0db806e209190c4f8eac8cb7865ba19b819b449d20922849c0913048248c281245149611792ae10cb74356036fcccd436fd24fe313e17d417720c5092d1137505ca470781cc496fc32dd0c384cbe196e8698469ba1a181a2e06dc0371032b92436195a0cfc19aa1bec8dfb437301bb00e5807413b2106420cc513230cb908ef0ea2075cc35f804f10ec022be80904865c457f81e09169e19d84c9182df8979c75f113ce1d7a4ca687798d08a6b84dfdc120513ce07794eae812250a30190a3233048244f3075503a6e86e8437481bf01cfe049148068127032461d5545a383c1d31b006284eaf864603bcc16048b2c292c08a44c2a196e86984cd0a1a181b5606dc03142335c657416048c84100509048afa0e408725808248dcb437421b980dd2072c037e039fc0922900d0cdc12f782412122809241d30453b040350e7c8e7f437301ba41bdc06e80e9a2100510d6086708251baf42e2013c43770684609029d1544ef874983a3c8afa0cdc0197128a21525375f04014e8fa2be839021c960209266e0a704120513ce07794ca6812250d3099a14343030981b5618a2080284824e6a01de509e01a11442b073dd168e0b4f0783a1e0931b00aff095a218a10a840c1e04358219c0b020b6602092372d0dcc0718039002b6909321cd80a790401432e273a515f41c810e4b010490dd09c95495221ba419f60e7f097f113b8200a12090cb8886b0433810491b9686e8437301ba40e30072c073f873600a788936028f13538240a28fc3298194309131c940e600733c38be04f1385b0b470783a6f00377808fa437c21ba40e34053c451b83bd9351e04f10d4f22be8ddc42798395c8b4705a783c1d0f049bc0057f8100510d6086702092372d0dcc07180ddf014f1146e3bda08029c9e04358219c08248dcb437421b980dd20dee038c01cb00e840e7f023f211a0e0e4100515f41c810e4b010492a121c954de00f07821a19b78e4404828200a120911b61ae70e33211f013cc1c7c457d072003902041246e5a1ba10dcc06e9038c044ed126c14f2086c66de08029bc00783a542486a410050cb8886b02092372d1b9c86e843730373c0dd207180396037ac1cfe1c6b4293043f8e23c713829e418a1195c8656433b11fb8e30a718c09e26b8615f404f137711c4d0e2f22be8ddac13c409049c3a077b26a3c388e053c4497812011bdc86f8437301ba41bd4073e072d8700047741c610e3486e603748372c0df06ebe196e8a3f03be2701d140c8686035a236ac0db80d0f0627a19590dc048c60cb88468051b812011bdc8def437c21b981b9e06e9039f03a180e34707e0cb888ff46f7237bd0df086e606e781ba40e7c0e86038d0396c38388a37029e270590a4c43fa1dec9a8f0e0b270001e0e9bf00ef9065c429e228fc0a4c066a43be22d9c380e868606d581b700c508cae460f0317c675432dd1ace0dbf0503a321833141aa9209418a20904865c449b01478264c171a090498f10df083bd937d008ff46f721b981bec0491424e15b6865ba32282b0486dc43430359c1b7e14be140f0482446d8648809228df64373037b8d504100509049bd3446d86b9c3244049146fb21bf10dcc06e906f701ba0204812020904865c447fa37b90df086e60374837d80e7c071a0248a12701496053c428e019a919d619240c8b8628851f864703be46a3cd4f4111849bc118808d00ef642851a378dcba6e8433701bb30d7e1bad82412122828a21b9a0200a6ddc47fc100522ca86e9037401be011fe84804d738104908d40ef642851aff859b86e7835f86b560904848a0a2886e1d0df086e905b3113b824121971360a848a0dc122cdc28a21b8746f721be10dcc06e9039f01c682276900d36c90401447fa1201119e1aaa082504014db3a40350e7c8e7f437301ba41bdc06e80db726dc4090088cf0234010491dec850a35db0b4705a781698db4c23e911fe846905a382d3c1e0e9a590f051b50077b21428daac24d816ce455a0802865c45a385424082488cf02402549d1bdc908245b381b9816f44cf60c680cae46dd2343c1acc4a7a08d00a370c7886c60365488db0d97814f10e308719438d21b981b9e06e906e581c280e1c0dfe070d01c700e4206f8024022d1c169e05a60783a6360189e862846170307816cc68be147e077c4a7ba2819168e6a020cb89b04447d21ba41bdc8def46ff81c681cfe06e606e7814f10e2005260335227b816ce1312126f05ca4d76823e91bdc8def43730373c1bb60710072f8389c13dc09fb44ff22f580bb8855804cb0114421546bf0d78410050dd006f80209211a847d445950dd206f8354104824806a1cf90e8286e60376037b81bf60491424e064d5166e64ea358a1ad50d761ae2823b1ae48d70845950dd206f8047fa1df108ec05090783a236cc9046b75168e19011e0f053c428e066a8200a45950dd206e8037c010490900846a2b6d040142e522cdc22ca86e9037401be00e3c0731047fa120135540412441b82cf82a3e1e0a0904849c0248a37d91bee86fc46fd237ed0dcc0dcf0374837580dd80dee071d01cb00e840deb070f01ba00e620e1703a086a95166e08ff4d54a11d8c9c4100508248b3e0a8e07828d4603bd90a141a8f0d4f0120108c468de196e8b470783a18d031b00cae4627a1b710d0c0d6706df819890cf006760503877c8319066f9346832ba31e21a7d0200a23fd090088db023501df108248521023b028191e0e8d6748cf95828200a2d1c1e0e98d80627a30b832a409ab0d38a205c08d408ee11f504014209211440b94865c44eda276914cc052604cb019a90bb885b226190cb7454d02add1aee8d7a434301a241b7e0dae033121868627c120914d40a6e0806a2e1c0e7c8e7e473fa1d010e8286e606e781ba41bac06ec06f701bf80e180e370390038780dd00e1706fd82bfc347a0491424e192c8c7886360189e8628461703078d17c18d0195c89f646dd2343c6b341005109e042609dd04014d12824dd11f484460447010491356084f021309d78200a12090b94892e046782b6908248a9745eb81144138c09ab13b70cb74657261e01b7686284344819b81ade14ca0ef29960457d0678d201a873e43a0a1b980dd80dee06fd866e011fe84804231067d50d3099a14cf3a1a1808d006b20cdf0ef68200a22dd08b88426020c84128240a679d092404680244a3bd9148c08970285018d009d089f6435621a18359412090922849c0c9c99358241219713372849c0523066e0337686860359066fc33a6049146fb237ed0dcc06ec264b0482465ba225c09d08b6606ad217212a4e8d0f039623979125e06e0037301bb00cc48716071b033ac149e14f2332c850a0319028bc27cc1ab0112e408e336c8b4f057f87828240a32dd333219a10244a124822ca86e9037c023fd11b619a503312654d1ab6868906b519a283702343c0d6810d90ef90cb7434ca34dd1a1e0d1706ad01b8832a6198a196e8cba0cbc83bd93324846805b315278241245950dd206e8037c064a011fe877c4248a236c0a12052006fb25451140c86e60515818c41ace872c034301721184c0dc602d60cdf8240a14280c640a2f027ca1ac91acc8686068781a601ace0db606dd01225195c86544249045950dd206f8047fa236c32c28520140d0b3a192d0481465ba653432328dab434301a600d580dbf0244a654c0cc4851a32150c3621df0a3604bd101e82c08b8f837924b702e442918196e8897027421ab11ab486860687836ac0dc064f2196e8698469ba1a181a2e0dab0371018a120ac496211fe88eb059d0f07859f0782822404598806a1cf91cfe86e60374837b80dd0192c0c9415b685a382d3c0b4c05c430b10401447fa120111d440921456642a11b608eb0783a1df12b048c8a08cf0a0a8ac123228288e1b720c5090560240a32dd184c066246dfa1b890d0c0d170354834dc09128444028c04dc8240a36ad0dac8686068781a600d5404894222100e8c7fa63c4c6c4313d0c5098f10c7d056083be432dd0db8868606b3836fc0ef88c8a0503a19e092c414243be432dd0cc2075903b904ba51b5c98bc43448217c15160d7a157718d80627a18a120ac18cb436e21a181b360dbf21a305c94321030bc243e329e1b5c987843448190898dc1725196e97720c38819890c6210580653a2f785d341725196e86564657219d817bc063102f0187a820021b711b7686de434301a240d1458ce08008dab46d721b610d0c0689068b8342c0d300d7a0693962f82e4a32dd1ffe0c4f43142621119740c2f033c019d80cac86dc46dd236ed0dbc8686068781a240d140d4606af8359c1b36069406b30363c1b2c069206bd82638174c84594545017800bc40610052d02add16bc0b164587223390b2004f9450584f682e4a32dd25aa8686036e01959195c8c870318831980cc49107174d0cb746d5a36b90d0c068906df836ec95d436fd0dc286860344835dc0d105db21b568dae434301a241a160d7a2ed912fa08b505c94685a34590d0c0d1706bb836ac0da00ab74314217845d3414247a5410050cb88cfe0342029a814dc0539053b03418170e0b860bb582798308c0f9607bb81f301e0c5ee20800840142e4a197115fe182d453d029ec0a7c0a7e03b481e040f8207c4020281f190f78866a45ff839f91cfe954e06e781ba42efc1e46080285c9432e2601917ec0bff02fe017f81f1c0ebe07dd83c6c0f1c0eef03dc81f701f7407de05d3219a91b368d9e436821cf91cfe868603448345c0dcc06e9034801a681a2c0e0e037404308134e8412426407988200a19712ff60f8e03c703ee80fbc11cc4335239f92f0039fe0802865c4bfa212c00f000788078b97b88200219712fac8402040305f682fd4878c07c503edcbd0c5f7d0e7c86e6070705f8d0f1207c22f2d178c4bbca142426c25e5e0cb8866a460785d687cfc14243d4418a41f6c16240fa305090f550401432e22bfc2f9c8e8f03a881d681d745ee20800840142e4a32dd0cb897be0bdba18a40c540c5603c603e281f6e0ca7433525eb036e410050cb8876103b503b981dd617950cd504004200a19712f4a8c0f03c481f081f6c12e94335236ad1cfe868603748342c0dd00816441d84128bc625de50a1207aa2f4117960cd5065c43d4019a90e7c86e6070704d840cb8866a43d2010051cfc8e7f46e781ba40e0206e80209223a808a0253a0802865c43e883e7c1ef40f5f03c2019a929c20e7e473fa3c9d1b9e06e9038081ba0082488ea044f894e82e4a56000cac8cae464383198174c8d9b436821a181a2e0d77068b043749ed41005102e040c040d020982eb08c0f03ad03b980f1007c107db83ee91f3e8f9645ff82bfc2b0015820f51065c4b112271c2e728bf60ba322ffc17ee07cc033524b0c0e7c8e7f437301ba40e6c07110aca15ff82e5219710fbc066a439f239fd0dcc06e9070701cc4134e91c1026485dc832e25c042e060ebe07dd83c6c1dde07b903ee01f781f3487d2433524b0c13cc0aff039f239fd0dcc06e9039b01c442b2807a147ab2283c196e970d434301ad81aee0dab09ed218a110b410dd487021a21145c09560344814c90dc2052224b104004240a342c0d300816486e8122525f40a9f0a148aba8b78813c4b72c10010b92865c453d814f80f880f76433524b0c15fe073e473fa54ec0dcc06e90b738f37832e23a381e2e15b6433524b0c0e7c8e7f437301ba40e6c07112b29040042e4a32dd2da0862a062b01d701dd40f9743e82329d15fe06dc436f21a180d140d0b06bd8205921ba0a9f1575065c4b15019a92586073e473f239fd0dcc0dcf037481cd80e020e1e0388856502d7692e947cf23d3d1b5c91bb2b0504004240a5a6c2cea8877021e03a5d1d548ea743a62142815fe0c8a0ac121b711b76868603448359c0d240dae022ca313d0a540c2e0b50011484a74120911b609470505a261827741001090285c9445d81178117c090f020203b291db6876c4765a14280c680aff0645056090db88dba46dda1b790d0c0d0f034481a281a8c0d6706cd836fc1acc0dae06bd8282913ec8c4f49f9a26680be0263a090285c9465ba59400f5c079c47c7a3d290a1406340ac121b711b748dbb43430343c0d12069806df835980d720d8f06e3835bc091292fa0465828b80a6489f74291019890b5c0cdf458b217880c242a3a15fe164b079d21e652b00560a0a1458fa0db88dbb436f21a180d12068a06858366c1b7e0dae06bd843749f9c10010c680cae436e236ed0dbc9580034301a240d140f5f068581a600d240d7b040b2437425f40aba4423045a875d03bac1f6c07d143e622bfc2b0015820f5509e60b0b218a41d740eeb078b83db80f880fb603ef21f31239a3cbe0802865c461f819a92586073e473fa1b980dd20e0e03900399c0e6c07110aca057bd17ec04d4420d0107012f604c0030b0ada82e4a2ffc17f60f9703e501e081eec079c47c7a3d29174c850a031a032281b36919f1955040042e4a47892bcc8a7b029f03dd91e6e8aff2a7704814aea212201d2e874a4753a14280c680aff065721b711b76868603448366c1b7e0dae082b10d78adb0573d0ee40eea0ad18ec7865ba57242b6e866103cf25654795c1725196e862a062b017301e5c8f974653a2bfc0db88dbb434301a241a16069806cd81a481b5c41e22b3056260800848142e4a12c412ce0760077d83bd90a140634065721b711b748686068781a601acc0489446589f68240a5661121e0eca43b6214280c680aff065721b7123dc36ee2b2007ae03ce21428ab5c11a813dc100c4a7109fe88dd21e691ebe850a031a02bfc2b0032ba0ef20ec7079323c9d15fe1580078fa14241914195a0db886de434301a281a160d9b06bd843749bfc31fc89c4120922ca86e9037c023fd129404a405c7a14f11cbc86ec1c6d04a40a790481431a032b90db88dba46dda1a181a1e0689034c0357c1acc0d6f0244a4be8145c08cb0917053284c582398505c17290ac2953e05e505dc8241237b80e5808fb44a50b8f87ff82add1aee8d7a434301a241a5406c80366036b82434105605bb816490b228c8a11cf05ca455f22fac2b0c2cdc0b500ab743e3235ed0a140634034501b7865742ce87c7c12091b9686e8437301ba41bdc072c037e01201289017220900919122770dee437c242090dcc06e9039f145382b0a2af917d64b7608028b4f0240223fd171e8837047722cac55f419711bec8df743730373c0e30072c0717014f1171e8cfb149f0482432e21ba1254886e905bd01bf01cfe113b497f04918340832280cac86dc43430357c1ace09eb140f04014241251440824846a0a1d212011bdc8def43730373c1bec07100713839b8092289ee04ff216c416ce09fb42608c7b85ff91b5824121ba10dd206fc073f85154248c10010858085e102d1402280f0dee437c21be90dcc06e903760397c0e7c0e5b073d94268200212051a16069809b4081689bd11b582e4a501c099c93674627a266d0bc405f0174d05220cc50e3a438f238f90dcc06e906eb0397c0e7c0e5b073d1426857f8f76834c21a690d0c068906a503678280e133a080088164870250ac685c52690d2086914693a1a181a1e0d170a1da1aa80db0088609fba296c26f422d908884e460dc24cd61e0c8c0e292706ec0399107b8200a17290968096a078322699169c0e0e4707a1c210dcc06e906eb01cf81cb6113b473d144682e4a32dd17760bbe0627230d8186e066245630337881f417250bdc263a0d208d26434301a281b7e06b8099a8532830891b68685a1a211a2c868603448345c1b5606e1036804cd48b6c17250d2093674343018408db417291bae9445437603028180c07320bb9125e0cc50d0b43430d1b832e24a91266c44ee08e4122609048dcb437421b980dd20dee037e044ed090084980923119d140f1322171f0dcb437424a910dcc06e9073b039fc264444ee0dcc38ea13d6281a283a10020904913b42e421ba40e588e5a438881b981b9e09ee06fb037f826240491423609378343011109a84111026a835ea088812260b948b4e02e422e3d26448c06060505dc82d4011a82404342c25e4205a0d30869a434301a241a94068804cda10010b9284c4086982e9925c8205a161e858943360b5e823ca11e911bc4cba0c222e9a0b928bfa26830d1703680ba68823137a868b86d0865ba366d1b3c86860344836ac0dc21056092c111584b7081682e4a32dd0c12060a189d05c949bd04cd415768aba4314217849bdc279c793446ac9bd410011ffe088704178105816bc2c5a0eb20eaa488ea1a410d24868603448366c1af4137a26ff0400455da2ae926fe8a8b054f90478200212050b92895709dba1a180d200d2b06bb836ac234888b6455da2ae9108c082f040b243811a2c849e02260345c08f286d0052f84dfc15140c4f45ef90e68240a17251a16069806cd836fc0912933509d121a491a4e936743448345c1af406d8055da2ae9189e85e105ef8ba6820021205234888b6422481278102c882f020b02aed23c811e221f210fd031324a28861446d526ba4dea08b488b6484301128110c438209028cb7487c81225210c86904693a4d9d0d0c0d170613036fc0db0444a0b928abb455d22a28153c2e9a0b9285fe02fe0ba682002366d0da08686068b81a401a2c045a445b211288e24309c111608b644dda4d48348c1124244c1a411a4e8686068b836fc0db04cfe080285ca425a025a82684366d1b3c86d0434301a241a2e0690034d034588614468445b445982e34343c35541a180d2022da24fe1a6208b286860d2106e90e63065c46e5a1ba10dcc06e903a1039fc95dc2c28597c16f02e344b5c71d42ff85d341ba499d44cd431441ba473fc1cf8335439fc0cd48e5b25b106ac06df8408833142d9c8b3432dd19fe431a134e86e61c1d06e60723057a892c0c4b846f811908704153840b432dd0cc48c26031892ce8374871e85bd066a839601d0423262e3e0cb88cb6432d219c419ee19aa092c1226184c18a21b76195a1b5686d643430343c0d7c0d86056312fd837607328200a37381c4e0412420d010644fdc31e80c2833aa090486fc0381045b8248c197119ac0631028c819a919be85be02d60b8e85b3866a85430ace83730e46861386288240a25580952122616fc2e3e143644ca210411fa0b6419aa210423fe080085c9465ba1ab01b360ba648628305c24d813aa0b928cb7430481828625c31982c4c12e8267446f82ee416083d741cc42ee445c431441351237c06060bb90dd60e5d0b5f258b06040bb90b7b092305be171f06e60e7d0d0f1ab50cb746df925884df2312d20941aaa0842205a148c4a26196e8cae436e236e90d0c0d0f06df8371c19be198a16960a8f25310e264713a1b981b9e0df6039f01c642120497e19d419aa241632ba1b56312e0a3014ca080090fd102d05821eed05c9465ba2aed250e8d7746bd235ed0c120686034481a281b7e0dae036f0415823f632ba1b9686e8437301ba40e580e7f20f9051609f30cb74331232590dc08d0f1b6f12920848044ed0dd20e4b0394128c86fb21bf10dcc06e907270392c16162c6e1a2e1b62237e1b620902921809130abb48b8062886878d8685578b36865ba30d8218a91070cc506861b5706dc46df21a181a2e069806978482823d41725178c05e10657246a0314410844eb437391b9e37ae0dd21ca21516205a18cc1792084413a60a3012261ffe0d8f06cb02d78587c335c19b62c3a0a32198a09ec0662431904fa837486e88806853c828c85328240a29180a50048944938cdf86130662865ba342d0d108686034481b70249886e123fd06624320867a849f053282e4a36ac0db80c4b45ef0656833121b710d0c36fe196e8dab46d721a180d120dbf06dd819890c82195a196e8d0b434421a180d120dab036e01b8418968656433b066283312345c3714148009ec13ea148e0c3602e4a13a90d588d5a43430343c1b5606dc03670312d195c85e0174d0a47061b0190833d41908905c30dc15f6313e0b928cb7434c21a691a6e868603448345c1b5606dc06cf01b888fb431985d3418c433141205095404a809130cb7434c234dd0d0c0d1706d581b700dc40c4b432b232b90c820cd70cc508c708f50400442d810c040b432b9174c85e003180312d186c198a0c60198a0d12367a0d0c068906cd836fc1b5c439e0b9485e8239d0400442b810b840b434b90d1435ee0f8c0ebe07dd83c6c0f7207dc077783e6923741e620b928b3e055da35dd1af6868603450366c0dbc0ba646330cae82f50cea85ff91ba83e303af81f760f1b03dc81f701dde11b50f310886102d05ae03188cdf85fb0130026a4345c693c172909a885f609a106891b770aff236b065c42d90339c56d4366c5d3442a8217210c243482349d0d0c0d1706cd836fc0db0439e0d0c366e0a648a470cc511681b770c87174d0631195d0a8a174d0957021882bfc22d41a24349446706dd41a1836e41b710d0c359e1a1e363e0b948bef05f7057986158cea82a48155055f41ba40df812460b9085b222cd06e90df1065c46e5a1ba10dcc06e90396039fc227c44ee0b948bea02fa067e832e237d91bf686e6037601c600e580741029e21721171e85b2229304824253045210a7885b2071b217210dd8397a15748dae43448d7a85bf094e85d321840314413390c508d4b43448dae8824849182df066a8241219710df8071a072d839fc2276849145c7a129816fe053c433a066a837481c6829e414f10a4c19aa227086e922770cfb0a79040142e5229fc0a820b6602e42444456b4373c390c33ec335412090cb88b7f0253019a90a78873e437307188374871a83748e5b85c7a16c816fe19aa1cb60e7f080685c882e521cc40e7805dc432c22fa865b410050b9484b403a483b181dfe0f0b04f5021bc206a84d043748e0f820021205102c84894423012a422d4100110940424140d04004240a21dc087811620cc48cff0523830d833d432dd20ac10c60c5110560cc510d20e43088a091304e242f489bf882b018a10c4c86800862a416d1b3c86890dc30a770806a2e2d0e7c86e60e5905be061d057c866b066a82e4a32dd1a1690f5217305c9465ba1a6121548686030481828813c172917940bcf196d0a4709d306ba46bb21a181a1e0dab036701b8020ac43460b928ba6455324150367423ac149c253a08009005090304b608310400442d104b883d865a82b2056282900142450341001101c075c21a3086b0825098713370dcf1cb505c9465ba432d0c1410c5482c066282e4a32dd0c4c8c4f430481a0033141725196e860a213504004240a42b8102c844a042d01169210c0956091305c9465ba342d0d108d16434301a241a2e0dab037081b4084fc120510be10840843048982e4a32dd0d30869a469ba1a180d120d1706d5836780dc41056033121a0020b00c4f430c8ba68240a3ffc0f64122616fc12460b782e3e171e85c845bf02d98248c120912b404ae09230df6437e21b980dd20e760398841ec65b412a4112e116a12ac0442116d0dee437c21b980dd2073e072d840345c7c172918160c070bb904004240a1725196e9066040b2112810b4045a4254825580a6206284627a18200c320ba6433004898200212050b928877021e01d640eb8045945d3214c40c32313e09028cb74487866283400307c314433fc186c313e1a1e35da11fe8480423b0235820942d7c0b02172210be05461577085f102d0d0f0dad06e61bed0ba6440b21b411a2e345a080285ca4265017d80824883609a906100acd04980b910604134f06e603748372c0df00412423b08ff873f840340de206fc072d81171116e848245c7a17211296049a09230dee43730dcb86d5862685178283c299411a8209413c02744291c186c275a184c0519137d05ca470781c440e2807310268213510bec05dc45e5827b827f4172513ac861905d3218444df413c426e4401032e410050dd00711038a0104913dc046a13f71002102d0d060342066a834421a240d341226

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21714 25809 == neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21714 25809 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 6 (by decide))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 2 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 3 2 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩, ⟨(sz.scIncC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scCapC 18 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 113, 153, 169, 182, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b76 b84 b91 b96 b102 b103
