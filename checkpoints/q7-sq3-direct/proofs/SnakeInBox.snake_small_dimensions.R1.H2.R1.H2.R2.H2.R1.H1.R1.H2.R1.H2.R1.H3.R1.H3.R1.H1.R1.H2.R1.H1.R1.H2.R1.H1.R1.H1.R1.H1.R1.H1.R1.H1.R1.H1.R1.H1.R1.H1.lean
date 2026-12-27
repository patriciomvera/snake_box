import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (leaf 118480929112868742923075716)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 97316511015049) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 31337759301653) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119307280507017)))) (.fork (.fork (leaf 119309428007063) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)))) (.fork (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 125906229436549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322647) (leaf 135801968320663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 57730333810761))) (.fork (leaf 48933703852041) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 1679437)) (.fork (leaf 59928551661581) (.fork (leaf 100344237589254090412032012) (leaf 121509793849485)))) (.fork (.fork (leaf 121509793800333) (leaf 139035177055746581992079500)) (.fork (leaf 1695823) (.fork (leaf 52232238784527) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 64327135158341))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 65427317923927) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546902) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 123710025212121) (.fork (leaf 123710025179297) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216701431968)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))))) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16846315755) (leaf 16846250203)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4473223) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4440469)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4538783) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))))) (.fork (.fork (.fork (.fork (leaf 4538831) (leaf 4473299)) (.fork (leaf 4473303) (.fork (leaf 4473305) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4456943) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4555263)))) (.fork (.fork (leaf 9663807499) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14228414548) (.fork (leaf 1335387) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 109963242962996)))) (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 123157516910646)))) (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1531995)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925307) (.fork (leaf 1990843) (leaf 16643981371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 14227824724) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1990747) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x79b01de00f5852a945bb83cdc0ea0077903d903d780f6807b507ff83d990f5c0e9f03d694ac0a638857a2955217181e3e8f67299021ed80a9d48be0f6207b603d8333867e0d4c58a48487f043cca2e3ca3003ffa13fe05000280814080aa0055102a402a5c0a9c0f5f45c78171423208f6703db03db90f5287aa580a03c7d0f6084d6183304034a5a052b703d8900383c168dfa46ff21bc00dea0e0f072794b9946e28da74b71b41e40d140f56435701ae80a6c0abe42a094ac47abc12a50f623c234f0181b911b9e8688068f01ad00d7206a22806b3ed01eac8505029b02af93c0e0541025b23d5d12dd4ace080087b129600f08d3c06486b1096a1b951b9e868a068f01ab00d44500d5b5e010544dbc1ec446e28da74b71b41e40d141ed0435701aea958c21bc9cfc500d51b8bb168258a194262dc19426f0417240b9052aa03f701fc023a93f0694283dba1d3e07b403d903cdc0ef20fff07b334a780ea007b608c85242846b013580ea007ad03d701ed8a48489ff0280014040aa0054e07af01ed4a5160f5f6790343f4a506daf69428528647b7214b0a4fd040e94280f6e46874c3e83d714981148c0f3703bc81d40a4ea07b415bab49dda48e85021dbf07b608c8523e846b01ec856ea87b407af149ad0af407b62920a140274ac3d7d94280f6707b72295c0f6c07b12920a15401eac8b7e941d524d4280014041e6e07b403d903ffc1ecc877903a81493d94280f6e468701eb4232087b69b810f5f43db4ea0879b81ed00f6c077915baa1d4292143ffc0eb4078603fb21fe40f640f3603da83a7c1ece07ad28de215e80ef0523103d71285082060f5e07b723c7d0b93480e126c07ae03d8946d1942815bf4617018541b4c8da7436a21b590d10068a068b834781a3e0d3e03530355c0d840d97037081a481a5e06a8035701b381b8e06a403470483423f00f5e07b723438982c8a460547814980a480f5745bf148080f6085c602cf4f11a8ff22cdc0ecc84d6a3c704004254a1ec4a3de2fcc68eb823fc08fc04e5040ba12c515ce05804217216a0b1f410010f62049c048f947342b628817426e02b38106e858042d931838597018d40b304f1168ed85d580f54bb4b7f7351d7448f81238118d4176080084a943d88bf3111fe047e040ba12c508c20ae7a383040043d881270123e15b1440ba2b3808a405806248816c80c8816b289200ca702db216a00c6c16020ef00f5e07afa1eb89e56506d56ef143ec7b7410051ffe07b103a8145f4a31c88ee047b023dc12cc096703a683bbc1e1e878a03c603b19a32a0782682b12850166e4a1302cf01e39a32c07764269010f49e0b1f4e0a59413a0af405a128c81460c92581e3a171e517e0f1d0f3603da0add50ef05182074f946110af407b6244d4fc183db5027865bd03285bb83a7e8bfc341a87dd41491a0d446211ac07b128a1a1a001a0c054a02a682a7c0aa415584d1c01ba10dd48dd743440345c1a3c0695069f034580da806a503bc945711e6c403045bb8add51edc8e9f03bc01eb40f65371656ea84d6079b03a7c179cd15242fa01e241fbccf2a1ff7514d28a7b403281353ca10fd1409e1dfc078003c283c5c0f1a878145c782d1ca1fa4f1d82150fff289d223b80f0a0f0e43c4944eca2681e069429445e0ef2066447ff944c90cda51331fef0b47a25305a0a25307b22894a3a7c1ffe5117650a144611e8e8b470f415127079b511b820023ffc08100756075b21d70a2288cb7250a143ec9508d0fd0e9d0778288c01ed288bc32de881d44100ef00f3715baa3d780f6c0e9f03d7144281e6c4fc167c113cce883415e8a20c8f4f45c7cf0ea813a2dde829416815bac1eb8942807b407afa1de4a1f741b60b9004449e410936052781ec81ece0f3607ff83d991d3e07b603d89409d16ee5084436a2345c0d48120d287412322870c1ec416ee508446d321b590d100d1ea0f9066443d881eb41ebe8f5e03b32c0509de28b7702e29414da10887b0430a018589c8c0da646d3a1b510daace7e47aba1a200d140d170346821bc1a7c0d6f06bd8365c0dc806ae06b301a901abe06ea06b714250241a50930f6803d59a15807aa4bab0150460cc100d11cca14d814de3cf20f5307b1284b813a83b520cd6431f01979a13e303c423f01744127c8b6616af0a8e029a027bd2134846102470601911fe24faa12a8a8ea1055083154d48ab0801507f509c21001095287b126fe22a380a7a053c11aea335909628415063f0189a516c8dc6829c1ec63c541ec414ce131ca0cd048003208bf5e83cc1a601a7c068e926707b106d321b510daa8688068b81a341aae0d6f037201ba81add1e2e0ea0077903db01ed00f5c2b7547af505e8254a1ec4154c8a660533812c519ac85da930d48bb9de505e645ef2369d0d1406ae06b3027384fb41ec41e6e118fa04d0a4fa03f503242bd140e00ef3413209aa05c97bef04004254a3ffc0f62503a4477811e01dfc0785078721e241e2e48b364ba93cf8940446f9426a877595baa1eda7e0c10011ffe040803a683ad91d7d3e861d3e0778079b940990f6c07b403bc83d781ffe0f6e67958f6687af4ef287ff81fb50fc40fde03f601e080fe13e8e196e0d06250a0add5a03207f09f8307b607af01ec49de285c503d681ec1927848f3246001d9909ad402e0f625b9e171e3dba1ffe07b106830293c242c1b7c03d83237c241a48e4443793fd12eac9b575a152f08d0dc886e643440345c0dd006ec03654fc983d88f08d0dc886e643440345c0d6806e8037601b289b040f5757f7040349f964fcd67ef81ea90a8223994537a32d833223ffc0f621cf142c4816710c5c48ae245501ea519ac853614f0233781bfc866e437a82a18a9c41ec446a43d5a0f6236bc3da148ae09eb216710cca07b1066b218b4188e87129f4207e207ef01f640fd807a1075713e8d0a04076d426b11be50b413e0a09000641065fa1b910dca8dcf434401a281a3c06b4035c01a880a1a8a1e449f284e1123d03e69de2859e9f054a1424ba93e589e96474003b281d308e820edf02cf046427c3414081d3e0f3727c523ebc0fca0fce02cf13e089f0a46f9426a879483da01eb40f64059e27c14f84849b4f34a37ca2ada752c1001095287b105bb93d350eaa077e03ee812b012bc0ccf03ec325d49428076a47dfa1408166e05c602e481f690f2485890e9f8753409a4043d0ae221b091b0c8d87436221a200d140d1703468343c0d9a06d106e301b300da006da034d01a84913ecb84454f814902c6a0817447f89d067a4d3d290a051a9291681f8a9e863d7e080085e643d88237d0830284d92894a140a1a925d49e7c0e9f9e7104004254a1ec411de0478256bbc4d87b7217242efe876642694d33a79822e9c0b783eda1edc8d0e05bf03c7d0a5936a2171f3bca171e0750279213a491fde07f99de50fff03ee21f781f7d3c320f6c4f0603d64f1ba43911c1c3bac3ffc9e248f6643a801eb40ef207ae079b03a7e748c1d42788432de75243a7c56ea87792784a3bf81e7e0fae9de50f3603d701de2777c2cfd5bac1ec40a94054d054f85561347006e84374a1ba91bae868803450345c1a3c0695069f034bc1a2c06a59b8d07b203d68b5709dd6893607afb3ba275043d7d925cc8cb1e3f07ad07b381ed40f644e92275c81d9909a44edc02d093a95149f392e0f620a46055b01684925c886f272583db90a540a5707aba3d59174e0a7703d8212009d848b7b1d2eb25408df2c11b069f218d40d100d4687ef07b1024802dec97bcc22a64a4a22f80d100531265b08d6026b02d1c9d648ab7206a9249243653a95149e4ea344378c5d11bcc8de705bf83a388df2900d11b8b39f9b66c3db91a1d35e690fc8c2726ef4a39a74b229180a9c0a4f07af01ed40f6407ad07b72343a6cc43d780f6a07ad27464a2e86834dda82811232090d88c27180a32848437939f511ac04d605a38c5d12eac07aa43d9037992666b06606f3840358ccc1ec4b72d39d513fe055d02ad05d590f640f672725ce6883d883d9c2320076643d9013489cce855e055b139a1196e05a12538c92ca66f0f6ea72583db99bb40d0e2623215500a540a5707aba3d59167e07b11943abe3063840de7037e01c481cae0ba703d83393909200b7b2710c41b824802dec9c430f5a0f620cb7068301684951523c69c888b7f1edd07b107b728dc51b4c8da7436a21b550dac868803450345c0d1a0d1e069f01ae80d480d6e034704834092004004254a1ec40940893e420a0205d109e4e22429e012c511f6050503282993a6fe172b8200212a50f620480049f234f91a7e86a0434401a281a2e0d4606a781ab40d7206e806a701ae00d8006cc035f110e09bfc8a8e029e814f09bd00cd64258a18940ba20c862248a16b5083015a2095287b19bcf04a943d888dc51b4c8da7436a21a200d140d17069f035ec0dc806ba035201ba8154c902302988335946e012c609011e1a154c90230f59a14c419acc860224804b1a1d006914f59c15746206b19c06f3ca3483d881a000a94054d054f815482ab09a38037421ba91bae8688068b834780d2a0d3e068b01b500d4a4dc51edd4d8f9b8907b49b8711d39b7907b626cf136fa6d6c13582eef31229b604b7c8df304004254a1ec4928c47a123da0237d11bcc83c6674012a80971282a156c0f5e02cf4d79a6cfac84482064c4866d303d785b4d34b60f620b3708688463c616088df59024456a081cd848637856fc1ebc31db66cb9040c167f35e69b1e301403b3334b509ac487203d822dedd2ec1001095287b1249691e8423a608df446f320f10970108f63872d5c07af4d79820021ec40920434a447f81200102e85050427c0fda697223580ea04d48262423a7c0f580f3626ac01de09ada4c631ebf057a059b83d9c0f5c07b10aeb111591e3e8ba723c1a21bc8ef6458065048c76d28900da6436b21a201a3c0698907309360269135490ef00f6703d74d3387afa1de01ece4d4d4437c7baa1780c75599c08526029249528267013542126b513470b2379c1bdc074803d603cd81d3e07ae03bc03d9c1e3ecd3307afb30186016cc5a17b24cde83d8815e8166e4a0f021ecc4983a801eb01d3e4d0c449b123200ecc8f3603d701de01ece403143d882e9c0f60c8a122f02309c2b7e8da6436a21b590d100d17068f034f80d48068e0906847e093f649fd07ab321747abd338c99d28750079b01eb81e3ecd0426278f5f83b321d401e3e8ba70200a45a1795c402e4a148c7087a26047104578379c0824870504a7b1ca1124e477b070b2fde08bc08dee02f2a309c0e9054120ea13122080084a943d88424408bac7aa09aa04d61d8f49ff2b7f4c6403b321ec409a40b3f03d7132d58f808de7039c0a77d86a48c972630818f063888f5745bd812406e70175f17af325401a7c8d3f434401a281a8c06e8035601ae00d984cbe031b434c83d88424d1c2c8dee03a412c941eac848020cd42388254a1ec498f6855602ae0424d6a268708470b2379c0de40dee06f301bf00e240e57039c0a77d86a4871803a40bdc098b20c97031e12c9498b407b047ab23d5d16f64bac02401046c092037380baf921f05ebcb9e524a8108a998ba4bde469fa1a810d10068a068b834b81a8c43f4036001b300d3441a1453b813159cfd31390f6247c057c60379c53bec352464b82e9c822c07b047aba2dec0920175f17af308a90d408688068b81a6863be414f88ad0b4798c54c4f1e3f04d65ef92f6b608b21d21617c424e0b324b3b98a7048d5b5b073898970ab60849b0d4953be8e164a01b04383d8908a909428688965b052c62a34a8e465b81ed662450d495ed6a77e0f63217a1e6c07ae260aa14000a02050202a8015381ebc07ac261d846411e6f038e1ece1190474f83cdc0ef04c33078fac3ba510446410f6205a021a1a379c1d0c0f3703d521ea516fc46f965070309c2b7e8f5646632331d1b4c8649029b01928191e06880ac5891cd0f608d3e07aba21be4fec2dfa56b41eb01ebc0f37259192f89165c434346f3837981c0c0e57039c01d001d0c4c051ebf086f6017040145e7219915f562f8e61a92a77d5ee04a98208b0e3616440363a0733a1cd10de006f2070b81d140e5a4309420601070107c049902c2215d8196c8bee433f033ec21b4058d42c902eba1b45038c1ebe8e9f03bc4bdd88ba2fd6a5edb2d165d741ec4975acbae47b392f300ecc84d225e79251821bc059e08e9cb9d861392e8c96772dee0ecc85e643d8813488f42493e462712ee0968491d34344a34590d140d1706b30357c0dd40c47027512d0e454417990f62069843440357809d40c472454230380c4a786694443c7e1ecf2eae0f632e429750cba742690766a5d291c35641e3c7e0ecccba24437c70d83d892e6c928c059e22ce90d0d927f2dee0f620c2725c7a2cfc86868de7039c10d4953beca9903d822dee593d2ded0f624b83434c21a690d100d170687835180d404b7c61c30b7b90ed07b1046f222fc08bc45b44344108a916f6c71208008fff03d881678868698770d8d0379c0e70074017c730d4953bec1161c6c2c8806c74305818e22325c1eae8e67424801bc016f6074521c3908a96e8404a0659290c250d100d3f435023d59104c0ad7036681b440dd0068a068b8205d0b088696034d02b7c0aec419a05b7232d9917e0cef176f05240293496186074adb83d88237d11bc9091044f8114408ba43520bcc87b120a92118011bc8698591b01a201abc06b202751163d181c05f8915106a0468b81a6811bc88bf022f45b49ba11082a4a542f39835819920af44ad405d383d9c1d3e07782589a21bc8ef88c270adfa1b591a3c068e086892b843b352bed962085a0805507b1257e256fd0b3c076663bd83699868695d6250481a201bce07aa4a2401a600e54320e046f222dc175d226291331be695ee07b1078fa167a56d41ec4953c46f94613856fd0f608f1f46d321b510dac8688068b834781a7c06a403470483493f649fd07ab23d5d168d21765b4c434351c289f6d1bce0e862a091da93553076642691283e42f528083b141ec46deae5e2165c0b3702cd0166086868de706f301ce01d0c4a9c074f83d9c0f624aa4237ca309c0c2a0c2e0adfa331d198c8da646d3a1b510dac868803450345c1a3c0d3e06cb8367c0d9c06d2035201a389532475d25560f2d580741ec40eccb05d078fa48342e1ac9fb242e8f56857d92a7d8e2ab05d05d3c72b85d3816f016fc1e5a15fc057e074fc6f9a003b04385e72c125195c074545f721bc0180c0e6702c2216e02f2d29ad1e6e07ac25448f6e85d3af5b868303cd80f6a0f6725404a8182002102494283aba0f5d292294fa8f5e2537119087af129b81d3e077803b3329c00f5c4a6f426901ec40b4248fa6485b1c485278c61c78fc2d1c62e8929186870f37079b128ec947c4a6003d7129200ec0077448ea11c5e37cc1ec411ac0502252581fa40ec0078d07fd01ff81f7e07f1459b91d3c2bac059e03e4b2931126c04d2021ec85ea516079a868312911948e4a141ebf0fcf1807925883f0d2901601e0f2758bd87e1a50a128843cac2afc0fc4ca140fd5057a074fca3283b32c05053c28de706f30395c0e7104568f2407ae24362309d8ea41686497423ee2c8c1ed81e6e0f5e25128c249184e31d494434a2302cf450282cf2d60859fb15188ea309287af01ea562f20f5f650a03db9942c8aa7029c122757a54b69c5b4c91920af527ea0a04473b4adfb229036b4140a3a6d00c12b7e86d6581831e8a4b888c786a321a910d100d170361034580da873f2126c298b4b1ec968a44f211f9819414909398e5e20a4cc316196e0d06061783cd80bcc8fff03d8927910c72063a0334019a80ebc0f1602f4819980ff8c9e6077331ce601841408166f25c2286a49df07ff83d990f65272a126c0a4f05c31273c93a68502059b81348087a0e9f17e508d9e43241d880e98076a24e74942846b48658281121943b34128111fe5dc21ebeb21103d6926f90a0407b403db126200ef2499703a601d423a8526c40e9c077503cc83a780f24079803bb11cfd16ee49750763aff6645e410050ea049964477023d811ee074d077f81e280f1849a4459b9265c763526740b7c49750763322f10b3c0a467bef0b7705c7125d41e0e8ec64e76497882df400a83db03a7c0f58077807af126280b7c497503da11be5171c47650ecd0b3724bfa2ddc92ea1d9a1b4e86d443450345c0dda06ea09138cd6a4bea1e9a39fd25ed0b7d1d068df29cb464ba47388e9f8b4cd3b0a75f611ad002a201ac71e58358e8e8214849da4b1819710dc886e64eb721a201a2e08778ea304004254a23bc08f0434b0ec50ba75b8b0b8662ed0fff24af234387b343ffc1ecc8f5647aba3d7d171e0f37190c2379c0e120779059fc7be87ab2c8607abc35ed0d7c8688068b8343c0d4011d390ed0490053b8477c49f517318b9e474e189e8bf62c7749402391c8b282df48bc8ac22f70859b0134a3d1c483516fe0d46434401b90197e8cbe432683278f3942dfc23a62f5e5cbc3093cb39c1eb6495c31be3da4341a4805248d0d00055e0687099f9920087b20613b284a490a2ada48dd24450f643284465b83418184f24026a26c90e46f3832dc1a0c490046f30395c0e700c276347267e03d910ea07b74d44d1bce31d51edd05c211b8a36990dac8688068f034f80d1c11d30250a23fe14941ec80f5c0f3603d881eb01ebc48f545230293c0f5a0f37911707b503d6c8f1820022dfe45d5239513fe050203bc923206384328746f38395c1e6e11906464c8ce83bcc8d68200212a5730004a15b7c04a082f3235190d488688068b81b900da80cbf463fc254874f921f9099c04d607b381d990ef048cc91853d9d0806c075a463b1c4826a8c7097ca41359aedc13583b34170891889b7c23a705c20dbe46ab83a80c84643f42cb9b19c12a50954045c90fb0b3789a505c81e3f12160dbe0bd7923a6091f215f0817a018076ca01807628763a293c36f811f87625062e0313122a866b4213c4e74193414fd1e220bcc8bde430c2c5a46d3434780d1c10d18ec907b042e08f1f82811178a44e06d682d01190868f0c0bdcbc43d7d174f1dee71b0b63a19100399d096c86f005df82a1c1c2e0e2603a281d24236613361e3e84d5244321d400ef2c65a0ea0077922760701d6898b65546f38157612951c1a37cc1154236436990dac8688068f034f80d1c040042690bd79607a12865f648de706f30395c0e7031745f8147108df30d0f434721a201a3c06e4036b2f6f8617c72c8683030bc870a05898d35040042151a4583dac85ca18e47c08200212a52bac483a42a501534153e155863da0c2c1347006e84374a1ba91bae88df434401a281a2e0d1e034a834f81a5e06d40352856fc8b98483c4255012e0118e84295fad040063f184a9a3dfc838834731fe87af03cdc8fe28b7723d42309c185e15bf46d321b510dac8688068b834780d300d3e211521a900d1c08de446fb0e28148c052402268c7d80f68066443d681ea90f640f6e47ab23d5d88ac07a942a0834380a6c47ff055f22f1821268e0f4384238590de006f206f701d040e9407481f9801985191e066e43188cff8392a1c991c9c86f003790379c1c4c0e6f03a281c581d0c3f300330a323d2ab51f7d148c0ab6055b81ed00f5a47de452b81ec81eacc7e40adf82dfa1eb42df98f4412c508aa898604172fd6a3ed846641edc8b868f510d0e03da01eb40f6447c146f383a188fa40b7e8f510c270adfa331d198c8da6436b21a201a3c0d3e034702df88454c38a029203d591eae86492b3107098f4b3513650f47958e0907ad03da01ec821270d0e0cc8855c05cf01eb40f68470d1ebf054a02a682a7c2ab09a3803752375d1a2e0d1e068b01a9423a6c7fa5f94438521c5432e839a8d44c84b4c26823a70dfa0a94054d054f85561347006ea46eba345c1a3c0d1603528474d88f456fd0dac90488ec9040145e721588158c07e507e7117383f142dea3c4c29f89eb419063c3c176433e48df98ecc17990bf405f9143d066445cf02e9c8ece8cb7068711de88df285bc0f6115bf46d321b510dac8688068b834780d3006a403470512021a208df446f2c7f088ac07a942cf0b581311c46645bb51be68bc2a04a1b4c86d443440345c0d3006a40a24473e8200212a51ffe08ef023c011e812ac04ae07832b6a45f548af62d1f0d0f8e4147358df3078d03ba31c952b7e8da6436a21b590d100d17068f01a600d48068e0868c300a0050772a0050ed682df46f9846f2b77408bcc7ca8b9e10d18b992ee20ffd08d6201831cd2398416f87b751cb40b7c07a81877079aa397216f83d441ed2390c16f87fdc2e1a015c1d300edaadaa8df3040142190249dfb951675613443461d8e8b860ee9471d1e3f06a40a24444f86874712a38ba15680b40310346f391c456ed4bfb86d92b76a6124c00017f32daaa380adda8382c0e0a383099f81edc8b3f21292c6701bce0e57039c40f685bd8f0685d382de83d8515e88b9e11d38b930ab70806a1d151d1c874843780379c1bdcc39e8bc08680055b81574201a8d0e03a2a1d191d1c8748437801bc81bce0dee06fb837e81c0e0e56039d039781bcc0e16234f22cb88d4e88d6028102cdc8d8e413303bc03db91ece0f371a2601ed48d9a87ac03d886df023a60f5f478fa2e9e22c41ec40f581b7c23572c33088b03d7e10de446c079b810010952c6b84477811e012be04b003c403c580f1ac4b8234e077587b723d9c0f6a07b123590c642334cbe507fb207ac0dbe03c7d09a431c442002e600102ec29284c746a243b6300c223643d7d806046421e6e467643b3300c1b6541ed40ef11a6e09a50d2a0f631a42149e04d218c4b1a3c8acc92fe031c21a2061be0da64e970f678d1b0a4f08e9c367a341214000a040f5e234303d7d805646420af40f37233aac5d08c8519c88cfa876c60180c0d223643cdc8cecc67958ba0766a33bb00ac3b34db283b6cbfb83b34c0500ecc9db70f5508d603d6118708c7cc644232e1199c1e6e4668222f079597ca0f1f984610e148a96144822b3314d10d1027c846d301ba08b1a3dba09a40f6e45278507836f8121621ea908a95ebcb6e421b390e7c09428688213830d840c708da606db81ba0425eb21a183ca339987a41005179c8ac60563918d80b3d11b208028bce631aa1588158c0ac722e701f890b3d17668c400f372318215e865fd18128bfa918f18460c2d1870a454b0a241159911bec53443440cc204f908da60374116362f6c13481edc8a4f05d3b4238437917a08c1091d34687a1a251a2c868e53eca43788b9e068803450345c1a3c06e4036e01ba80dac30791edd45f322feacbf81e6e0f1f56808c3300b3c0f6e43d82b77dab941e840f2a87f156808c6d4619807d147cba3f59148ed8da0af4118f0868b16388a000f3703cd21f250b3c267f425926968200a2f390ac40ac603f5317380fc4c58e21a3410d2224224d80f6a44cb07af03cde2e6d1630611830b461c2822dc8a9605944a24018a44f9114d286ea179a0b42c9e20b3d16168b60457a21b9010010bccc152046f21178117e31f222da21a200dba0638533ca31580dd28dd745ef21a281a3c30a5069781a962cf410011a1e0d2e06a3459e820021a080aa4155856c9105480dd086e946eba1a200d140d1e034c034bc0d4a08de422f022fc8588205e6134459342a9055610dd08dd74344034780d3006a5623d437e61bc944886ab835bcea3c18b827cca5d54c0515a02f3415482ab086e8437521a201a2e0d168acd11902293a21bc286a076662b222918153c0a9f03bc115d629441a611a6e8688068f01b821b0c1799870a45664344036980dd007ac03d88c2308ab8453453e423db9501e27d217bd06980361453483bc01ec40f58453222af214b22aed157089a714a262a00f5f585a2463c61184385045b81ea9641c328746f381c488a961448046fb151563ed115a1a8c86a443440345c0d8406d42c9b4534436121a2063be38d85b1d01ea51cce8e6e4378037b81c2e074503a481ca080388aa783a50b0762290b0682a9055610dd086ea43440345c0d3006c2068b10c406385117a8a228a4602ad014b014ac0f6703b3314791a0d040e0f62077807b723d590f5844d218c60b62128900f5f4e788d4046704d00689d807b103d6113c41ece44f4227bac5946a02448e2281b034c1edcb41d0f612e0c0fe32f4a45539e1e8687a34590d1c8688068b834780dba06ea036b321a87afad24860dac1b2891c425246f3c4548a1a9139d0ef044e52072445486efa5e6d266686f002652dd483bc113555fcc076648c68ca1d1bce070503d82d8e83a7e1d4d0ea9855606434445616c7100957a54c24989a28f6e4683272e8bab21dd139e20d0620130a01601442cb884a48de706f301c141cae0e7608c801d99166e07ac225ea3bb81e8d1236896cc4b82246a1f905f283f5e0f002f940f034133225522918895c448d43c0aa6b860da3dba1faeb63a18368c6d9800c12a5892485cc02e683f5d6c74306d05d38c6d8636a07fa43f923e990f9a8d0603208b5e1197e847c032801b91094c8688048baee183bc448d829a1195853f817684c7cbeac7afd1191148c052c02948295888d80f370a1a9040d1eac8f5747afa34183f302f9405d381ec10c820cbf437221b950dcc868803450345c1a8c06b9036081b341a9c06ac035c01af9b46c1005179c8c6602b102b180be00be61cc087e287af03cdc286a445f58a80f5fa22eabe507afd11505bbc0f6e47afb034c0f609e036d6b07a9450307aa87b72ff28e03c100111bec30a11bd069a0352036d811be88de588f0c7d8627d0e85148c055a02aa01ed4232043d74597109491bce0de6037e01c481cae0738221b8f1f94edc3f587b381de00ecc84d2059b9108d10de11d36099834591a2e06ea03d610e880f621b7c07b723d7d1e6e2f7063a907b103d61106d1a0c155847b73046c14ae3d5a87b00f6e42950295c84940f5747afa3cdc1eacb20e17b81046c63d0402318ea2c711090004a1469f234fd092037421cf281a200d140d46035601ae00d9843f421fba14f419ac9aff066f8a76e11c4408c8342865219ad062921f781ea90c5a0a775ad504004200b0fa0102e88260222a11a58dec10050bcc8bce42128104915ae0584456f815d817dc84e905f7813f917bc88b70304842e8dbe43bf8a1a81eb21e9c35ed68070d820ef00766478fa1348874c43b221b001ec48454c37e03440343c1a8c0da6037410d9c643410d6211690ef56dc8439f3da10f6e452b83d59618a8d3f58e221a2883f48c86064381b68627c21bc23a6843d03d88167836f80f3707af03db91ebeb1d457c62f70a1d1a474d2b1d0e8a0f630e1e0f6255620b3d0d565d381002080084a961c7812850940891e02468205d11f404b146a321a200dc80cbe465fa327d056c1a891a3c0dcf065f30bb865fc149863963173618b15584935c22a8687a1a390d100d1e036101b740dac9ffa61344377434401a60623c86a558011aab86a301ba2115c1a394fb2b0a57a65144846a321a910d4a8688068b834780dba06d406eba69b826684b686df21b811a2e0d1e0350034de1abcc28031c435ed0d7c8d7e43440345c0d1a0d0f0350034d80940c35009430f3703d601ec61a641ce01d0cbece080088df446f220b89ccc1de21a442cdd868c293c242c24fa8626854e054f02a7c86783c7e1c9c073502f2a199162cc9118467f1de88527814900a4c431a03da83d780ecc8f6e47b390cb81eac8f5f47abb0bc190c4100109528b37185a2463c61182fca0b122237d0954108f025c0f36853168429040ba231d5b561a261bce0e86862f086f03b3210f617ac331d198c86490647958b83da83d9c85fe3c7e08008b3718582237d160e8b06420c30b58200a2f3908248aee042f0161115ac0bee430837858a24311ea177a21bc0ecc843d08e9a34591a2e06ea0aac06df085e4c13361780e5787b73045e1294379e12944642176c327d062c10010bccc253214ba1008858c0774468306df0730012162168a48351a8c86a44352a1a201a2e0d1e037081b900da80dd7065fa337c19aca36b05fb064582f3212850940b0bd46a321a200dc206e4065fa337c17ec4b0a09a442be1edd04a94258a1138211e846c42cc88c78200212a51a0c141e090b0db90094284a04417023e8853e868806a3012c5130c046c434ca1a691a6c868a068b81a340d7806e20373035f8197ea12f466f814d50c484b0a095286982115211b10b3209860463ab6b0258c1d9909a4429216ef0e5e6142410011b4c86d4436b2e5e10d100d17068f01a601a7c06a403470128184fe205e0800c264040bb09f1242c3dba0952848c212784b18250a12810918091e07b72db9084c64270434401a600d38424f120f04a946a3035e8096284b92127a1a691a6c8d17034681b981afc77ea36f83dba0bccc25e43512484c1a3ceba2095285e64250a128108fc048c0258a35190d10132109050bdea1280766838481cd582ac134a12141001095284b8047d04e6423641005081c04101943a379c0df80e570222c133a0cc83d78843c918f07afabe30650eaf7006f383a1a0aac10010bcc863420d0a2a380a7a0a1e466b217f0509a883609bb270757e530bf9847311e8200212a50d300d3e046fa2379094284a0425c020b80852098621a907aa60e8908412ab086e8608d81a201eac869820e92237d11bc8536190207a9a0f0b008c63d0411b2089908107afc34f90d408688068b835180d34c47a0b122f8c1943abdc01bce0e8620ea0331d0c7831c44254a120009428d3e469fa1a810d10068a068b834b81a8c0696036001b300da0069a06df0237d11bc8638533c8ce7d095404c51ad7045587ab307490a6c0a6e03d4a44611bce07380743107501ebea70757e516e797b8105c0663c2eb8f0f42f390cc88b3707afabe30641c328757b80621471b09df606f38c7111cce871207430a77d6e7006f00663a325c1c2e074503a48bdac1eae84900250234f90d408688068b835180dd006be20d503d590c920c8f607f419a03d4a18d083428a76055f300710a70046a096d04a945532408c0a620cd64258a17698174d9aa087504d582bc2f8c1943a379c0df80e8607af01ea9631e8a0617b80a77d0f528cc7464b818f06388b7381c6c2399d0de0074517b583d5d092004a0469f234fd0d10068a06a301ad00d7206e8035c105c9821ca2eb27ad050517ea93d685e73058c82cc0f56590c019240c940bee430201890b86cc7a082361558643506dd437021a201a3c0d3763bf04f508c783d785f18328746f383a185b48af7014efa331d192f053e0b32046008c508de98e22dce071b08e67437801d145ed60f57453b81240805a84a0469f21a810d100d17035a01ae40d7c0505428ea2a99204604e20270814c56cfd047c823504ba08028bce42b102b180b0a1f8a650e8de7072b83d785f1c07aa47afa2818166e162443d4a114011beb2194340b08ca08d8556082344113823336dd0dd1118f07af0ca1d1bcec02e62fae362161cc0fb0b0d0b3717e509c1d6024848109434023638b08d6201803cdc0ef007b507af103bd0ab40f5f45a3c10293068f1fa06a8a7851bce0de6072bc0758e77219417b14100581ee2f3a08008415300d05765efd040145e72e60d5ee0057605770be68587500e481ca89ff028003d7d168e310203d53038581b6c5d28063038a1bceca1e62043d7e81ba3d7e09eb0342800e40084f90b0cc85a381ec606b437991bce3166488c21510ef5d035161dac5d20f5903365f648de706f32fd3823408cb5470e11d60cc88f6e47b38341881280cbf437221b990d100d1706a301ba00dd806be03651029d2da82f5c11c289f6d0bb00bbe05df819b919bc0cee05d783359157c84b64326829d81c1e867c4378018b41bf415420f550fff18e10ca1d68e80de703d4a1c141cae40754bab2d8fc39e28f1f42ce248340c4c0624066b301488cb417991ffe063c20260be306384328445d38ca1d68e807b046f381ea568388c7f032081c000e0a0e3e072b83d596c980f1f603aa15602eacc06e0a0f248580b38c05f72e504015e6da2eb80b1808af08b48d0882c2c17990ab017564a0f2485880a4405f091202f79241a0da6436a21a201a2e06ea275d040045e72181024140bee490681800144e847c049f22138300c88267c3704a945470299809dc141c42311c70833225b505eb8238513edadb240bb00bbe03d8219b978468c7f031f033b80dc8a2a8055f21a2014ecb63680620f5f45a383db9149c0a4f078fadaf5b314c5f07afc15e80f6b00ae168cca1e0940b0f5146f0f67805330ee8001400a56eb308013e929869a0ea7bf84a7ab639cc1435ed0d7c8688068b8343c1a8c06a0618b066458e702af90a700539025b219b90bc206310266a33fd09fc9dbd051fa58686f326d591bce04b23b9b04d602d03ff690e4066483a2a1d210de00dee0733838586d9017960b922d8e13b1a53f12068af4a46f3813241bcc2f80096d05891efe229180a9c0a9e054782a581d3e077903d681ed00f6c3fd7468701a100d0c0f5e0200a19910f64066e47472379c1bcc3fdb444b0225dcc34f7ed7fb09d36149e3c7e1e6ec1760f643fba43a80ff09149c052507af0ff241e6e3fc71943a379c1eac90215bbf0f371e57253e560ba894706f32379dfdf43cdc1edc85c91f55bd0f9e2e2155408e40bae29653fb61e3f21961e5aadce5f0d4293c0a4805261f5e215540ab00a070daba5d591eac87b103bc03cdc0f580f5e07aba3db90ea0058e1da90fb1c7e8e3f981fcaa47e11a2c8d1703750fe3c79e2fe5a0cac3f8f1fb706649fc801ec10b8c064a129f32879fc622efc7ef005e271b104015fb885c097ef038d845d7012d91c1e8708470b21bc00de40dee06fd01c841cbc07480473aed35086a53221cce8736437801bd41c1e0dfe1cae04b68332225fc7ec211a343a2a1d191d1c86f003790379c1bf40e5e039e0379811ce8b177b5d0cef0313033590dd08688069f01b08080084a942f3218980c480cd643752375d1a2e0d1e068b01b500d4a0bde4258a2b9808fc05824aecafcc8200a199110de3ed142e301ec17e5c8de7038483a38175c14b2425b2245c10be097f1ceea2098173e05d60337233bc7cca6bfe0cc88656234704014332231981c0c0712071f01c880e540738074302eb87dd0897f05df8fc450cc006560657817580cdc8746437901c301cbc073c0266a18c810be16d30b2d040145e72fb5073ba8826020e81078144ebb4e032482fb90c0806645f7f819b90e8c86f203863efa862f833fd1d2e8dee070f01335122e062402002179917bc972146d3a1b590d10068a068f034f80d8406ce036901a386e52127a08028bce4332212d90e108e164379037b81cbc07481f6a8fb5073ba8498020e810780a44bb4e1cf384e8832b12ac8200a217c0860148a650eb63a19100e3611bce0e67470301bc00e8a07497a010bce45c38c75d0cb005dc182c2c8801bce29a64306830782cb4fa9c0ea0363a1c6c21cd90dea0dfe09682faac1e6e0f57484a21508119e0bbf089f0f6a023a41005179c8ac60563bcd083d883d787d440f3703d63e948200a1991112c08970226020780ec2847445c3837e90de00729039701d15efac1de07d1c8f5747b7221bc170ef86a08028f5747ab23db90b8c0b8703d82f86976963e5c448b8217c73ba8826045781074083c3e7743a32f9550de408cf0381049883322f8a8769c066e467782eb821da8de707030126112fe08cf023a291c10a6c07a945cf8f9750d100695069f0127908fc062604530553066b41ba1e79c10057c9888af022c811c073ba843178d7074543a323a390de006f206f3837e81cbc0de678c104015f118f89c08e8885e04678e775083c3e4043a4237b81c2c42520cc8be2a1f170ed380cdc8bbe032b02eb821da84b646f381c210e2407220379014890e94117509d10664455382a185bb8289e1c7c8de705d710ed86fd21bc01c1e3a5573130401420e8e77508cc047446fda1bc81bfe0bae0915040143322dcf17af40dfa46fda37f90de006f2037a8377c0e020e0f0388038980e4007290397039bc0e9206f8038b0391c1c9e3b231cda8104974ac3989454311a3874fbdf982ae8f5e8806c1d400ef2f7ba129cb2f20e0b05d602f1019b9164e857945df0317c2cac1005179cbdaf44ff814000a0205501eeea2b18158e0faf03f283f380fd00f87488d011a1c75c3cdc693007b41edf0f6f50f5a040143d881de00f5487ac03db01ea508b43d481ee4a209808840f1f5bc231c49841a1bc01bbe305d02092119408e88dfe437a81cd87696e36210de3d8003db01eb46e90373c48068e3611bf486f0070781ca40e5c07490a40bbc283d93da98200a3198115e04711cb0041283d63da78457b9dd9e9da1a00155c055d068701a100d0c3d94443781eb5ecb41d150e9094274378037b81bf40e1671833d7a03da3d6583322f5907ae88eee077f01e000f120f17033721d151d1c86f006f3837e81bcc373c582e81dd575ee0ba71e0d0e67439b21bc00dea0ddf06ff3d7383a2a1d210de00dee06fd0385896841eb5eb94f058200c3d781e6e3d675eb603db96de63c7e0cc8b05d46f321ed80f6855e20f682fee03db100d83c203d181f6e07e407f701fe0202287fa43a2a1d191d1c8748437801bc81bce0dee06fd01c301bcc0e1617f72f51d60ba0bbf0797212d976268459023439868200abfb960ba0f2e5d89a11a008e888af022c81049096c885f099b07b11e93a21bc7a5007ad0200a2f397a3c07b47a610d1e062b166c83bc03cdc0f6c3cb542ad0f43c1e3e8ba775bb3b5778933cc503bc0f4250f5a267a0200a2f39644c3d1a456302b1c1f9c07e879a10f371e5b215687a263d1403da3d0f92f18ffe83a0a1bc01bbe305d642131c21b1d045a160ba045917fe84b683d68f36079843d0245d383c7d6e701ec279dcbcf01e3f04014332211c80bac0bae17e0819b9251e91dc042f8a6990caa065609333b910cc9066e467793d69d7c82e9dd0541ed00802bcdf47a701034103e32875b1d0e3611bce0736437e01bd41bfc044625a13cb5478fa2e9c71521ec2285211da0800bccf0bcd040145e722b18158e0fce03f401e5176ae0bae7995059818518e7a4614c3091160d363a1910012d9119e0bbf164f0d060dbe0f2f5e60ced5c78fc2e9c0ef007b05b890f1f849b01eb40f680ba71e558f2541ebcf2c260ba373c53eda2eb81bf48bbf22490f371e562c1750f6cc70a0f6ca6260ef0040042f325d5936ae87b05e11a1b911b9c86880346836981b5c06c4031202f7921880c9e0573018310b0489c62baf0f3703db03c7d1ebc3c5c1b9e2bfb81bf48dfb46ff21bc00de406f50707838980e52072e073781d240df0071607238393c29020bce4332217880bac0bae1d92819b9096c84ec02a284a3d23b81cdf42520251817dc88af1e258abe8332217880bac3b4d472f2397d0de406f5038401d180e1c47b20802847444578ed3c2094c175128e0ddf46f321bc01bce0dfa038483a3829020664423a21164096ca44d2965078d42e4877588cc0523029d421bc1d3e177f1db00b778788407b4785104004254a179911de0478023d012c0095c078d43baa2e381e0cb6f71e11a1b910dca8688034501b340da20da603660be985f548bde457b9434879b81ed81ebc07ad03bcbc1f865fa32f95ede863e5d3d0f6e5dff83c7d171c07b05e0a21ec877ce862436af04754f06047683d90179977ce97564daba3c7d76d0bb8e4372273c50d10057c06d3036b817bc90c4064f0183109da04e210c414f98200212a50bcc8b9702e601734095a0f2e45c701fc95ae030e542be02be828620bde46d321a200d380d9705ab216a908280641120d058e17f703c7d171c3bc142c48dcf11bf486f0070781ca40e5c07490a408ef090f608c7f065fa1b910dca86e6434401a281a2e0d2e0356835780d6406e8037601b681b7c0c46066b229f80c5a06246d8f3b250f550b8e1b9e237e90de00e0f070b81ca40e5c07490a408ee687762868803720eda0764a1f160bcc86cd0368836980dd00bde5dcda19911ffe0665066f019b9177c0bae025b225fc0a8a04cd464f02b98176e091716dd3b900cc9066443d82eda1771c86e44344035780dd004ea43130335919de468e095285e65db421b910dca86e64e78a1a200d140d17057d035180d5a0d5e0359036980dd006ec036601af817bc90c41db8214f814fc0a770258a335929f28481509b04a9495fa4c6509f0943e02608138875402a9a0bcc8cbe465fa19040c7c14fa464f81938eae41e4961a68fbf45c701a201a0c07da46d3085c57b7c24d80f580f3607b383a7dd8cc11c8119e046636730431769b0a6f5b4b05e2058b8b2782340ed210de0ecaa08028dfa023a222bc08b2045a1ceea10c408603b3543a323a3d0e9086f2037a837b80e300714070b38bd8332217880bac0b17033722c9d0a8806310398213f91bdc1c6a1c1e0729039701d140e92066442f137548332211a00bc405d605d7019b9096c854508ee0468894ec1ed475ce3b141ebf06a24d9d2f6f83d8bb118a1987c682c4b6f39d7ea10e80878077803d701001102e8d0f468b21a390d100d17068f01b900dd406d60aac03db90bcc927d23dd058903bc01eb875f03dba104ce5c21a0cdbce080084a942f32205811de047803c6abf345f988d3e43512484c0d100d1e06d30373c8dac32dc0b8c0b8703bc01ec40f5c3a4d44378eaad1ebe84a948fc210e808780d0f4344a34590d18868e4bab26d5d0f608589034401a281a2e068d068f04d090d2a0d3e0353035ec1a5e06ae06b301ae80dda06a406af81ba81adc06d602cc048342ab03ab50258a231808fceaa20bcc848e029f024f9154cb0091d50218900a3484e217bd07ad03bc83d79d4acea91151c0a7e09540cd68553229980a6804ea36e504a942f3218d019cc121d027d233593b5284c6033e230584e741ec81ebe91f84687a34590d100d17069f01a90241a3a895d2e87b0879b82f390cc8ba78461f818800be4373c46fd21bc00e52072e1d3d211980bc416560af205e2164d2fee1b9e237e91bf68dfe437801bc80dea0ddf03808383c0e200e26071781c800e52072e073781d240df0071607238393c74be07b674bd3a590f6139be08030a57029503d595eca3d5e74a8ba551cc4a2eb8968c150884a412a51eae8490049f211f80962897f2129066443d682e78179c86645d09a17d00bea0c3f0310018840f1405f207ef23f996e8439e51cf50e7c06e7015c442cd0e8d572bae82a080085e65d11210940804091f0573816090acc0bde5d13222dc08d0042e44e30f8f9d0f8e8611f1eb9ff221b0400440ba2099c9541005084a3a1844578116408249291600f3a11423a215e51bf486f00e5339881d053a0c823a237e90de0072e02f10b2783db03d79cf8c1ec16e7004005ba10205d123e17564daba3d7d189c39ea1cfda1a201a8c120d714d0695069f01b085f9884a05aed211f80a9806a4445339df83bcb9de836121b110d10068d06a301a85aed45b91819416606146dd160cdc8c2621c30691434921a200d140d3e06a3b5da868b96aa879bb9dc8a16840182c483d7d080287b05b9c0e2a46e78afee06fd237ed1bfc86f0037901bd41bbe07010388038981c5e0720039481cb81cde0749037c01c581c8e0e4f1cc98e6d00824a16d1cdaa11a073708a8725453989424c22efc8d5413b1cd941001084add0e08028bce433221030115e39985ccc82af973128bae024c2233c177e05d603372195823b80bee456f0466c23300424429d2287c09d014820a844a8a09323989455382eb80bac91c20800855402950dd08102e842510b681264251e84b225450bae251f08261cb80f5f82ae84035619611d2171ebdfe099212da186c161211fe13151cbc01799197e8c7f09830bde8a0f0f6e86d321b510d100d17069f01a9098242f7923041b260af4396342a9055610dd086ea46eba1a201a2e0d1e069f034580d4ac38672b685891caeb1c482caa2c9d0af018ca71505d5a08b2239e72548aae068701a100d0c05891ca9adbcc3f0410050cc8b9481ca3a2258112e04b503ae83afc08e8b0cb0cdd36f30fd539291ca22dbcc7fb4e5096de61e3a6de60401433221ea01ffc38b0433721d150e8c8e8e43a421bc00de40de706f7037e80e180de6070b0104908cc085f023a21164a5841ed1c944dbcc7fdc1005721a8896044b81130096804b5075f811d11bf48dfe437801bd40e5c0745039b01624722a36f30ec305890332277c10b8c07585c5403a99456c468e721485891c50b1c483bc81991173c07ad0200a2f390b1238e4456302b1c0fd038fd05d38fc682f3223fc159c38280250a3e1d1a7c86a1423401a200d1a0da603620160915cc0bde43120446808e88dfa43780383c0e5c074517e08b278200ae37d103e0ba71c5207a283db0e31171aeb8be1c6c8e2e98e24e29c3d8477d884b410050cc8b73c57f708aad1bf48de70378037981c1e0e2f020922eb80bac04b64337215140c621dbd251f38be03d52e2a03d8411d508ec8464245105a6638909d7025b22a1c27e416982c9e859a1b8901fa80fc007a807ff0e2a46e9adcf20cc88d0e034201a180f500ffe10b4066e9c538f6e9c50b828868738748254ae135c25423fc159c38964268048351a8c86a443440345c1a7c06c206cb8367c1a2ce1720942b828069f21a850d10068d06d301b100b04840142f322f3915cc0bde45f78189070ec041246f321bd91bce0dee071381ce4175c387703e003dbd13ae0bee43183007822d10ed8200adc945e743cdc0800b85a44cf01340241a8d4646a3a1a910d10068a068b834f80d840d9706cf81b380da40d161c2e0205d6e8a117e449bb728847f85a5c49fc1001095287b61bfaae0a0709496e7469f21a201a1e0da6040ba247c2d5884aa031311e88200212a50bcc96e31ba10205d123e0ae70250234f91a7e86a1434401a280d1a0d4606af01ac80d2c0d4e0362013a8114e058242b302f79218809c60a1f2786519cc0672029f0550c258c1001095285e64201023fc159c04a14992034f91a7e86a04350a1a200d140d170346834b81a8c0d5e0359036980d200696035e01b300d7c06c402c12dfd809d437f805ef2dff809628454029f020dd154c8bfa04db014d519ce16b6095284aa0463089d10ba206420b5b05e6430414289bf305e682f321ea96f5c07a95bf2a23fc159c04a1469f21a850d10068d06d301b100b048ae620cf04015bd821030115e041e020e85b9d080085e645e7234f90d4086a143440345c0d1a0d0f06d301af80d8808174234011d11bf48dfb437801bc80e200e260717839bc0e8a071e04eb82b9c0b04856605ef2181017dcb7ba42aa014a8e6bc19916f680aa6453b027ed0c62468e14be053007ab21924513c10016f02100608b4379f1bbd85b9d08008401469f21a201a1e081742340109408e8841248120dfa82f322f3911fe0ace0250a34f90d4286880346811a01b4c06c4023a216091bf48adf03780383c0e5c0e6f03a282b9817bc8bef05f7218c05f82165a080084015bbd85b9d1a7c868806878205d084a50b60802841e0b73a10010bcc8bce469f21a850d10068d0687836980d8808174234011d11bf48dfb437801bc81c1e07290397039bc0e8a0749038b02b9c0b04856605ef2181017dc8628027a22eb85f820aa708d2928f85d701758096c866e45438477023444a3e0dfc8de707330a62516be172a0e8aa3660378230c82cc015c85834205d1a1e8d1643440345c1a7c06a46bb50476423aa11990b6c2e1c84bc1001095285520aac21ba10dd48dd743440345c1a3c0d3e068b01a940942b6f90941081745738bea90b50160a135c09af026c01e790f3a845a1b8eadb94707cc2411bf48dfb437801bc81c5e07160278a2a9c0a701dcb09f904004254adc04197e86e446e7a4c550d100d1e047f811f81a1e0d4603510205d0962920d2b0704004254a31fc24b8927d09832482824ec88ff023f127082cc0dbd1a0ecc2f4250416613514dba50dc88dcf498aa1a201a3c0d0f06a301a88617a49d2197e8cbe464f048d492e41bc18414db5463d00cbf4f1e831f819aca1c643752375d0d100d17068f034f81a2c06a5618b06e446e7a784d0d100d1e04cf0343c0d448c5e0f608f5f42e2afb298ba0f5f9867866482ea909b8254a179909d40c4f513a27865287c0bcf091c21319122c512c78fc1001241a04801096a8c5d127c84153071057a1b34aba890dc886e5437321a200d140d17035a01ae40d8206cd0374035380d5806b8035f01b281ffe05891943ac7080ef00de703828395c6d1a076642ce2da550ab4d8fe6aee3474109581ea50f54862e031301891133c1001095285990a240d8e8636c0f5743280d9b06cf00cd6429e8b6150a6204b142488176816dc851d56da810b42bac1001095285320811a14f00962848102e8825dd4260882f062304dd82980b6150a7a4f5a650eb1c207ab2379c6caa870502aeb48b9b2e840d11eac8de706f3365582ae83d596c988e074382a1bc01bce0e0f61950a561836240350e8a87484378037b81c0e0e16636b0a5602542253d090a2d294378037e81cac0e671b1f2379c1bcc1db242aeb440838483a38636a900d67310e164efb237b80e9040361d3e362345bd03ffc683a86e446e721a200d1a0d0f03620d8a50b3c3c3a0b3c0fff02ce82cf80fdaaeb50ee10fff07b321001095285e65acf221bc6b583606423c011e8080c2dd61706a1b911b9ca6a216ff8a6a80d10068d031c21b040d9a0da60362016d92c9a06080aeb35ce05bd0d075631806e44373237391b9e9cf11a8081a201a2e068d068f036981b7c06c40351018e14e9635d95af3211100f040eaf03f101e840fb207ec07ef01fc06384c1766bc4b5da074f01dd9af0cd7683cac1e501e3c0f2603cc01e641e5e31c262e9120d2dcf0750076303b9c0ed80765076b03b7c0ee4076d58e10be51ad042de80952b41d5a0e0c6300dc886e54373237394d441cf11a80851200d10068a068b81a341a1e0d2e036001b300da0069a035f01b1011bc88df575a8ce7d095404c50d92a2a9919cc58ee099c04d6026a8bd84683a8dcf4e788d4041a3c06a211b38d67c684e3b1e68343c7e080287501abc223b811ec08f704b30259c0f14078c1a1502de81decb41d58c6073c40ef88a061ac3a135809aa0ec65a0787769978a379c0e0a04a603bb2d03c1d8c8468023aa37e91bfc86f0037a81d140e6ccbbe68fad5ca156e100d4a7e2253d48b61d1608028bce5aab21588158c0ac703c003ebc0fca0fce03f403e1d68540b7a07bbac630140c355a03b62135808b40468095122efd86747518681e07e2593c8794879b8d4790ab807781aa822359a15cd4b10af40b7a0254ad0756838318c037221b950dcca6a21a8081a200d140d170697036980dd006c0036601b400d340dbe190d05de92890339f5a0f812a8674408de446fa6c95098a163b46732d8596ed0d3ad683a8a06037221b990d100d1706d301ba01b7c321a0bbd275183de4d43d099c04d6026a8bd84683a8dcf5a80834780d4423676a210664438482e78849cd09c78fc1eb40f6c34b31a8121e141dbe8b7a0ea30c630619a07ec4a240d03da174d2f9a7c417990dc886e643440345c1b4c06e806df0c25031c41624650eb1c206f381c141cae07381a740b768683a877803b32740c7afc1f111dee1d461d9f057a1a4aaca11155c0ab70806a1d190de4071805bd0d0754d4407aa42f322f3916f42dff14d50d0750c7086e44373218a40d100d171a4881b340da206be05f722fbc0ef02d5654c328a78684e0ce60304084d816dc891704a78f1f83c481dc916f4318c0ea305120681e0fde43cc2c3346740d0b608028bce43322d260692e8c3e061f818800c420f8f5a1503df961928de706f3011a03c168dfa4378038bc0e5c269a44fda1651154e04360e71841285cf066497f7040354c4c16240ef034786915055a68c3040145e72307c22d604fe423484128efb31b583d901eb0690a8ba71a3f87b083b32cbf8672c144819d101eb5a16c235868f89cf1688b175603d68c70842561eaa0f6407ad05d38d1c43d8411680a0834625bb705c21a3501eb00eccb42058c604835a0d423580f5834204e7881ea92eac219618331df092b7916983d701ed00f6a0e9f03bc03d9c0f6431c21943aca115f180de717b801c141cae0ba71a1ca73c41edc8d061a252701d149ed0ce6890b4200f613444197f01db916f4d0760a08344003c82d0a83cb41005129e9168445781049086a058c0b0b0f6e468305960684e34314e03ab77d20423c7e672c342c4a240ce8468023c7e0edc977a45bd018980c48b55a149e3396090681d99683e1ec208ea8867082505c2683b05c21a0d032fd0c7c0c7f5aad06e443732d0150d100d17047f811f81a1e069a0d928474c46f4a6a8197c86e446e7ad0150d100d1e068781a88617abd7a0dc8931543440343c8e9ccf680f6c07b203da0ca1d1bce070504a7a14a414ac0f5747ab2c7110952864119ae8cd7016f41cee437221b950dcca6a2034401a281a2e0d2e034b01b000d9806d0034d01af8673e88df4255014f008aa90232c7707b603d521ec80f6831c21943acef51bce055a055b815500a520a56025101be41cae0738190703d5d1eacb1c44200a190466ba063859ae018a40f529dbd636933b3450301ea50f68328746f381c141cae2fb619aa87b083da0ca1160d8b2874806a379c0e0a0e57039c012a1533c07b056ff8cd480c7087a94314b31883d683c7d0f6cce12095285e64258abf6d089c27e145fb856882f2a1328bcdc17991a8c8d47435221a950d10068a068b834780db206dd037201b700da80dd7031c2c8684cf2cd8a289007b402c7017990f5487b21943aca1163840de7037c837d80e0a0e57039c02e9c0f60b35503d4acd110d308699434d234dd0d10068a068b834781b4c0db7036d01b980dc0063858398313d17bc8cdf0607865d98d831bc831c218980c482dd256e3833dc24dabf5266a4100d0efb334f83a4237b81c2c0b7a18da8c6d83b020f5647aba18e10c4c06240fcc08a7866b42818667e331843148b7fc31c4100108028bce455b81550155e320e0efb0cca808dc88b702130c8a5104c041245770161515ac11be45f7218c0edec10010802844d04138c8a5084a0412456b86f3866068424438aa2eb8094406f0025b2385c177e74da0802b06c44a7a2ab80ab2100d43a2a1d190de006f2038a81c603b7a0412456b822d9981cc77d640831fc034401b7590d42f3937061be005f72180027a413d464f60f6707b72341864ce326b0a240cb6d10de0b3f03a832ee86f381cd41d1c100d3be10bce43322cb7c65d085f6033632d38200a2f3965c08562056303ebc0fca0fce64f107b465a70401420881e280b42cb4e095288de4848811740962b1f2084788dc49a1421bc0ef207b603d903cdc080084015943042e40f5a31c219422ca1d1bce070003828395c1cec07a9478faca8d0ab40ab70557814a414ac32b202372209c102e84250209272ccdd041001080284a9445f011740962881745d3877d812dc0826048b012d908248927094d040146330253d0950a99e03d82ca4408249032021a8b77c0b0a8b7a056b07604186c90860302296b8242024381eac9c071944077d8096c8b7a04bf9c4882ae9c9c87473272861381eb463a8b1c20806a1d151d1c86f006f3839580e70c68e64848f6764e304d502c2a39591cae86f006f381d14201ac6021edcb2670a240341864ce3265434c246290d100da646e306a4592090dc8200212a564a6046e445f011740962b22945330105064ae1657182d22e7d775c8dc51b4c8688035332438200212a511ae089e02280c8a50962884f029f0c91146e28da743450359818ce27da13bc77b6173e25de286ac90223d28dc664781a6d4ade0c7688c541344289095cf43522345c0da8c76a0bcc8698434d246290d100d1703628363c0db00b0f18a7a18180c481862080088174c01887e86efa37990de00de7073381c2484b41cb91cbc86f003790399c0e8c77c2640e4f5a36001a62179c873807430a77d5ee00caf0b5d8cc7826a8f1f85d725e19880af948717a1c610de006f2073381c200e8cc1820bcc86384315106783752375d1a2e0d1e068b01a958fb4237d63ec237a0da886d6468b834780d48068e0200212a508a0089e364304004254a1b510dac8d17068f01a900d1c04b14847881786d321b510dac8688068b834781a7c06a4034730c5846fa237908a0089e364b15bf1ebf07ae63b112150cbd23711edd0709039aaf93872baf8e82d08be306300b1c206f38395d8d1c19910d0a0d070cdd04004250a1281618684290f070d4682980aa685d387b089cc849d86f324ccd1bce070907472fc1821804fe836ea36f90d100d17037401b996f0c14a5680c29597ff4104915ae1bce045b0424836ea1b791b7c8dbf434401a281a2e068d06a301ae00dcc0d7e14ed865d8200a2f39161c8586456b02b5c5f6e2fba1bcc933346f382efc0e1222ac62d12f9446f324ccd1bce0bbe05dfb167849b01005111e840c111d0d464f15a1a20ef7c293c170c4bee5f2885a106f32379d8c0412a512ec04b816ad0709039a83a398304438d7b5c2d1d883c1fa5185ec5de168e30085c31306c611f0a4f0617aee097bd04018254a35191a8e8688034501a601a7c0d2f046f2c3d825041a206d7c55f033241c258294c03088c41a001a0c054d054f815440aa41558437421ba91bae8688068b834780d300d3e0353034580d4a0f5f43d7314d826a861dd7d5c11800c5c16420f5a07b603da03d781edc877803bc81d400f640f3705c78c4606246301403b32135860d28a570295014b01eac8f57478fac315080084a94437840b51bce0de6072b81ce05f8007b04240024f9109c048d040ba12c5104e05d012ef311e48e983c7d09aa052c622904004254a237911be889f02289b2182ae015686212b1112d9f086f08e98bf4478fc12a5167e187717d583c7d23a61091097e84a1980a01d9936342f7c17c72379c0e12c32a168ec1a61bbe8de6437b21bc01bce0dee073381d041d1c0739059f96c184c308c788b68d3e8254a1b95262a868a025c81af029acc1751bbe8de643780379c1cce070960ad0e07070b30cc82f322e380fe490625c7f04a0585e84a182f321b091b0e86c443440345c0d1a0da606df0373817bc926e0c7106aa06bda13e8281010f57e84871d3edc4cac593c311d71ec2e39837450086fd41cd582b438b8600e8538022c09e7825021285080084a9447d823f89384c2e8250437b870b410010952891f24c304004254a128508fc164f24e10856102f30a74a242351950061a920aa41558437421ba90d100d17034c0345821a2237a6118237a61488c465b2511f8613d06c253e421a201b4c06e84cf304004583a2c19159e553e0c4a0d1656d729f651a2e062a52d50c470312a74396c72f2b82b8904b822d308196c72ee483128bfac66b41a610d348d3743440345c1a3c0da606c381b813ff411681bf4046808e905e6540789f200c708b0646df21828a7f41799149e307305ef2303c0c54c17e0bcc8bcf05fb031790cf019765fda12a20a58be965b1cb8261bce0de660bb2f7c0d8d0be3c816c10051d1ca36646f38221808804b325f82179619ac8cdf0cbb0401443f81108209418e10c4843120b3c2f8c60a305a002f2a2ef8177e300c096d05dc02f2a399d0e6a86f006f381d141d0c0cc64663a2f390cc8865506572f6785e7219910c900c8e05f7219503374247d7afc12a51b4c86d443440345c1af606a40906935483b622d1c3f141b592ce68d1e034711f8833e2c0ad25861bb2080084a9433e21bb50ddc8dde43450345c1a3c068906a381ad41aec06a90258a1234131e851d424eabf5508540505447f081783b322d1c7afc58915f94048009431b061daf300b459b87668ef60664872b8be387afc1420282c25eca7e41c240e3204b64543823384fdc311d7f14bffd0a4a3dba5bbe1f56598c12a2177e08cf0a1fa4234124e04a84200a16800bca9333039b210490dea083f06ff08e782d0216892de8121825b434dd30f68d1e031501b8031c4bec91bce070507432fb582f3235190d488688068b81b740da899f6080088df423721098463c14c0286c134824ec14f451bc190432ec1c141caebeda167ebe960eeaafcc57e522a7d7cc41279153c24fe1a7c86a04350a1a201a2e068d06d3036f80d889ffa5f061992179caf7017de0b74c587410053706af7002b68161915de104a5f28b82e095084864c592f70198f0664438481cd41d1c05e542ea017557c0cbe517d2c3ffc0b6c85b4433c8bb7864f29878d9906c685f1c84a844a7a379c0e12073502f2a25ec099412da17dc856e082505520aac21ba125868d9e5f2210060bca8bae281704410443841286f381ce01d0cbde20cc88e6f439c21bc01bce0e67038483a380bca8bae02eb043d425b4916c707cbdc02c342fb90adca6820802987702200221820942f395ee029df4663a1619161c861206030bee8b5e8bce82f3232f9197e8c9e29070bce4332232bc0cac0bee4323066e824020e9878fa14907abc45b94c9c2de816fe1e5a11fe205e09a411d309410b472a830f6e47b381de00f620e9f079b01eb00f608f1f51b8a1708149e04d2036b25b8d1a3c068e23a725e1088c2379c1bcc0700038281d000950894f53160bc4d0802866456a62bcb1092a1d91024a01328122c85e5441f81cd10de40e471796a335c0cea2da0196d25a90a752d69096d2e09177622cb822308de706f301c000e0a0e370391012a1129eaeef46830bbc85e2aa5bd025b2383d0de0072516b48abe977c0bc44157c9ca63c5923f516ed0bc100f4007ee03f083f7c0f020eae16b4812d95a02097f5c8f0b3703b883b981dae074c03b101d905ad204b6568087644141e74460a042ef2177a28fd43b342af92a821d9a154e04c9089a04b683f8a2cdc5c881dd25dc83dba095286dd436f21a200d140d4606a714ff86830bb41765c16f87efc1b342dac10010bcc856002b081f581f8e07e603f0a2bfd4f9086c2436221a200d1a06e806e71de782cf077d8223084b646f3a5bd82f321de05d6685ed02f7018e40c740669033501d781fbe8fe756e2819710dc88dce434401a341a1e06c4175a8b910773414085a5e75ba5c520f361738a14000a020502054b81eb81ebeadda174e81db91ef487c542d00511047108cb6197e8cbe51b9a31f80c9a4c6a5b4cba6a109c084f0a3b111846f3837980e00070502542253d08f82e8d1745a1d310ea2ae720ea52d29522d8766820021799122c8826173aa1904197e86e44372a37390d10068a03468343c0d5806b803620205d143c84dd45fd82b9c57fc1ee10ecc87c251c424258200217995c782dda172f215800ac20fc703f301f8515fe86c2436221a200d1a06e806e7032fd281832fa5c88143516b78a6101fac8eae0ec681f110b3c1df6088c27879096c8de70553825fc228a07000382838dc0e442d01025427644141e2d57122d0b46088c29d8d29f8916957010bde457314318312ad5683aa81f580fba07d856e101f693a8c076a42d0044614ec694fc46f3811f01bcc070516bf276c9255ab4a60a9c0a4e029283cd85c448f96570f8f9f970f21f351f4cae1c204307ae170d2379c0b3c44625bb429825ab70b4714f0a53f14ec68de706f301c143b64a3f506fd272988924b758535432fa0950adfe129f0b3f088c2379c1bcc0705072b81ce00e8004a856fc894f85bd1d818200a243c0824843502d705858200aa67c3bec04b65680813280992092702f2a10491cce8734441f8211822d606f0037906f800b0a865a0396816350bac05913d210cd64327065d82928f5786830f6e886895a28647866e82d1047696eb81fc50b781fd20b7c6dfe0f1a8b7a1e0d0e07129f056c17dd2dc7032ea1b910dcc8688068b81ba05b7e8dbe066b233d831c419385446335a0ffc8fe742e00fdf87dfa1f690b801f620bcc8da6037401bb017bc8cd64315019f15b1a06520fab05e6435c81ba00dd8051d466b2182433e462202f3414f051bc351d0d1434be0b781dba0f0285bc1e0d2d5f42d0076686478a2783bc01ea90f5c07ac36e110f0179d04a946a301b040d9a06e80376012c519ac853c02ed019f116dc862c0aeb0d1653eca345c0c58a5aa175cadd60bcc8da6037401bb024e62f7a197e8cbe43202d26837221b990d100d1706a301af828902a9a0952852d052f01f691f2c8641434b04a945cb817340fe487cd4320832fd22e02d5e0acc4b520eb2078403f923b793a8c3f5e2046335a0cc88e0f470b21bc01bdc0e6703a401795177c443a12fc2d4f055f2b5552bfc2cfc7afc1494149c2c2d48108f9784131d3593d4298683322381d211a86f0067f01d14a2ec39391bce07054aff040144bf044614bc20de7038001c145a8084a85697010304c58245a08028bce4332237980e0a0e7e07430a699082484a8433122f7c0ceaac6e0c70a7c813ec8759d21a2594209508510033121d050de00ddf07078764425b4325c538a2a2303da012a50bcc8fff163ba2ab80ab207b6167fa2e58172e05cc02e681d641e8c07f54808a34380e8a8e8e43a421fe90de00de706f7019401c0e0e1607d32b4050b900b8e07ebab1943f9412a15970253e550c07b20200a2f391ffe2cee44d7813640f488d0e0806a1ea10e8c8650037903cf90e4214820bccacb715baa3438201a8745474721d210de00de706f70381c0e2a0de6070b012a1129e847c165c0b2ec0faa876003290329819ac8bde46d321b510d100d1706b7835ec0d480622066f833980c4c07c1566203e793b220485096d0a47050f2143509b40515027a22a9908b414480ee90650064f0afc54c34a9d481943ffc59360f6642f323438201a85c805c7017900ec007f143fa2b29017bcaa904e9f819480ee8a7c119ad040042f32303c56f80638440ba759c084a14270ee90cb70328032781ffe298647b3240350b9005e403a2a1d191d1c86f003790379c1bf4072106f303d5d380e8e9f1640014893b94ac7c44e786d003d541005092c04940dbd84128200a14893b948866023a876683db0b17d0f642c644254a17991ffe0b9702e6017340eb207f542e402e380b920fd743f92b0bd20c446021ffe0f6642e40172453083d7e0f640f3715db8add5095285e655e082f791b4c8da7436b21a200d140d1e03610365c0dba06ce0347018e10c52067816158b0bd0ca02c2d561ea2e5c0b9805cd03ac83f5d20ae0ba70fe5066454c203359530c8cde0313029380f788f97429b040851bce0e4e074714ab83fd0a6103f8c1f451f4ca6120cc8ac0a04a7a381d0e0a86f006f38383c1c6c072003a281d241c9c2bc2160a0335919bc066e47abab044150c04b642f02a3f87d32b0440b4244620cc88baf033722a180a428abe45370a0e95eeaaff10ca007fa066b233780b421df604bd812d9099204ca0f48243882f2caa410f620cd654c3233780c4c0a4e15f28afbd0e128de707aba4084e03c100557d68494024b2a7483e521ee5090a05a1029b0729825b437991bce070915e001f29090a05a108a284b682542381d0e0a86f006f38377c1c1e074507270af085520abc50200a3359530c862607aba701d0f528494024b014d8096c9b6008250fa6424a052b425b419407b7432787b7419910e120e4e0747019b909280a86025b225e855f412a50bcc8fff065b8aa0457108b9702e6017340b9c075903faa33381faeab9e43020303c0c142a9e031c2253d0dba8917034401b342da4179917bc8da6436a241880d100d1703f921ac40d840d8e036c8357c5332108443e6aa74513ac84ea4823013b420f83b7a550c2ad2428a0194819ac8cde15ba0adf95bac379c1bcc76ca0c4c27c00ecd040042f32303c0c1427c8057fa105858343ffc7b341001080285e655a82383d0e108709470b21bc00de40de706f70381c0e940de614d321d200950860405ef236990da88688068b81b080d480e9f0a240ad44102e84251502a1049148e090e1ead2ae81ebf0e9f02f323ffc567407ed48c78ad19181e060a13e42ab682f322f791b4c8da7434401a280d8406dd036e0aad90c70857018bd040042f32abf0565804a8554f2abd80c08081745ef236990d100f5f43611d388200a2f395632094f4703a1c111c1caa9e437801bc81bdc0bdf06ef81cf80e88041243312243c121c325a194c05e645e722f791b4c8b5f034401b740c70862915812132409941e90437801c940e7a0741055f233190cc4851005af25878200a12d909348484038128e2420941001084a0817557b012a155ce253e0bcc8e07554f21bc00c08074503a482f7954588da6454f01a201ebe86c20868a7488254a1799124e04b644b701214090c0ca605ef236990da88688068b835ec0d4814480258a14f0204607cc4e9f8f978200a179955208604060781828534c863853e40379c0dfc0709154b8aa780950894f55592aaf00824849603e8a1d51559c2098090804b6424a01f450ea8759e1ffe0eb603f6a4344583410051ffe2aaa020921210554604b6424a0fa78200a10c8124e0496025b21da50978239a090804b6488c21250168c1da6179c8e07470721bc01bdc0e6f03a229a385e72377d0dec86f006f701d040e72a68e0bcc8bde46d32369d0d10068a036e8371c0c708678194f05e6434729f651a3c0c0f2cd90fff14efaa8681bce0709074703a58547404a844a7aa9501d6ca9ce0928a77253b8104a0800840155298a95854c42a6502092209809080817425b29f65099204ca547f0fff024b0a9507d3c179954be0ca617bd04004200a1b591a3c068e040ba209808248927206d0fff03faa2cfd50dc10051ffe0425020921210096c8494026481328548e87f542d0aa1b82f32a8fc0c7086dd43440369817bc8ca61eaf06644314819e019fe10df19ad0e0e551aa37b80c320744198d0bce4703a38390de00dee073781d1017dc861a198d0da6436a21a201a2e0d7b036e81a900c708629542505e6437421ba90d100d17036e81b503aec18e23664a6a2179c8ddf437b21bc01bdc0741039c85af4663412a50cc88cd64a240337819cc066e4553229d80a780cff4258a1780c4f410010bcc866445ef236991b4e86d4434401a281a2e069806bd81b740d9006dc035201b180dd406384a240335919cc062503148a74c154c8cde05878237914ec0a770337210a019fe8c5e42ec0b1f85a3903482d11da887430a6990c32331a090812da095285320811a32180a2a053c0286a1204258c117808ba317a0800a9cb0583a209c082a0b16538f0400420c020d80aca0c4f429804f08523014b00a520a5614de83db9530c86501f4d05e64607818e10dba8dbe43440345c0dd006e613e9a327c0c980cbf47d304ab83e541494149c0efb48108efa864f019354b5c12a112f64462179c8738074302fb9198c8bfe0cc50aee082505dc5323040142b50243c0b0a84350825064a0244019890950874446f70e0e828f22a3c28e47c880bb8143f4497012543bb212da087a04d2093d238510cb1df0857305b694b5a19954c1c1eb54c149e802f343a7c1ebca5a60bcc8d0f468b21a390d100d17068f01b900dd406d613a98bde82f32343d1a2ca7d943440345c181e062a037201ba93aa49d993b5c1ba866b450d4080085e645d383db91a0c281254a1a1ba10dd286ea434401a281a2e06c206cb81b740dc206e40367034580da806385452210010bcc8bcf149881820181e0aff432e2105819be064545a78205d109c16da0bcca8b345e78a4cc0bcca9354607818a819ac8cdf032e21b910d100d0f526927d908688766949883cdd484c1001095285e6452709ea13bde927d13dfa33980cca0cdf031301a203ab40cbf46a301ad00d7206384372a37390c100609060781a280d1a06ac035c01b1015fe8416040ba1374109c1dad5098214190902051d429e04b182002179951dc28c8464f814944f509def493e832f94f7e86650344037393ab406b4035c81a340c7085050362018200c12051c457fa2138082c205e080090de062b89f200c7086dd436f236f90d10068a068b835780d640dae036d01b880dcc28d54313033590c980ae6057fa1831082c84160bcc84ea1466a337c0c8a8c4f4f0ca305d3ebc17990cb88cbf460b02a3c27c4a2fd0c540cd6466f018980b40282603da08cb43d549f204fb20638436ea1a201b5c0ae6020022bfd082c08174427a74e820021799513427c813ec818e10dba86de46df21a200d140d1706d301b300dcc0bde45fb82fd815fe865c4214016c4102e841402d607b08200217990c5207b05441a1598188c0bf6066b29d700cf00aff432e210a00dc886e5434401a281a1e06cc040ba1050173e16b6080085e645ef236991b4e86d4436b21a200d140d17068f01ac40d840d8e06cb81b640dc80d66036401b380db80d5f036301a3823f010d1142322bdc08500817441381050082a284d066b28aa12638284b4316019e019ec05250527016200cb88f1f458b22d380b6a891703b3216804ec6a2b429f30cdf033905ad91542313d26380a9604eb04f0820022bfd082c0564040ba2c3c084a042604270213c4fbc8665066f0337c0c4c1def432e213a839dc0a8f05270325c13de0c5e458fa17600ecc8b4603da03cdc284e282043e421f510f8087ce42a0814d91ccc19910cdca81b42a202a187c3410053d208cff437801d291bf406f2023b21bc4a0fc9f48500a27fd0f6105e643040303c0c540b06466b21b1119be068d06e7065c837421ba90d100d17036101b740da8274b0c7105e653f902c190d8486c453e421a200d1a0da606e709f945ef410010bcca7ea42ba018204f9027d90aeb8b0782f322f791b4c86880361162a83150303c19ac863e0cb904a944bb012e02d6c335919ec067816dd05a010cb05e58687a9f3068b418940ac80aff53b0a7c8865307d582f32311817ee0bf60583a9d713e441a201a2e06dd037527c283612361d0d100d170374036f82ab018e20c4c0b464afd040042f3234184f4e8bcf13d429eb10c100c0f065f21b951b9c868a034681b000d880aff4312810582b4c18e11b7c8d1703731214893523a982f329d984ed686650f11878ac4f3a0bde5154078506d3410010bcc92fe05fb018900bf80cbf437221b950dcc8dce434401a281a2e068d068781a780d5a06b406cb01b340d7006bc035f036f80d8811f802d2018e1210c0aff467b019e0085008174273010500b6aa7741098a2878da3412a54ee09b4642489e318254a1418124c850e0255053582f3233593bde868806d3267682f321ba124421baa205a9146129f05e64304018a815fe95a319ad06c2436221a200d1a06e806e7033590cf01972240219720bcc8c4605fb033590c9a1972193c18321e3e8a4f1edd05e64583a57ec58341001160ea739420c056346d342f790c54335a113c08df434c21a690d100d1706d30361c080085e64583a2c1920ca041805ef2237d0c100d37499606389354a21dc4e50868806a30512139241b080dba1def0832a3a982f3236984e2a0b0746c3a1b111a2e068d06df037380c708cbe465fa19e0181e82f6080085e6497f0106017bc88df434d234dd1a2e0d1e06c381b80160c86080c7104004254a179909a4043d13588759c0c70a6dc1374a1a201a1e0d7a06d301ba02c1a8817425509bb117ee12ca05ef22c190c540d87466b21500edd410012328842923a104004254a1a601a7c06c213632237911be84a145832131410ac04b821a905e6536882c1d160c8bf7030404b284d72988e0344035fc2b4c1b091b0e86c443440345c0d1a0d0f0b06a1a680d421a7a11bf04a9434a81a601a7c0d7b03610237d09428aa64583a277c0970058a08ab040042f32343c1b4c081745ef2247817ee474226060b0743612361d0d100d170b06a1a68847c17993adc1d67065fa18e119be0bf6455106e4437321a201a2e0da60374036f84cf218e2179c8664461f818844fd41005155c1b7e0806a1d150e8c8e8e437801bc81bce0e07038101c601bcc0412534222e38090c12a20fe88bc704a7a40c8125c98324cf68d0e1edd0bde43150638933aa17247b7417990c580c5635230c4617bd0bce43322988c0f800ece47bb81e740f3807c143df03dd81ef60f7f03bd01d440f74050202960978422308de706f301c140e80094f4254299200bca8e67439a21bc00de40e0f0723812d9394c8494024a876440a748cd7033a81989198e860e196d06644265012d91c1e8e164378037b81c8c072503a405411184e118f07b7a98cd19fc05410337219d00cc485b94b9d0664455f233b80a74950e0288054dd2e7496f4096c8e0f470b21bc01bdc0e6703a40983c2f2c1005179ca60e456302b1c0fd005f005f301fa90a58111846f381c14129e951d025b21328099005e54aab8e67928686649303214b07b7412693aa61d4d0edea55600c5218e24bc20f3707b7210054bc6111846f3837980e00070503a00253d0950a5ed52de8243c096c841248190383d125c06f007338179516bc973a0802a5e6025b27644394c8916441fa5df889a214d84b04977e179ca5b30cc9074152d8912485e721991154e0539029b0971c096c8e0f470b21bc01bdc0e6703a081d204b9ea5b33be10ffe3be10bce43322331d0cc4860e063b833ec65b42f390cc8a5b112dba96f51bce1118463b031dc0cc43ffa08028de603828253d0950892720cd0f6e45e7219914b528c76063b8662874321d111bce0dee039a838380bca84ca129f040145e72199122308de7038001c140e240e7e0743072e0129e84a8449381328092804c8048b2179508440e67439a21bc00de40e26071781d140e2c066e44f3213b14b0c0662466322ff864b419910ca80cfa027484fe8200a20fc174e245a12f612a24a928ab702aa095e11ff6852c0f31255703d401e690f8287ea07ff029584aba256e425912a492b4a1290288824674956928f8816a379c1bcc070003828953c080284754db701049122c0432094d0b8e0816a379c1bcc05d50f3b246782960f1f85e7219910cdc8bbe0f482317c0c6243a61bf48dfe437801bd41c1e07363c3f0bce4332294f04a4c8c76063b81e651ffc8d0e02e4840b50cc48de71d0d0bce42fa017d41ff68798468701724205a8de706f301c14129e84a84ed9225ec1bf48dfe437801bd41c1e07360de004b68332292ec499a250943ca21fa91f8c8d0e126e040d1470a14fc46f3812180e0a0e860f3b0253d08ea84c8025b2383d0de00e6702f2a175016bc066e467d8662927d23438201a879a43fa21d151d1c8b8e03780379c29f88dfa0703837983b64253e49dc079a43e0a1fd1171c10344a7e2379c12f60de6038288fd52324937020688de706f301c1449c4079047bd253f1129e84860f3b1db2927028fd478fc936912f614fc02ea879682e3017243cb493380f2c85c60f3b055043cf00475455f22658096c9b6b42ea140982e4a46485e7217c417ce07a843d123c791a1c0b8e081a253f11bce04860382879d82a3a094f423aa132025b41005179c85a6122609299081a081f02f882f9c0f508f1e468701724206894fc46f3825ec0e0009164e53054acc28c3c7d179ca49442f802f980fd48d0e02e4840d12a8214fc46f382af90e0a094f4264825ec2a3a12da490c07c1468701724206895410a7e2379c157c8de603828253d3b6484c920730401523b240350e8a8e8e43a421bc01bce0dee06fd037981c2c0475423b26db808b04056175c246442e4a459833228d9822008e660cc88dfa46ff21bc00dea0e0f03a28393c3c5c12da080284754db712cd881a253f1394c0de7025b26d580e0a0e0f44a7a1bc01bf476ca0cc89119023b285a01bf48dfe437801bd41c1e0e4f025b22af90a8a468e0ab20aa7120f81ea00f1a0fbf03ff01fe81ff4076007a781e690f8287ea029c814e023a80664422d011d91bf486f0070781d14096c866e44bf81780484e242803e4a4a75119e09270e6fa2098e6b413d5196c1400465a1f26206894fc48860379c36dc0700122d23f145c3840d1470a1e7a06f381c000e0a07310399090284822079402d2a4038200a53f147ea897a020703ddd0a6c245a0802840d03cea3c790a700536048b14fc8200a199147ea0790429c814e00cdc910c032a8177408ea9b6e05bb210c8209453f1129e897a11ed9db28200a8f650b9210344aa088e1429f88de704bd01c001c0c070507430253d47b60475423b213200864083f024d2543848b4199119dc44320f208794078f014e40a70066451e7213d446cc238b11d4066e8200a2f390cc8845a023b237e91bf686fe437801bc81bce0ddf0707838980e5c0e6f03a281d240e2c0e86025b213b00cdc85e0094ea233c23b80bee48cc018a0082489e6421a81800180e0596467d066191540638823408cb5177c047551c9a17951bf4853805c781bc0251e8729039701d2423b8468a3c0e0abe4b242393d08ca06f54325154246fd21bc01c4c0e2f04eb811a00c6227ee1cce9024462506f20de31e0b46fd2413115d41d150e9086f006f7037e81cce0e16205504004299031f8197e865e430b019400a0c1dad4286a106426ec179945bca3690bcd064e024681979127c850a146f05e64f1ea18580c282f7a42081dd60e8a8e8e43a421bc01bce0dee06fd037981c2c76de09528aa651ab033590a7a0a7f02831e30863f076b50cbc85150a0d2299118ca33780a640c7e065fa1b910dca8dcf434401a281a3c0d0f06a301ae00d8006cc0351086a40c4a232d03c8a1d481f0e079e090688c5d432c216808fc040340f889df04623017140ce4231e0f8b040145e72199108d0047546fd237f90de006f5071781cb80e8a07490727840351654100109000a1e42d6a10542b447d243f428c2e0800931542502784d11fc55561cce8736437801bd41c1e0dfe3b6f122a1edf04a9433228b6c0f228752077b83e1c0f3c216811728335919de066e49a921b910dcc8dcf43440345c1a3c0d46035f01a88241a22e7117582a990a6204b142ea01f1509004a9609528a8e029e829fd135419040ba81f160bcc86e8437521a201a2e06e4036a032fd197c86402301040145e72199108d0047546fd237f90de006f50707838bc0e5c074503a48393c201a22ba033728b1d158e8ada0cc8866e45df015100c621e90455f213f923b822b410aea28fc12fc4a760cc88baf06770781c25b42ef80c62165608028bce44d7813600f3c8468023aa73904fd42ebc25b41bf83b9a845908ed05e6514f033590dd086ea43440345c0dc806d40ebb0cbe82f3218a80cf00bde50b50cbe890b06df045082292078fa1de04312890e080084a942f32112008922274434401b90197e8640098e04a1817bc923a26350532063f032fd0dc886e5437321a200d140d1706a301ad00d7006be10d483a7c44de3c7e0d6406e8066b218b414fc13ea0952920d0553229dc0a7c05060258a23ec286c12a50bcc86e44372a1b990d10068a068b835180d640da6037401bb00db406be06df02f7919ac8638453f01930165e067c4627a2c78176c0530098ca27d909628aa642768138812de404e139c864e0cf905e64a19a88b1179e064010d1a4890197e862e090681b910dcc8688068b81ba00d7c0cd6453f04ca4154c923242988118899343ffc263821fc065fa32f9438c864103440349c0d4c0d7b03648367c0db206dd031c2886826a287a6080085e647ff82cbc189e85d202980880019ac86e943752375d0d140d17068f01b200da806a505ef248340c1413784f7107f5111f6084e127d0a7e032602a99244848360dc886e54373287110d10068a068b835180dd006da035f036f8241a0cd6431c229f8165e0aa642980c4f8200217992866a1d5066b21ba50dd48dd643450345c0d1a0d2f06b301b500d600bde427503058250c842625150a7e0f1ea19300c9c0da7436a248900d140d170906835981abe2062209b05e542ea111b86d301ba0fa0412a50bcc8fff037221b990d100d170697035780d640da6037401bb00d940dbe05ef233590c708a7e032601671189c067c427504c65287c04c6118d04004254a23bc08f21436197e9dbf0a1b0fff0320032fd0dc886e643440345c0dd006ca06df03359210c8c470b39073650c8a1bd408cc0dfe08eb0e67439b21bc00dea0dfe023aa11d9119e53d623f050ce08008641065fa1b910dca868803450343c1abc06b2035a01ba00d7005060286276b40a1c8a8e029803359090404ea0316a16983732345c1aac06be427d0401445781164a7b445bc6d3450f840bc1d151d1c874843780379c1bdc0dfa06f30385808ea9d97202d046803322852908ea85dc06fd237f90de006f5039701d140e92073602cb240340cdc85e545b78151067fc199108d0047546fd21bc01cfe074503a481968201a066e42a21dc28254a3ffc0a5c04ac04af02698d9f412a514bc141a09528fff05dba1308131c2a9a425e249a18fc287a095284c024e31f9a43d7212a8a149e1a9063032fd0dc886e543732373d0d10068a068b834781a1e0d2e06a3035780d6806b906d301ba00dd806b8035f036f80d441435107c0840042080506108603a7d085c1400fd8c10013da09fb14ee0a23f827e0884f102f04004254a23bc08f024fa0a9820fb501f03bed0a503bea0a0c120d428620bf9066883a1138e20f3474f920d874f81001102ea0eb0254a4c55094088fa253d0400420a0124049f4179917bca0e342800154100fc10011d3e120d100fa138426b08a7709f8221d8154c8414049f23118243a05190246833592474862d084322319163c19f2080084a94477811e008f2093e42a490479012a0ba869f21a890d100d1e105ea373cf1b41d510a503a9e0bcc8da603741e6b904983a7c3da0877807b3817994158920d46a321a200dc80cbe460b01938f39410010bcca09f460b0146441429216027084fe926b08414127d05e645fb1ff8865f21b910dcc8688068b81ba00d7c2096429e92018553219c43fb6335a080084a942f32190418fc064007b387e844078205a103121824182c126a09050484c0c708cbe437221b950dcc8dce4fd8a1a200d140d170346827180dd006ec036d01af80d280cd6453f02a990cf88531029802858189e84a1449f22cd80b3404780262010f9100c12c6080085e645ef2369d0d1406ae04e72213c9c3c10010bcc854902a6080f8408e86880372032f9182c0bde46d3a1b510d140d17035701a90139c8405241b04004254a35180d5a120d422401124080a131909c90400501504a98200212a50bcc9f98066b214f40c9c0cbe437221a200d720d9603668369817bc8c171013080a111de0479142f05a4024805b682849fa28280015400a900a9703bc03d9d00bc10010dc88dcf4344034780d5a06a20fd484e68200212a50bcc9fed463f018f40ce00e9f0f6827fe0197c86e44372a373d0d10068a068f0343c1a8c06b4035c836981a9c06a2028282f79146e89c702468205d3dc412c6080085e6460b0146417bc8da646d3a1a200d140d3e03571fdd8fe687b41080085e64fed833590dd086e9434401a281a7c06e40357032f9182c051902732213c25041938197c86e4434401ad00d7205053f4504004254a205d087c84480225016602c847f0419ac9fc24327032f91b9e8d1e035107ee50a2c050a127d1fb70bcd05e64374a7e600d141fb10357032f9182c13960bcc9fa70fd8832f93c7a8c1606d3a670c272c10010dc88dcf4344034780d5a06a202722213c10ae12820c9c0cbe437221a200d720490146f0d6f435c21a200d140da6037401b94fa041de01d3e7e3e0bcc86e8437521a201a2e06e4036a032fd3c7032fa1ece1f1d4f9001eb83efc920d46a321a910d4a9e8703440345c1a3c1dc5037201b501bae7d02080084a942f323ffc3e9a0cbf437221b950dcc8dcf434401a281a2e0d1e0687835181a9e06b406d301ba00d7006be0365036f80d4405060ee2814313b828cd6454b82a380a6208fe0f27012c5102e848c02502474c23f0042802130263d19ec0bb6096c018e1206a167218fc06400f9fa14190d6886b646b721a201a2e068d037201ba80daa1e3d19ad04a942f327ca0197c86e446e7a1a201a3c0d4606d301ba00dd806a205ef233590c541e6a4547014c4142c067c4258a131049f419340bcc8cd643752345c0da846020bca90e21c1f05140f6587714ef047b843da087ae0f7d032fd0dc886e546e7a1a200d140d1e0687835180d720da60374078d51a9c06a2090687c19151c05343bc905e64f812327c0c9c6a4608009b46428e214f4123c0cd6440ba19c8f71410010ca00cbe4da321b910dca8dcf4547015240a7a06880345034781a1e06b90374078d51a9c06a2028e23359123c0670040ba79d4200414150d6886b646b721a201a2e068d037201ba80daa0cbf465f27b4819ac864e3da1063d0f6703d5d0a503d5a0bcc8c9f03d70bde8254a7a1c241a1eba4284814200a620cbf4258a1b911b9e8688068f01ad00d4405064246893e8f5527ac90c9c1e8d429e81a200d7204900a3b07d0028321ad11adc8688034681b900daa78f63d420506435a21ad90d100d17037201ba8255c32fe09529e8d434401ae40dd00cd6463f032fd0dca868a035c0287911f604b1429e012340ca014760cc8874503a49df7869f01b90197e8cbe4285028b849f435190d4886a543440345c1a3c06e4035b0375c197e8cbe4283231f8ef0c6d390bbc4cce205a92913c1705d4221908fa04bba209c250c17990d4886a5468b834780da80dd708f50bde8200212a50bcc8cbe437221b951b9e86880345034781a1e0d4606d3036b80d7006a202862285d0c8008fb047f02f79096288174315012300c188428094104004254a17990cf40679032602a9917bc85310320012c53b8288fe040ba123009408426131f05e6465fa32f90c80064c17bd0640064f8bde83270cbe8254a35180d721b0f0963053109630a17447d84b183372151455f44490392c35190d4a8688068f01b740dc80dd7092f0638833d033dc197c91810c71109b0bcb1134025b22a1c225272823c2e10060d6406e83b550475423b21194a0fc4c5831c412a50dc893154344023ecbcf41a200d30237a08cc507e080284754db70119420942a1c119c0abe4e41847586a321a950d100d1e03720375c197e8cbe431f12158553232f90cf4150219fe19ba1c1e8e164378037b81cce07480a87866483720337c65fc14f8ed3c3a38a2ec377d0de0072504bf0abe865fa32f90cf048060d7206e8051b2193866b4194039dc86e4434401ae40dd01b1b146d0401433221710369c04124242012a11c0e908d45d781bc00bba560a0dfc07092a9d08ce096d040146f301c140824890e094b0c7e0ed6a76fc65fc2ef867fc32fd0a1c86e5434506b88200a10d0086413fa1a2e0ce6035f0aa68200a11d508ec8465046714f28200a11d508ec8432041f84128527031f80a64143219ac862d21af045a08ed08be04cf827bd0d648d66434401a280d2a0698036e81ba408dc9086066b218980c4a1156080285a0023aa11d908cc04560825040144a7a12a1124e406e3b0206384843075d50dc8868806d301ba0866c17990c9a062a08f6865c86df275691a2e064d29fb05e64e9f8754c19ac863e062301971181e2f7a0bcc8cbe465fa19e0181e0cdf05fb1d5c820021b910dcc8dce43440345c0d1a73ea080086dd46df21b810d100d17068f0343c1a8c0d87069b9cf6866b243945ef41b751b7c8688068b81ba00dcc117f19ad06e8437521a201a2e06c2068b1d39836ea36f90d100d1706878361ce9cc137450f4179939d80cbe465fa327818fe0bde46d321b590d100d1e036101a3821a258aa21a20ae7160d046a099b04a942f3274441fae07d803b6a3e5d1fac87d145270190439dc86e44372a1b990d10068a068b835180dd006b8036001b300d7c04b14a24012040a620aa6450f214f419ac85d102d6a17f00c4a15a20ecc8b370e8581f310f949cec39dd0a4e0e7d8740c39dc0cbe43e92325c092814860dc88dce434401a341a1e0da6036204344b26c1904e77c343c1a8c069a03620205d21a2144805832215846f41b9123b21b9a39d832fe0a4a0650197d06e446e721a200d1a0d0f06d301b1021a2571221dc37ea36dc88ae06fda433c4f3c100508ea8dfa43780377c1c2e0412449384cd827484fc8200a1eb839361c9c0e5b22abc0a72111848860379c36dc0705072b81ce00950894f4211020fc108c04ca02f2a399d0e6886f00379038980e2c04ec04f326f80db844368192c43d2375c1cb336e105be0edb1bd10200a6efc09d81b800de486f0d0de00e6f0de7013c909e2842137c1111846f381c14129e84ca026481795157c8e6e46f7072882ac9bdc85bb817240b900b8e0e49240350e8a86f006fd1be18e1c0716838f28a46054b07205149c052507cba1f29231e05420e02a2af936dc8e4f437a8dfe87cf24725148e1b6e43eaa37f90a8406f52a711c770e3711c98254a341838a41c6e03b4270150a621326490504b18db7237e91bf686fe46ff21bc00de40de7037a838980e2c07050727813b037001c5c42aa01290947c129509922afa14ac04de04870714d1bce07050a57100c8e288664846b1b7d8713838b81c9c0e8e0276013c9157c8545033b066e8254a1904197e86e44372a1b990d10068a068b835180d6806b8035f012c528900531383904a9452f82abc154e0536029c8706911ac118f08e4a51291f2e8d06052701904197e86e44372a1b990d10068a068b835180d6806b8035f012c528900481091e0aa68332222d8380a9b6e46fd237ed0de006f2071301cb81cde074503a481c5809d8066e42f006fa9128c4a761edc8a4e1ead04004254a47250edc87684683029380c820cbf437221b950d10068a0687835180d6806b9035c0205d096284810286a141914ee065002708124828ec6f94094a870546f381bf8df0c2f390990119808ee0bee8db71b7d85e722c39370605fe17dd0ab70806a1d151d1e86f0037a8381c0e2a07140254213b0dc041c590de40734288b040145e7226f8108e1b8317dd0e5743962379c0dea073503831bc187038399c094c84ca0bcb04014332238990e2886f0037a8381c1cce0e8f02f2a13280bc004a6433721088107e067609e906644db7222b81bf48dfb437801bc81c4c0745038b013b0201a09e7433b110c83db010050cc88bae025b2383d0e10870a470b21bc00de406f506f70381c0e2a0e67038101c500e9005e5427606e00094c849a42ee819b90cec04f2421009e785e721615183c2c3a36da100616f43f5a36f640360b906dc224fa47d60e8a87484378037b81c0e0e16025b21210178e12a219ac862d09f50f5f48c7876684570476841f81088278c19911c1e8708437801bc80e4a0e67039202af90bca8cfe0a8d06644242012a11c0e870543780379c0e8a0e4e28bf05040f530ddf46f321bc01bce0dfa0384811d908b012da0cc88de64999a379c0bba070907470517425b432f90dc88688035a01ae40a0a28da23a8118d1ebf04a9429683efd1a0c2a9a1a3c373e2e041864428106ca030a20f1f4c2a04018703a1c151c1c86f006f3837b81cde0745039a81d10b60c24d809a407b5364104004254a343c1a8c15b2102f0f57429201eb00ef00e9f3621053d19ad0e56472ba1cb10de00de7037a839bc0e8a0735074396c1879b1b0d8246814f028d469c10a940a77029e814f035ec9a67360b0b370fc307b1079b868a81ece1afe434401ba09eb412a50d3008df4228012c50d4a8d1e06eb93d68d3a069f035e4843d345307ae0d15010050f621a9d0c7b810010bcc9ad3040ba343d0d128d16434721a200d140d17068f01a600dba0d2f037501b5811bc8cd64463a69992b7e06384623031585ef412a50bcc8bce448f06aa10c081ab54344035180d6806b90258a141412dc051c425b2325c181e06050707a1c250c7086f006f384d2d0e82073805bb82fb90c92198a09528695034c034f811be849d425c012c508aa86a5468f0375c0c4a335a09529a9e434401a600d380d3e046fa1281093a84b833911a930bcd040042f3228bc35201a7f42150271c11bc86984344036980dd010c917bd04004200a12a5104c041246f32379c0e1204b644b7012c51a8c8688034c034f811be882e093b05e64ce3a3038c634100533f22f3a080084a94847812e0102e891e093b040143d283e39316e1efa34ca87b107b39a6b846fa1140aea41eb834d015d634cd0b3734cd043d079b9a2983d883cdc1ece1a2a03d70690d10ec11d3421c0343d0d128d16434621a200d140d170346835ec0dba06ae035d01ba81adc1558028282a99348c18c6031c228d919cc49762f3a85e6460704e68200a67f13422041244130647134629a2842280299811be8698469b21a200d1a06e806bf05560553410010bcc98c644e3810a811bc90690d310b370c380f5f8200212a50bcc991c46070671d123c042a046f21a610d348688068b835181a9e06b4035c81a800962850502502263d0b6028de1bbe8de6437b21bc01bce0dee073381d040e120e8e039c85b04096c8f5f44b702cdc31f28c270adfa5e5116ee57ba08028bce4cf9a26b809b004d9020681e7931541e76080299ac46138678d104c041246f3262752f288de70adfa2cdc16ee0709025b225b8af741001095285e64ce123038338e891e0215018d811bc8698434ca1a691a6c868803450345c0d1a06e8034e81a801afc1558025021275154c84b905bd890782002205d09cc8689434506ae820026471166c05990637866dc102e8d0f434401a601af6664a0952891e0baca1a200d2a0698069f035ec093a8aa6425c999882002100532708b37059b01664313a04124413065f02e4004a9434a81a601a7c0d7b0cc922478093a9995022a811b108b86442095284b906370aa68200212a5102e8689468b21a310d140d170346834bc0d7406a40375035b82ab00505055321469091a08c70258a12e8236410010bcc9969040ba343d0d128d16434401a281a2e0d7b036c81ab80dd404e64aac02f3c154c8ce6189f04004254a2478138e042a0caea1a200d2a0698069f011b12dbe1276095285e646a30353c0d6806b906d301ba00a0a0bde4aac028dd328c046c4ca5212e809700aa648ef049d8254a12c5131e8679219304a9434ca1a691a6c868a068b81a340d7806a006bf01275154c84b9062305358200210050bcc98f90c4e81049104c191c4c63210a8123c09c7046f21a611a6e8688068f01ad00d720da6037401b800a0a0bde4aac028dd188c125d0c7104a94c87a24782eb28688034c034f811be88de424ea117009701765096304004254a205d1a1e8689468b21a310d10068a068b81a340d300d7b035d01ba81adc08df4aac01414154c851a425d172c8200a63c9104c041246f32379c0e124252080084a94c6a86381091a091e040ba43511a1e8d1643440345c0d300d7b03750237d2ab004ba154d04a94baca1a200d30069c069f0237d0940849d42e0812e0483c10010bcc98c64216810a8138e08de434c21a690d100d1706d30361c17bc8bf70b03040042f32205d1a1e8689468b21a200d140d17036e81ab80dd404e64aac0182431c42818157c93800392a1bc01bbe0e0f071b01049096c8a0f026f01224288c2818157c93800393255d90a2486f20325037fc0e2c048a425e04f184b704b686efa37990dec86f006f3837b80e4a0e6703a083a380e720abe4b6081f11140c1ef2080085e64c3d8237d113e08174347234780dac40d60e4a8e4e439421bc01bce0dee073781d141d0c0e6e2d8305e6434c21a20188e463a179c86f64bca237b80c340619039c8bee85d7012d91c1e8709470b21bc01bce0dee073381d040e7007482d831856055f24e000e4a8e4f437801bd41c1e0dfe025b259d10eca9576425e047684ff860dcbe8417242f3617190825040145e721991135c04d9078f217242b0204b64707a1c211c2c86f00379037b81c0e071d073381c080e90094f42892179509348c8f2a59084e102f0664474f83cd80ef007b507aba5d590f6207ae03d603cdc14ee1826078fa5e8d0b9217172d730936029205fe5104c040043b323d9c0a0807a94c0086019109c04e10baa010980a3497594282a1a200d6a86b646bd81a281a2e0d66035201ba82034120d0aac0335914ce2a9a08008817421f2343d0d10349e0bcc843a08fc25d050d1c84e2068f01b58833c100508248ddf46f321bd10dec86f006f381bd41bdc0e1f038e8399c0e820709074701c700e7216c1025b2283c1ebe896e021e010e823f0966b486a2343d0afc099e024681a201a7c093e423e01445144c864903b321410270410052f1a0e9f079b01de00f6a0f574bab21ec40f5c07ac053b85e8d0a480f3702092377d1bcc86f443780379c0dea0e1f038e81c240e3804b64507825b80ecc8f67028201ea52f4a8b7702e305df50f6088ff0b39812402d1292c3127f157204bd979c8200a3c7d0b92179b079b841286a304b18248051a8270051186efa37990de00de7070381c24206c12a21bbe8de64999a1bc01bce074107471504841301eb01d3e0f3603bc01ed41eae975643d881eb814ee17804292177e8bbaa172478fc5dd516ee05c60bba07b08bbb83b39140c3b3e140e05041edf0bae2d7504004bb805da52ebe5d560800891e02468205d21a88d0f426816e18baca1a201a7c171146a3a1a910d140d17035d01ad8babc343d1a2c8688068b834f80d4849d20d6806b90282851a8b2c076682708817835ca5d450d1035ee095286ba46bb21a281a2e0d4703748359c241a155805532299814ce04b1466b2118480d41001102e8d0f4344a34590d18868803450345c0d1a0d7b035d01a900dd40d6e0906855600a0a0aa6428d22998091a435208008da7436aa1b590d14068d068f01ae81adc068e2e3916ae08010688068781ad00d72081742828247828d45ae50cc88e074846a1bc01c1e07450aac84b6849fa128108fc099e213505e647aba1de01e6c07b507b381ec40f5c07b0429205b945ef41005175c04b64707a1c210e128e16437801bc81bce0dee070381c740e4a0e6703a081c080e22072103a5037980e700748055f25adc082496b92dbd04a1423f168c8b39a13401b4c96734344011f8a19412e022ac199123468bce432b05b59170e05e2024c16c582f2a5b3466341410a2642f390af28caf060f066183d522818a2642f390cac05dd0331212600c920522460f8bee867fa14890c2209f709d10bce45c7817952a088619030d0bee83248bee82eb155482e48243825441005179c866444d7026bc09b2051242902323cabcc343c287a205e2d1292c32d19040042f3234581a4c0d9e040ba2b9c0b04856602d4816a017bc85b644e3018980ca2042e466b21184aa6410011ffe091f049b8205d159c058242d902d590b588670174d04a04250a1238aa8c12a50bcc8d46037401bb00962920d0aac012380a7c04a043502345c0d7c0aa64533833590bb4062d033e21944833c59203b3412a51b4c86d443440345c1a7c06a42c8306d617bd0778074f817992cc28c2e030a83c7d1ece0bde482491f8878fa10f008740e9f03b323cdc0f62164849a10281c3d5436990da88688068b81b740dd4108627ad0ace160f08ff0567155382f3256fc160e8b0645fb95c0855f21c951c9e86f0037a853d41bfc11da0962920d024704a0826305b4869f24608adfc10011ffe089f020c020b8174c16b60bcc8fff048f82b9c08bc04a045db82a7c16dc863846078ca7820022c1d160c95c4456702b9c82541001095284d20b06a1a200d30069c069f01b0822f088df4583a2c1910ac0418040ba43510d1c8986068f012790dac15c4120f04a942f32343c1a8c0da60374012c52ab015f9434d234dd1a2e0d1e06c381b80160e8b06431c22fdc0c102f7a080084a948bc2237d08b80986040ba1060105c0b0748e5849e8200212a51b4c86d4436b21a201a2e0d1e034c034f80d48068e0a24012c511bc88df44c301170102e882e024f0f1f85670247c40bc2b3840bc46352b4256fe11bc88df484881174113c4352095290dc0258a42450d308d374344034780c4c06e8037010ea82f322c1d160c856605730bde82f3230b80c2a2f7a08008da6436b21a201a3c069803470237911be845d2339045c096304a946d321b510dac8688068b834781a7c06a40347012c5241a11f80247049e893586c2845f88de86d321b510dac8688068b834780d3006a4034710c285e723198195e158b45f72323c1cde8cc7437801ce861bc434837541a200d30237e179c8664432b032bc0cdc8bee47472379c39c4123025041d1433743c79090a04a84abb2433838243a380cdc8735281506560cdd0de70747066e8200a2f39135c04d90a23040145e7219242abe86f006ef853d40824848904df8289d0e3c8e3f437901bd40e8406fa0663a2ffc21242f390e3a07410663a25ec0c00289e175e446e0d0243160de0072e164f048c102f11230cc90b0748e584a1848f823fc86a415c840bc12d9119c11d6095286e846eba1a201a3c06a60352812c5241a047e12ef046808eb07254727a1ca10de006f506f70383c1bfc0e6e20550e4f157d06644707a38590de00dee03928399c0e900abe42f2a29bc0bba19ba0b92151d0a89231981c0e87064707242350de006f506f701d141cee07442a270c660707a38590de00dee073381ce80e82074802f2a30dca82412a1129e848528b9114c0bcb1509055f25025147c0c8f0cc506644537814400cdc86560cc506644663a33190ce80cfb0cdd097709630d1703730cbe82542451881a41ec81eae852903db14f08a2204128200a377c1c1e0412422b04b683d6852bd092c14e1023303d5911ce8dfa437f21bc01bce0e0f038281295090a53660f680466022c8536008ea8dfa43780383c204a4a3e0aaa14b246f381c88299a874643a421bc81bdc070c070b14b08a60012d90e1086f2072f010050cc885e2058b817580b2a8b274a5a066e8200a1991177e04cd458b817580e1c866e437a8397c0b2a8b27467d010d829141c240e1a1126096d14a91ead0494094b066444bf145f855f22a1833741005179c866443da0516c28e8855d02aa852091c1e87084384a38590de006f206f3837b81bde074a06f301ce00e90041244870523017dc948a42eb0317c337426fc15bc1092179c866445f7217880bac066e432c8cff863f8bde8a402233c84a4100511ce8dfa437f21bc01bce0ddf038281049121c04a5424a10948200a199108ec8dfa437f237f90de00de7037a8377c1c1e074503828393c0824900d048701295092804b6453702af9150c0baf0cdd0494096d0401422c822bc082486f146f3251110de40de702aa811c40e180709025b21250893431383d4c11107afc1720171c3f5a095284d104cf84b185df85e586efa37990de00de706fd10188846894f8a1b04008200217990d640da605ef243100c3c12c009f5061c0bcd0c7f0b5907b1283d0d3e09430c9e065f22d9d20b01b9208248ddf4378037dc22342eb88b4c305c945410050e8a8e8e43780379c1bf40de6023b222bc209450051d3e505e263286880372032fd19be4c7a241a8d464352a1a201a3c06e406eb832f9197e85e6430e0337c90ac177825b42ef82f2c19910a840a86025b219b91c2c8dee0e9106f00e8b040042f324fe9100e080e05eb017b09c0c4fd80bcc861c074f93f08200217990808080f02f502f5c9b8c1001242c04a04250a4f5511f4134009cc2315c24fa0817442b810b0085212d8432604f710d1006b209ec84f98372032fd19be4d421abc06e802752189866b44ed1265213c94673013b8243a8d5e4344035dc0dc80535450b0cbf8254a179926f013ae4344035181abc06b206d301bb0096284ea45ef243100a7c098602620189813ec8cd6460b067c89d484de0275c868809c7231189cbc35ec0dc80aa6465fa29f8900c10010bcc8ce609cba1a200dc206e4065fa285817ec0645498e023fc2730927d0943210a440bc4e1c9ac412a50bcc8d46037404e3909628cd645e78261891d412a51a8c06b206d3012c52188053e24c5040042f322038101e061c090b12cb879b1371838ea1c790de006f2070781d140e4c1093252104a943742375d0d100d1e06bd81a949aa41001095285e649aca102408900449075b8255c17bc9216091d036990da884a143440345c0d3806e40375032fd19ac863e063f090783d7010010bcc8817430e11f58258a14f85534193465f431382ce434f80dc204a1423f023ec322c12a51b7c86e0468b834780d400d370250a12e046fc100121bc205e0bcc8bcf02f4017a40bd40bd609878480023ea04a0448f810011d3e205e1bbe8de643780379c1cce0e8e210f0d4621350d1e0dc104754956872e82f322fd80c484aca09529224096305980913244a0583c1a700dc81234197f131c0943123283168431121ca335a0d640da6086204fa834406dd83722373d0d100d1e06a301a88982410010952840a0477811e012be04b003c403c5893bc48282426120d09430400420d010600942917311bf0bf70bcd08df425c04b18200212a523a091944583a2618089006c246c32361d0d88868803450345c0d1a0d7a034b01a680d7c0dbe03508373811be86384250a32f90970067804170115513be0aa642970146013dc1502197c860c437221a206d7431fc197e91700b55092f096d0475423b2233c91441198209437982094247c250410010bcc8574021602f7909408da643440d3e847f823f8322c10a827c417991a5c06b206d302f79218804fa427c22718182c08c6465f24604913432fd09d486e443440d5e863f0cd683780dfa8332238591bdc07482347062603390229c4bbc123849f4141008b4047646fd21bc01c1e4252091a12c60802928f4378037e808ec847544578233c08cc04b6420921c251bce379a201a2afa1c1e0e17025b22efc119e1336095284f9427c2131446341799197c8cbf460b0193009f28d66434501ba4900c343d1a2c8688068b81b900dd44812242c24fe24141213090684a0866b2193033e4261c5534205d091812c6181e32fa19ac86e4434406e8836ea36f90d100d17037401b9819ac864c197d098609f508174247023e8258c32f90cf0335a080084a942f322f791b4c86d4436b21a201a2e0d1e069f035ec1afe06c2037081b900d48068e065fa483423f004a04250a487009628987024602a99102e8671050b023fc322c29dc0a0c143614fc062d24651226046301890880c2fd82f3431fc0c80241e0bcc84fa4359235990d10068a03720369c8f7411681bf411da08b212da0c9a19f20c5c05980c7105e646a321a910d100d17037201b508f7413b82754100111f4047e040ba15a40858160a242648020c9a335a193c32fa1a7c86a24344034780dd00dcf240904a9426802678258c35190d4a8688068f01b901bae0cbe465fa193019be335a0bcc8d3e48c1a17990d448d1e05fb0373c65fc10010874043c102f05e64687a1a390d100d1e037201b58197e8bf617bd04b6486a866e831e8cd6868b86d48254a35180dd004b1466b2134014cc0a7e025022a990d408d170d7d0bce4870a317c8bcc1a201a2e0da60374036f886b446647afc100108700876102f04d2059b810f409408b074350a1a3436241fa40ff4076003ff03d3c1f7e0ffa03c681fc50ee8918f0f93040145e722b5c15ac041245f722bbc10dc8c1f0b0d0bde463f8cbf8332246a9140c09d708d222f390c600596461309fe85e7246950c600596461304fe8332246880bac19ba0802863102cb233fd086a05ba0af3089e102f09bf04df053a86178f6e8314026f84f3429f8553417444bbc2cdc087a117848b90b0782810766859b918d86d30bde8855842e421848698469ba1a201a3c0da6037401b8086b42f790d10369a224a1b9a193c2f7a0c7c32fe08008d1603500205d123e24fe0c2433fe09a4043d059b88de862f8cff846f245c43504361d1a2e1a6a22d81b960d101b920dc886880d73068a0d990ad702bb058582eb110c85d70100522bc887f0221010491bcc914506f381c2425b44548211a05e544a7a399d0e6c86f0037a8383c1bfc04b6426408e783322452c096c8e1646f701d200bac446e132e04ca0473a253d0dfc8de70e0b066446efa37990de00de7073383a3887bc10050bca8e67439b21bc00dea0e1706ff0133510be11d60cc88e0f470b21bc01bdc0725073381d20157c85e542eb10ff82eb10fe86df2345c6c3c2efc266c345c6df4413025b412d91c1e8e164378037b81cce074802f2a2ef8337411687bbc11683e0c19910e120e4e039a83a38096c85e5426601780157c8cee0cdd045a1efd066446fd237f90de006f5070781d140e6c04b64337217802f2c13a827d41510337433f8337419910bc004cc033722af90e8a86f00e4b05e542eb0178033742f390e700e8605f7219890c1c331e0de038be0dfc0709080b047488430cd685f7213b013ce860209e306d4468b86ea83a2a1bc0733c2ef818be165a19bc19ba0bcc861c217305e6430e10ab85e7217f80c02331e14fc13e2210c43360a8a13360800900509530d171a2d0400421c9063837907168379071e82f3243210c3a10c446230cd682f3218e10c38068219ad05e6430e909c8200212a5215e0817422e810e411bc9091026884b182f32343d1a2c868e43440345c1a3c06dd037501b58850c12a510ee108f084884b182f3235190d4886a543440345c1a3c06dd036a0375c210c0cd64341031180c708c5717bd0bbf096d04a943d881eb0258c17702f2c1795177e0bae096d09a7026a04b684cf822f846f41344089c237e1c0e870543780379c0e8a0735080685e58340818b431c410011b4e86d64345034780d9c068e0828881782f3221dc113c106b083282f791b4c8688034c01ac40dba046d446fa15480a980638427b101282f321b090d100da603120bde84878412843b82b3c583c21dc40bc36991b4e86d6434401a281a3c06c206cb81b380d1c415e0d101b3608009051040ba2b3816ac8414160f04004573816d1109c2c1a09d413e20de0383e17bc8817436b234783474194051bc1005104c05a0081a2379c1bcc070502092253d095084320493811d51bf486f00707825ec25b4311c5ef43a38201a40b608028de6038281049092c253e0dfc0709039a811d908ea85e544cb812f825b4150825b41bc06efc14c8148e2a9a08028de603828253d0950849604870412853f018b44fb41c2408ea88cf096d04b64232041282830a17828084f085cb03edc1fdc07f8080086648200a37981c6e0e3e02092283c121c1446102e84b1468b2345c35241a100d0c19ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17212 21307 == pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17212 21307 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 87, 109, 113, 123, 155, 168, 193, 205, 207, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b61 b77 b84 b96 b102 b103 b110
