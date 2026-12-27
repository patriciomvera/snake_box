import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 95118293049477)))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)) (.fork (leaf 96217938911367) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 1187857)) (.fork (leaf 18143082831885) (.fork (leaf 18143082831881) (leaf 18143082815497))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005338427527)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 31338833174565) (leaf 57728185999397)))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 130303739125901) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702859460757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 65425170161715) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 125908377182341)))) (.fork (.fork (leaf 136617030286625992909299906) (leaf 136616439954784637960077444)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56629748359175)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 48933166964805) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 48933166948361)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 58829174317131)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59929625501773) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131406606508239)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 44535523155985) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 140244250453817950360633488)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672078421) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 134704470319253)))) (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631447)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7181459523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))))) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)) (.fork (leaf 136905372803301) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241)))))) (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192074449)) (.fork (leaf 132507192074417) (.fork (leaf 132507057856721) (leaf 141303419347153)))) (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 70926621139033)) (.fork (leaf 70926621122649) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 68727732019293)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007)))) (.fork (.fork (leaf 70927023824991) (leaf 69827243728991)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))))) (.fork (.fork (.fork (.fork (leaf 116061638510497148659695712) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4325761)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4440523)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4538831) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4473319))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116562057658446) (leaf 13825171534)))))) (.fork (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38924746820) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 5702213)) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x289b83ff8a294073903ad01e041efe07e128a1a1448a262514a02788b15249fc3ff81ffe07aa43d7344c1a26a899fa1b50a1647ff03ffca26e07f007eb81fa1a26248ab428e0147809a33976142c89a6a2610a16689821958133f44421ffd349ea240512d4268d0da850b23ffc0ed20ece03b001d881cfe0e3f076b81da11d8e06560268cdc1850b23ffc11be04d12888ab1510cac0fce03f481cd00eaa077d03d503ddc0fbb34ae9b3888ef450b218891ffc10a5287222bdc0af8057e057f01cc41ccc0ea603aa01de81dee07a903dc03ef81f8e08f7047f018981d9c84a127c1a2b78971a8af607c7a293c0fca8aaf25c5a2158085a1006465781a400d2c06a402a321515a1ae8986142cd047427a81c981c9e0749077301ea00f604fc70ec508df049f010ba86ac14a80c022afa142c8ffe07ff943040e72075a03c081eb81efe07e103f4343190a3c2c54427948ab850b3411d0a3848ab4279493f8200223bd142c8fff285a2203809040906039a21cd81cec065604d34f80850b218891ffe50ac4316818b81f9c8656a13d0fff285281fa40eaa077d03d503ddd9b7428590cac509b0477a2859a13a848004d3504795fc84296823c23bd142c8622457b815f00afa057e057f039981d4c075403bd03bdc0f5207b803dd03efc1f8c0fc7047b823f80c4c09a60278141e915bc0f8f45578ba2196c2507b02bb0fae8527cb7da82e83e3d155e505e1a3703e7d2a0814fb283701f9569c0b2c99e7b50654663a1995195e0cb6065701a781a2c160957f9044c444ba10e410ec078c679ea17391d2488891d9416651f1e8aaf02b9015c00fca8fae64b783e7d61a82222110ea225d195e087f067701a40469e30af4b8182cd8277625fa0b32862247ff13f75167e05a002ec017640bb40bb6039b039bc1d5c0758077f81eb40f7c07e007eba1fb40c4a062827efa237c127c5023456f010b80f948aaf02b9116fc0ae00fde43e9325bc3ec540441fbc842e280a9407434e1406a0ab007d262df87ca83e5316fc0fa495041964ae9a82ab02ab8155e4e0766db04f2280722abc3e5423bd085c359227f381f610aec4ff04657832b80cdc07ca62df81f490ab015040a7d93fe10872043a0d2a812115cf8225e089886644332a1964196c069115fe21738b09c100111de8cc703350ba5d112e88e6420e0249cd2ed3f8008988897421c810e834aa8caf9ba74aa50ccb076949e94fc6850b216651ffc4fb842d0816880bf20e76039e03adc0eba0f0703d881f900fe0cfca456f13ee89f083b5e142ccfc5076ba128415df3e0e11be4fba4d38210b80aec07cc47db22abc149e359205d3853ca65ba2abc3e6410010b328ffe27c0214800a42052205a301ca41cac0e9603a601dd40f4407b903de83dfd0f84040627c993e6d9f38893e027913e79155e3d9e1ece885e92d34b8e9f0d07c467cb83b1d15ed3e1a11be093e15f902bba7c642b789f0c88df049f13e1c0f88abf224e5283080aac0aae11ac07b582b90f67850b23b1d09424bbc5b230155a404410010b328ffe279921288128e04a4025281c841c8c0741074301dc80ee80ef6077f01e051e0c4f5e42ab015601dde877667b3230bc09e31f56142c885f279a8a6580ec0c9590820012863b953d649e8a84f00278925667a342b789e8ccf334677a19640cfc4f360777a541029f64f49279e885090edc8bbe043b0986996481e150ae41dda97781d829e8407604577cbbc849f01dd9155e085e279e4f33a5d485f88477a19e527b89835432e0249ca6942ab8085c2996021714848200223bd1ffc4eb84218810c810cc0434038f01c881c9c072a0399039b80e728e770202011e808fa4eec039622abc9e0c073e678aa2b7815ec4ec4442f0e3f850b2217c52e28664432c81a449e12072e675d038fd094204f477cd15040a7d8cb24b09c28599e028ade02b913b9da4a4217c52e28cc7465781a782c1204f102ccaa5c5198e86655141032bc196c0d0f0356834581aac15e6053ba8d0830e41558692a872c675d0a4e676e43ffc15be4ee014b8a14e00a7249d3524f0cc74332232bc0cb2a4c210be29715a6f93b11198e86644332a32bc0cb20cb6069301a700d3c06910352819e00d3217030277025f91ffe25b942ba229b8d364a5c5198e86654657832d80d3c0678068b05c0c09dd3a12127c085e5d3704004477a3ff89cba844d0227022781c7c074203a403a5c1d4e0eaf03ad21d709cc64e7a42ab015600e9cce7f446f824f810bc4e7c0278011c11d7cbaa44335219b141840caf032e01a780cf20d170b81939a09d08857003a8ab9d165928be60380a38190d6a0d6f038c838b89298b9260b328a77429e2bb705c762d1e142c8e7f4250c808842f015ca5d1d399111be093e03a72217809e004704335219b1195e065c034f019e49cca0ebe506105c0c77cc8a1644f38d71c3a3415ca5d452ef073fc2b780e9c8aaf19cc221789746ba2a9b8288df049f1394d9caa87cd45579328cd37532dd155e1f369c124cb742ab02ab8155e4b92272203bb81ffc0f9743e401e900f682ff357e187ce87ff030bc1f2e8eee039681ed01d3c07c8050b2311914fe305443d20b9f909401fdb4a82053ec1b1e86c84365236590d6a06b6035c01ae81bf606f2037801c6014fc4e18458b816559c4014df354f059a670bb38690a6805520b02a66e82caa8d582aa45394623429fc1b1e86c8436521ad40d6c06b806fd81bc80de00595453f054f117ae2a9a15bc4e0634e10aaf34ad04f226ff1328c49fa842e1db2854b09ba53786155e4df06647a32b90cb4865d4657832d80cbc06aa035701a8049fa952c9b8524fd66e9137852a58869e469fa1a81195e0cb6032f019a819be065d020033758477c100111decdd34657832b80cdc069e26e121ab10cbc066d04732239d115d2d820cd4573a080088ef4356a1ab91abc8caf065b019780cd4341f432d019c411cc8439021d0cdbc20545799783c28591ffc4db4039d03ad81dac84a1057783ff890504bbf47d3a155a6a0d367c9b5ecda042ab01561e2f536909af88556055702abc5f6c4da7472bcb51850b21d950942c1520e7a075e26a222aba6a0c391e6cf52ebe45743a1c97781d861ffc0fff07e701fa10fd2073403aa81df40f540f7703ee935f40b32afac450f8144833eeaee743372337d10ec34df4657832d819dc067d069f8566d5f5c152c09f90b4787ffa6e187ff03ffc99b64d4126b303f3c0fd087e903f503d5876ca4d6826b5b2e512e06085f19a0afac87ff842944dc32d7e1ffe4d2b58a90a1647ff135700fe00eb6076b23e9d0942482864322c54823c228590cac4d52448701d640ebc3498074f242965d9428599a884d4d4250924026a441da81d8c076642ac042965dd4285909424bbc647b4b9483b621f550ab12ef2142c8ffe02a5134cd0bf207f15db281f352e064bae042f91dd169be09a70f250a1647ff934990a3c2c546695219580fd24bae0f930ffe0278922ad10be3e5e1ffc4d001e2f134840fe120ea1ffe4d1e1370c941850b231199a2c8c6f031c01d640ed484a199bd0a166688a1ec41d8c84a199d30a166687212866815342897624bc425de4d02a681334190eba07e490114d0324042ecb43e44ecb474f43b5c765a1d96093805120cfba337d196c065a069f933dd78bd33ca1ffc07f0076b2f08c2a2b22ae1ffe4cea43ae81ec40fc807e9476bb20225d8c4296671411e11ffe048a03a503d591d8cbb2d91734cdd0a8a8bb9d909ad37e90112eaa2a2a3c4b925b0401423c228591ffc0fff040f8104009100489039aa1ce00e74873c039e81c810cac04a11db2932f90a2419f743372337d195e0cb60677019682a2a1591925b4cb8072f21560214a2ff3442fcb449d96872d846f824f899188c2f027913041142cccac428f01958085d22ae995285f9265187cda65321fb899463e5a1ffc4ca103f84ca282b94bc1821748508852810b84d6c3592264d12784908d2f320b32862242fd02fd80f98840042b902e9c96c88c37656c0a7782002215c0852102a142c8599431123ff81ffe2c54260a217e40bf40bf605fb81cf00eba0f0703d883e180fc807ee059b816780c480c4f03f821fa51fcc89a6023c210b876ca04f01ac9083080f98cc1542ac01f515ddaa9961f6f8331d0cc88caf032c832b80cdc0d07067301a441a6e06a526261310d0b9c32c945f301c051c0c86b506b78373c0e3206c907170f939724c23bd142c89e703cf33114090889fa620d0505023284e587ff130ec0bc40791573a03ed90ae00a4f3dd104004477a2859188c8fff043b130740908892602200fb65983c0fb642c282c385bba8d6f0717038d85c92858902c604d950c7285300302828180814a3750c85057033570917027f0670c7db28fb642c68b7751adeb92694ad2d129822493f442f1a51a607810ba4a0c2859980ecc0844d381f350f24842e39214bb50f9b4bca021709ad86b2434df0852927801f2c4bcc47770a6585dda84f00663a19910cca8caf032c832d8195c066e065f8339819ae069925e7a3a781e2c87c803d201f390e5a304e25f221738845c285997b808e759dc83e395ce889e724ed0f2e87ff82b99080088ef4ae9011640908aee1023821190081484ad052b041583e401cb41d3d295a972807a49689360d042f04294976caeed427830d4885283a79765b2eca127c360d977b0ffe25de0ed6842f4bb8850b212865d552d7d10be1d966b2404f2903504f06a35360d042f0d64a502c217e5afc1d7497543b5e5f728aaf05d38217c8b20d8766c8cf1462a042fbe142c8aaf25d1839fd15df2e6a0b32893e0279011c59730866a4336219b50a50b06e094236467689093e027902178449011ca1ffe151b0f930a1647ff01fb10cac67d215de3b1e1d9c857a1f5d08ef43112293c96d6857c02bf02bf81f8c0626076722bd80fcacb7d42684b6187ff12dc869d6868a432c81a441a5c06a502a2a2af90c02178a1ffc160942e881a79195e06900352234899d612d941dae04d11ac909ad9986c2bd809a235921b34853c843b346f8ccf848487ff92d110938093e02890289c4d6c4b5503f48d4683e4d2d4d92001d8696944b4f43a692c343db52ba09546b646182a23b5da8d4100508f08410024481cf06a34bfce0802847865692173895a0cb21440f81040086a086e024481cf01cbccb334268813c04d6d2aee142c87204250813444d6c4b2b57f9a277da8d42859917a8e7e5964a1c05291886b50281017900db0132608028a16658aa10441d0e077c078392c5c0ec284a1920104d102784a7aa585a1d341f0c07b643da32c3509e004d16adf0a1664a18764a58121f902d1e8dfb435a81c04659207e6612f87c8a57a2275c0a2204f02569ad1f4142c95041964813c494b08fe603b6a1285a6f4285909a23592135b12b5595d014fb0a82129d12bbc84a125730ed783ae8d46874f410010b3286224a820cb24951685fa05fb03f990f988572053ba30dd0a78938b0355214a4a0041f500ea12a9e0ea12a8e95224acf0268c941a564a1f412d1e8dff435c03879269413444d6c4ac3472b81d3448ca1eda080284786557a207c086a086e072f32ae86a341cb613ae04f0039022859094209df245ea39f935e29d0c486e1483a55523a796a3489d70278347da53d92a70953e4aa3446fca8b865b0335e4f1c28590ecc84a11da248e384eb9250809e21f5a188c94fb0a8202fbd29b00bd7031ca1c610d740d960c6da35887ff81cf00eba07e403f4a91943ea529e89510b51a0f494a7b1a8d09194950034df03e723c5d418523322a5814c7078ba6a3c31b7233248ca1de20b9c4a57253a2589d298e34aa1ddd0a1642cd231192c4e94c71a5512961185e07c64a7d8d5911e2c85190c6da17b4162e06c846cb22fb90d6c06ba05e3817900e3807181337218e5171e193666da1f3a363a1e92532c2eed4663a1995195e0cb606570335c0d320d472524a1ec461a81e9294244a36186a03bb8282034df0d6f828591ffe48cc1bd22da9113ce0f0e64ed22b9908b249d042c1495782cca3c1c166e059e2513328bd174ebcd6142c8fe650610da9113ce079e64ed215c0942e3eda08008a1647ff128681fcc85d410610da91097c897e44f38a9bc3cf5278c1f6c9adf1147a8c310d6a0dff4380b7ae82e70422d1e0e07cc55fe215c80ae00fe647db217540bac20c2083e230c82cd231190bf205fc05fd01fb409e049eb24f9aa6585ddac9f24663a1738195e2f0144bf232b8844cd4683e6cbbb528200fe7461f2389d1ade070e93cf055803eaa1f35619cbbb617de90695776ac3503e6c15c4330666ae0ae5206a0b348b57072b83d181efc0f879159040044732239d08cc04650457893f0205432bc0d200d364e8f1a8f0c6d840310b3085ec05eb225d8200216650a4005210291029181cac074c03ba81e880f7207bc03de81f040f840807020301670167c49b24279013441ece857292d307c44268813c01ecec96942b803db992de07b564ce2130410ec2683422621100198e866446578196419ec1006433f26bf831123ff81ffe4982110ca225d0898a218466f2110008740caf032c81a401a6c06a4069381a741a9c4985462382c58179e15361ffc0fff02f124598477a3ff8198e86644657819640cdc0d26035301a440d4a4973422001211087493d21ffc3fc15493aa1bc54f4156066ce94fb0a8202f5c65922fbe11de853a4344a34591a2e8caf065b019700cc4066e0332819b04432089744732249c220c1e1515ec1d8211de8cc7433221995195e0659065b019b819cc0cd724a32104850b231190b180590031ca1409734c10e808ac09fa091b04a16c8d30866d490fff03f4afac87ff01fc01fae07f2649803b5909a20ffe2411010015c708402135b0694509e120aa142c84f4027748ab850b23ff80938093e02890289c33ee866e466fa32bc196c0689069f92470915687f2427a0ed6a46f124410aac0aaf248b32402472c1db01d8c076a03b203b3c0ec2c05e920c076c076301da80ec80720076781d840e8025bb0ecd48e22480123f50e7a075e1b2307d5872383a1c6c8c1de2142cc8e66479123d90e7848bd44d3b51a9b230ed110fa007a690110401423c2114408a4090e048781d640eba0ebf5a4c0c5210b9ccd062a36072d074f0d919e27439bc0eb007be1b1a07d282cca18890a940aae2467217640bb40bb6073781d601dfe07e003f6818a00ed2c5bf917348b7246007659278a35bc1c0c2ec54386238790d6a06b806ff81661165e858c78790eee03e683a7a45dc1cf069be1c960f90072d1e27a1e924045202d0bf2073c03ae83c1c0f6207e4076bb2021d89467e115ecb10264201f161ffc0fff03f801fc40e740eb603c101eb81ebc0f7f03e001f840fc40fd703f601fa190d48ade07ff121f834dac884449f0145433ee8ed643372337d0ce2857a0657832d80cbc0f9743ed21aa81a7e0d5e0b04a86e87ff120881ffc26b61ac9120687cbc289c90561a6d47ff03e5d9040487605778ed68200223bd1ffc2e8b44732239d08c8083f02bb01f693d6888ae34394845643132195144e4819904d4863904d48211f2f0aae8f670ffe242a21270127c0a270cfba3b5990500cdf5e28a3e9d196c0556069fbc4b8268921311ffc4822135b069452c13212a2a58a652142c8ffe907f26b61ac9069450ae4d7f22820bbb6142c8ffe162a01fc9906cc839076b212846c8c0fa74557120447cbc24f8142c84d290670ffe1aff213403c8410011ffc04d124158b76976ca040224150f9787ff48228b81859a1ad7c3ff86c8c3b5a1ffc2c5447cba2abe410c2abc7cbc1345b05c19a90cd88caf032e01a781a2e16096bf90ffe055703e5d9022885e02780134461a8bbb6764e04d1042f813b86c1a35920b818b12d7458b5b6080088ef450b218898f0489d7028e013d013cc47d523eb21020089c089e044f8120009020eae075b81d391d7cb66a03a32134410be2b811d59a1a791a7c8d3f465781964196c0681034281a100d5c15e623ed91f75142e0506174e09b783112bba4272c18890a1a0a1f0272aba744dbc13463e941dd90f0a8ba770394794020031ee910be042c021503d9c1f1e07cc03e501f390814bb650a96032b90cb48caf065b019c80d0a0d2f03550337c0d5ced468f64151b47b383e3c0f9807ca03e729ad9e25c23bd0c44c7a71b3a91e598f4c857d07df03f1811ee08fe7e5545300f8904005ac90d9d48f2ca9961c18a12f912fc8fe643cf212d4095a34eb0205232b9195ee6ea0fa443770fad08ef43112241c0f400f5707af823d808fc0c4e07a3a1e950f648f275b348217c282035de1c9535c7885291dc90bb00eaf077f01eb00f7a0fbf03f703e991f2c84d11db285c0c10be35926f4b040042ccb1d95128e04a403a081dc40ef40eef43bb2217c09a229966a0b08ef431131735120e04f604f7027bc09f00e8f03d001e841eae0f5f047b011f8189c062a07a3a1e9510be040057f7214540a240a2723942173817cc474563a32c35233dcc35235d411e1142c87b25b42acb250baa07014381238191c0e8704435a81ad81ade06b8035d035d80d880dcf06fd81c640d800d9f037701be80d920e2e037b01ae60064c3508cfc46ba03d92da15098246f146578333819dc0681034481a401a5e06a406a791c148e24097e453b25294149f18161ffc170345d3017401a7c85e2032c8349c1a9c45b02306a21fc179e2a7a1ffc0530052f91bf5174c0a6f2350a178926543ffc12fcac4b5252852940ae8c6a14d36216b4087024b746b7ae558200228590b328cae03340341c1a4c069c034f01a980d5017032366a14c014be0c1e02052233c168e84e5021c816b41e4ea971525ba1850087c0d6f031021b740dd20e2e12272b955141e04c6497f0ffe235ea1a290d188659032f01a440d4a067a04bf212f9294a460d443f825b8179f167a14ec852915fac60d82cca3ffc174e392a04bf212f98d2e46aa4657832b81a4c069c034f0bbbc162c30a0270d0689034801a9014ec94a5029411a8510fe096e50f5040047ff810290cb0865d432c819780d3a06a0058b30af87ff814c014be24a52345232bc0d120690069b0d3ac0b0a4686443b05468657019d40d3c2eef12df059947ff03ffc0d200d3603520161434ca15160800c62f45d38e4a812fc84be425a119a50a600a5f054b8a5c50872040a432c219750cb2065e033b01a806b8e25be8cc62971421c8150814ec934d8bbd043e043f811188baa465a0787a8f0512ae0541523b0400450b213048c740a765a75814a41e9c90064205232bc0cba8cce03408197808b806a004d70d71c136e8f2742ff0283c08dc2949036481b400dba0e2e071b026790be0e94a0d12868a4657819640d3c100643488dd0d0a5213b2456fa3fd9b42a13048c04887f022302a5c8c1a8529230f21a250d188caf032f032b80d3c067a0b81908b87ff03ffc14ec853a4b81a2e980d3c8caf034081a401a5e06a402f1015d10a92855c02ae89b78200210290cb0865d432c819780d40170365330528022e0301c4dbc100152e2843902a111779195e0cee0344917a10a600a5f0205219610cba8659032f019a40cec0684035481a80119e0c1e0b818139412de12fa14ec970342e8034f90cb20d27034e835381ffc0fff48110cae034f040192e060530053b21a310cbc067a2117067d433f232bc0cb2069e080321a282c12d40e0b32862262caa2cfc0bb205da05db018b41d5c062803e921f2910be04d10200316708b568caf0657019b833ee2eed4332219640d2245af054f214c0081484398b3f0400443f8a13c8b3e102a198e0690124821274093c19f7466f219640d3a459e5427868690a522a3a1ffe0b16153f0d264693a32bc0cb20cc7066f067dd248500c9185e43e0224f109762c7cd835e294100111dec532420401138113e0481075b811f00e9c8e9f442f8d9a809a204f1023c22859188cc55146b7835b80d8c06f506fb11578122c8d8f436421b291b2c86b5035b01ae00d7406bc036c0373c0e1806c0036e036bc0e3029bc14bf018e581d40a3f55b4b12b1352c100508d8058d14d6011d908ea841242120e91115ae8d9e455b22b1975a411e1142c8c46436481b400dba06e906ff0385c0e1c071d048b2965d08d8058d0284010f80b2cbcc4451faa5a90c8205ec043b017d50c9ac22b43a222f1c0d8893a9536544d76297a2e9e01d423bd0c44c4de42be015f415fc0fc6047b823f81f3e885f0268811e14d1a04f121478c3506f1e04be44bf212d083800799627001e3189ce843822808245948b08d8f436421b2982bc8d6f035a81ad80d700d6e03630373c0e1806c0036e036bc5378a5fa080288d72278235bc1adc06c6037081b985358047544e7a104909aa883702308b0f869d63eba142c8c464374838b8147e8502031ca2c7c0bd9087652e2887f161f0c2dc615eb77944af309f843b110d185dc13446c1a44d803ea0582410bf0dde174ea5b22a368f6707c781f304d3804d1225303c5989568438021c810e8899226b6316304784215069754934892606b7824591adc06c606c7a1b210d948d96435a81ad80d7006ba035e01b601b9e070c036001b701b5e071814de0a5f84d4ac15e44cb267582788ed9476ee95156250a6f6843b1127d09e21515536ca1100111ca02609e2a652122e449745d38546d1ece0f8f03a7269c8200223bd142cc43a420401138113c089f022803a5c1d6e074e6242a14040e8884d004ef8217e1a1c2859889a0a3f5e948134409e2085f2197103a1188cc46246b781b340e1c0e2e071b0f5450c72859002f210b400bea864242ff10c400ea286082233023b908ea846d834d059a436221ad40e02bb0608028d6e036301be011dc84754423011b808248746420c0105857023ab3434f232bc0d1234eb03a8ab93d0ad2db9208028dcf437421ba50d6a06b606b781ad00d9806c6042f90cb811dc8475442301049082c04924587432da1f0910d42a368f6707c7a911842fc433843fa9718477a28590c44c03a21bbb10a90a0204d10278c38e8477a28590b34862247ff10fdd0af8057d057f03f1811fc06260268813c4851e30d4051fade3c1b9e86e84374a25f9097c86b5035b035bc095404b4035a035fc0dac0db7038081b640d8c29bc1bbf22679132e869e42f802f5809808caf0265216b1098206900352010e00b5ad3fa0b32862242688e82d2fb229961f6f8d6480bf40bf605fb81678189e34eb13a6813c412fcb9ba507f232bc0cc8c2630ccb052084b70401423c228590b3485ce02f882f9884bc8485048b90d04878085200523814981d2e07ba07c301ed90f68885f1d05a1340144e051103c52db9c0a020f6f451fadb912a681ba2877cc3640e9d08ef450b216698074439842140217c2a368f8f026885455195c865a4657832d8198e0cdf0242267dc08804366044b23c5908700501051fa1ba10dd286b606b7836980db206c60265223b916de045d022f0967a0b2223bd142c8622601d0134409e2437761c5214048284857d1d05aa65a09fc2859147e8dcf437421ba51bac86b5035b035bc0d7406b406bf81b581b6e0da6036c81b180e0029bc86ed0f9f8521047842cd30da9123e045d0247011780b2c858920a12132916de259e080288ee423aa211a1a3c134010ec225a080088ef42270227c08a0085f219701005142c84d1027890d0c147e8dcf437421ba50d6a06b606b781ad01afe06d606db81b640d8c047544772a6f008da0412420b020bc36c2133a142c850181d104004477a28590a080a2e216721020089c089e044f811401d2e0eb703a72f4a409a204f1042f90c02195c22f80ea28c0686210a1646232283c0e8cc30b46b781b341c5c0e3612ec218e50b20064242ff10c400ea288be0249210e057023ab3434f232bc198e068102262287c4dbc2b7c69d68a4f0345252dc2b0416691aee06c6037a837d80e220475445f02ad87ba48b8f185d0401423690bb11ade0d6e03630104908ba08ee420b020bc691c0744426521b611b6c86b5035c0d8e00d9d0b420802859a4623211140d8206cd06d701b741c5c0e3612ec211100c7285900321216d84cdc85c90266a130185a0041260d301ad10d6a06c4070f842cc4774117410ee124a11de8622601d10a382a3687b407c781f3009a204f11db290135085015154657219610cb48caf032c832d80d0a0674066f81ab833ee04844af301459088026f6421c021d81e2cc2a94463824b90b144fee142c859a423b21b110d8a86c6435a81ad81ade06f4037c81b300db2071a026522dbc4cdc85090830a2e3c0b9036380321215b5812a124a0fa9097e8502285a11de8a164311300e884f6857d057f03f1811fc0f9f4268813c410be30d41bc7812f912fc8a0f20e0079982cca188984c285fa05fb02fdc0b3c0c4f03ea29d3409a204f1042f8bbb56b2417d914cb0fb7c198e86644332ad3ac12fc8caf032c832da0274217c765a04d16c3b4259429003a5c0f740f867c6d04004477a11e183448c862103a1020113c089f075b81d3910be04d102788f4a40b184216210e81d19845209166115a1b110d6a0d7f06cf036dc0df20e3712cbae9100c9a843e1d1b0305c4cdc85ad1d59a1a791a7c8caf032c8331c0d080897428684e58200b06a823b4363d0d9086c9435a81ad81ade0d76036201b000db80d6e14e1c1d5a0e1218580c9a8e37435a835d80d88a70e08dc04784222811b008da0916436421ad80d8006d4036e01be8746c0444025d099e850b21889807404d10278907650850085f0215054551f1e07cc065721969195e0cb6066381aa819be06ae0cfb8317d2bcc0509023c307950b18046c048b21b210d6c071c0326a305ca53411e108ec86c4435a8363c1b3c0916449302c7c126e9a5d021f0896a0ea0546d1f1e07cc82bf29bc133d08ef450b218898370857d057f03f1811ee08fe07cfac3506f1e04be44bf212d00a1241c003cca163008dd06f253d88caf065701a79777c18580c9a89d64b35871d9db28d64869d6406342cca1889532c3edf1bd1a25f90bf40bf605fb8167a0894a6b0834c84220423c1238200a111408249a58086140d82083900e882ca8428042f811e12a368f8f03e60134409e23b65021505455195c865a4657832d8198e0cdf0cfb905ec122c8d8f436421b250d94c15e035a81ad81ade06b8036201b000db80d6e06d78a6f17dc42859188c89260d2e82259087c416b46b7836b80dba06e9071701339147e8639428104c08363011d911dc88d7022a0f0ec797505582a368f8f03e60134409e23b6576ef0a1646232363d1b2c86b5035d0373c0e30923608f08a1646232134409e2413a048b2363d1b2c86b5035d0373c0e300a3f431caa6150a04058920a103e7e031d04f4532c3b2d44bf225583c8c23bd1f8c08fe821b08ef431122498821ec11f42be83f1811ee30d41bc7812f90968040142360163479888d6f06b701b18535804764209210887488899e4368a1ae036f416650c44b5920a2c8ecb57dbe34eb04bf217e817ec0bf702cf0313c4e9a2eed602a39ba87cf81f51ab7c23bd61a83b2d447b81e316f1ec156080088ef42270227c08a0074e442f811e1188c84d102789039d81d40639438aa1c591c5c8718435a81ad81ade06ba036201b001b3e0d6e06cb0a6f04b2a245a142c85021a470744823c22859188c8a3f46e7a37590d6a06ba06c781c540e000916431cb02a80b1a165a080088ef423c22859188c8a2e1f0a824591b1e86c84364a1b291b2c86b5035b035bc0d7006ba035e01b100db00dc606f7037ec1c3e0719036001b700df40d6e037081bd41b5e071814de018e58116844e022801d3910be40aa02cb22859141e04d68145058202c301d4569d68a4f056f81a29296e2afe0b3485900321216d84cdc8b8f02e481720099a84c0604a011d50ada8ac7156d040142b4811b40824c08d030521182044c12c8117e138280744047810f08ee420c05668477a28590c448a7f02228134409e2406842be82bf81f8c08f7047f03e7d1f1eb0d41bc7812f912fc84b402550283c099a87994260212d453d884ca4657810f1104c401a76ca35922026ad3ac80c407d46c3b059943112a6587dbe3c5244bf217e817ec0bf702cf0313c4e9a2eed4663a19910cca8caf032c832d8195c0ccf72cd151b43e60a658097c897e5dbb13a78214011d911dc845402688217c09e2151b47c781f3076ca3c3b02370f2e8200216650a42052203dc0201c080c38bb1ecf0400423c228597fa48408074b83adc0e9c8ebe5ffa22f98659285d50380a1c091c0c8e07438221ad40d6c0d6f035c01ae810be0d7603620373c1bf6071903600367c0ddc06fa0364838b80dec06b91fef2a6f0801009165fa9bcd78200a11e1142c8c46424281404147ebe1b42c8019300c728642430f01814156c3dd242368104908ba087727890478450b231197fb884851ff30f4e17c5c863003248188141f68501042fbfde850b228b810be0a165fef214247c3c85907ae1074442683aa4850b2fb650a100a1642c68fa58147e84d1042f8fd65d52410010b32bf974290014840a4407b803e08201c080c0f6743daa1f117f5e3fb21f6ca1635fdcc15391a4c8d27465781964198e0cde0cfb8897850b2fa580a100a164623228fd7c6afb1608f08485048bbfae82e7291b9ea6a16407f54058c7c5d08ef450b23119145c064c1ec3af5c01ade0789443b09a0d08800484480323379195e065903480349d344423bd142c86225f8b215f40f740fc6047b823f81f3e8f8f43f2afd587ee8be7b450b2cb250baa07014381238191c0e86b5035b035bc0d7004d1042f8373c1bf606ee037d01bd869c0be1b29330478450b2fd89659287014381238190e0886b5035b035bc0d7406c403600367c0d9206b914de3e509f4b0fa0910be0a1642688d3810a100a16451fa14087c6a3ec0188d05901fa70fb8108f0b2c94703235bc0d92454208f08a164623212147e4c85ce05f30cb250e02870247032381d0d6a06b606b781ae009a2085f06bb01b101b9e07190372838b80dc434e04280828fd0c9806394321218780c0c04d502770f73061a807995bc78d779ae3c2859188cbf1d1f17218c00c920620507da1405f8c42859188c8a2e03260f5c00f1884d16d1d0401423c228590b328622453f811147c6e85fa05fb83e180f9887d447f32f9e07dae85901f70212147ddc3e2e5ec3a28b87ae00d6f03c8a1af80d9a0e2e02688217c7dbe3d8e1f78823b909248416087b045402770255826e42859188c863003248188141f689f7028081e4509a2085f04ab013b87dbe26da0b1afb660d0286824657819640cdc066478c10478563c8916823c22859188cbd4d1f420fa58147ebec7048b2a6140d928d9646b781ae87c5607180c730c465f5e0f3111ade0e270310a31f80c728715435a811b14cfc10050b348c46453f818c07c568d6f036081b401bf40dfe038e816590b10a07b42f8017a40c9006204389238990e2886b5035b01ae80d6807010382836380b58a9bc0607024dd11ac04125b03a1060105e16f2188c8a7f06e7a1ba10dd28dd6435a81ad81ade06ba038a81bf01c4e07000310218850b2cad4e78bf0a164284011e1188cbe22448b218c00d928d6f7c573d385ea581425e94411e1142c85ce05f30cb250baa07014381238191c0e8704435a81ad81ade06b8035d0134410be06c406e7837ec0e3206c006cf81bb80df406c9071701bd80d7229961ac90a6f07c9e05965f29212447c3628fe08f08a165e6b8916823c2164022a08a16448b85f647c8a0a3f4280856543c8c1001142c8c464517019300c728642430283ed9149e04ee053b225f90a6041c609a2f8c6797e1eda188c86301f15a35bd729cf8500f8cb60d7c3b3c6e1ed48f6cc31041669188c8e060713818810c42864803080a6ac2d6411e1122c86c946b7bd879ea5bd28842f813b9a8d431190b2cbd51458701928156c7aca0a10285a08f08a165e760f43d7b9485f105f30f3b90e02870247032381d0e0886b5035b035bc0d7006ba06bb01b101b2e0dcf038c81b000da806dc037281be81b5c0e2e037101bd80d723cbf1ef7028fd123c05017b750a1645170285953783de80284bd518200a31190b20064c031ca190978e286050303017540c3c0ab6026a8f7307ba4846d0209212e808ba04cd4249221dc26041005088a047654d6015b5084810c208dc29c309d53d5242c80f1c508f08a1646232f6e10c600649031021c5141f686ba048f014041b1c08ee42143d899ed00f1b87b5206205e5f811e1142c856a023aa2478147e8dcf435a81c040e2a9486142c8c4643892389d0d6a0d6f038a81ba452de18e608028a1645170f2fc7ae03d8746b7837f81c5c3d8942140f63808ec88ee528d211b408ba24800e2506c446c721ad40d7407015c7d3592135b3c7086b701b180daa0e060713818857ab80c46431ca1c550e2c8e2f438c21ad40d6c06b8035d01b601b9e070c03600367c0db8f4460b348c465eb0818e541f607154717218850d6a0d6f036c01c30496e8bc705bb24d082f20f56d1ade0e270310a181125bc38d80c848604194da11e10ad42e44122c2123823acf2fdea7431191bfc0e2e4a2d3c715ea58f4e5e9441669188c8b0f02cb237ed1bfc8dff435a835bc0d7007010713838780c408621431e81810354017d67a523d3402cb237ed7a5c37fa08f08a164248828fd1b9e86e9435a835bc0e0207150713a52182848a168623218e50e2a87164717238bd0e3086b5035b035bc0d7006ba036201b601b9e070c038901b001b3e06d4036e035b81c0c0daf06cb2bf1823c224591b1e86c946cb21ad41ade06ba036101b101bf60712070301c6079dc3cfe1290bc718200a3119081a07c543102188579e28649031ca15a80c0a0606046304758623216590c7c7a06797e32c978e3047842428f35578e28a1642cd217580baa3cbf02d621c050e048704435a81ad80d7406c403600367c0d7229bc4b2d0508023609379e38af2fc0b1a0a16428402859188cbcc243180f3111ade0e270310a18f818fc059648da8a3f86ff042082cb4f24108503cbe79353b2d0f690401453f8f23111ac3caa4389238991c4e8714435a81ad81ade06ba035a01bf01bfc0d8e020921659287223ba0b348c46453f818810c42861003240a6ac0b588701435a81b101bee0dfb04772a65c2cb4311914fe06395e3701c5511dc86b506fb837ec0e24a6666b2426b61e39011b00b348c46453f81634533e86b5035a035fc1b3c0701038a824dd0c72a9bc4362a1b191b1c86b606b781ae80df80dfe038a016590c40bc620c433c530f693b2d0f9d34df1e298f16850b231190d8886c646c721ad41ade06ba038a81ba40e2829770c730588430817e78cfbaeed831f058887ff012880e840ee603ba83bdc1dfe0782478381de1765a3bba2e06eca22c12e82e76880eee03bb01f345cfc07a47895152c76ef074e1e20a1f3078860f6707a381f29df941e840f7cf0fa1ffc07ae07eb83ff877ea3e5e0b1ad8e20c44bb774a8aa32b90cb0865a465781964196c0681034281aa80d080cdf0357067dc2bcc3c01062fa180013f60c3644dba271828b423bd142c862247ff0275c09e809e603f921e7509a23b650a960eddd2a2a8cae432c21969195e0659065b01a140d540d5f03420337c0d5c19f70af30f00418be89fb1dfe214590b0892ee0b32860d1783230d9096cbb1a0b32860004fd830d90c78860e05df8b4783e603d9c0f683b6f02688bed80f90305447c78ed94214a3bd046b78ef940f9cb8d26d4904f10a960eddd085015154215032b90cb0865a465781964196c067203428357c0ce806b2066f81ab833ee15e6779d04785b710c468363011d911dc88c7022a023bd08f08a164311231197742059846fda1c010d6a06ba06c781c541bac3baf051fa14100a100509048b218e5122e063a02422317d088060e611de84784311227dc123c05165ac8024591e5c89260283069740908a49118bf08ef423c228590b04091f1dc682cbd1bf68700435a81ae81b1e0dd6048b224980a101a5d0242228fd13ee123608f086224623216240932091646c7a36590d6a06ba038601c6028520bee42f3032580c72863a090ca317d0a0810b0274f299676e72eef577ba1278becc422d282017d9424f2490850b2275c09e809e6026883e3c76ca3b661db087ce8a9607ce835029ad90cbc065d2a2b3b5f1da387c68a8aa32b90cb4865d4657832d80cbc06720342834bc0d540cdf035701a8033ee15e60477a18891ffe0f2e5afba2b9d180c15d25dd92996135b0d71c79743ff8155e3b371d9222bdc1d4e0ef603d401ee40fc007e243f20ecb43e843ff809ea074803b901e880f5207ad07af21ec40f4c84d11b0685c0c10be35920852b7a585d38134410bee82e762485f903ae03c180f6007c207e381fb40faa84d1042f8d2446b2417031625ae82c745804ee5adb040042ccadb6c6da438c65d822251c0948074103b881de81dde84d1042fb80682002100511de8478450b23ff874928408022702278113e0480024081d081d2e0eae03ad23adc755689d7028e028bc0a3404f404f303af90e8c84d1042f8d238570207445d59a1a79195e0cc7067701a040d1204be5a75812d00ea2a30c46fda1bf91bfc8dff435a81ad81ade06b8035a035fc1b1e0d9e06db81be40e0207150366037bc0e3406c6070f0e90d08da3a44048b22c38117c04744249210880870099e4226269d8143e3a5242ff09b782ccad71d168e8cee425b01838195e0d0709cd04d1042f8ea8c142c8ebe5c692269c69be1d12142c84f104d30ea050d5a86ae4657832d80d120d3f1a7581d4546188dfb437f237f91bfe86b5035b035bc0d7006b406bf8363c1b3c0701038a81c680d8c0e1e14de0d23857023a5a0e8915e61d3b81d4569d68689468ba32bc0cb8069e06aba86e8200a11e1142ca30c46fda1bf91bfc86b5035b035bc0d680d7f06c7836780d9806c614de0d2380e88a597048b22c38117c050104772124908ea8846020b041282cca1669168e85bd02d6216d40b6c0bee423c22859188ca59702f6024590c72946702808642820021665734e8521029138bf822125978200a1669188c841242300e8d84cdc85b505b7016d817dc856842f6145f823c21669088a05c905c702e3c0b90099e4222224bc86b410010b328fff024e81278143e19f74bec819b919bc8caf032c832f8198e067d0348034bc1a6c06a4194ca14c014dc0a5f020526974168e857442252be88152e0546521b869b1222cd8346b2434eb1cdd232bc195c06600334019b819ce0680069301a700d5a19f70af30bbb50cc88666432c81970197e0682034881ac01a1c09df0200223bd0b32b9d70242210e813f439e20205214a408b40415453b212c5124c166510fe05301321096e514ec8b4742a001504620a86000c79059943112110073928530053b214a0168ea86b42a0015047394142118bf0bce4b9d040042cca10295d06843902948297c4ca80b47426a011a40962060212382285c4db410011ffe0cc70348034d84920849d024f067dd2fb20cde432c8349c0d3a2bf50205269740a522749089508ef450b218891ffc04d1042f8e61d0afa0afe062f03bdc0f740fbe03f0a3f1811ee08fe07cfae6440fca84f41a70b8d2850b213c461a8378f1bbf21a796ee68caf04f30a7b03ccc16650c448ffe1cb0217e817ec0bf7062b018b01e0e0f8602cf0313c0fe087d45ac90a65872c20fe642788d3ac4e9a097e5776a331d0cc88665465781964196c0cae066781a081aac0c36428801001095a9d9e72ac285a142c8ffe1caa01e940ef007b607d3a1f486c3a07d64852813d1c694100111de862247ff03ffc71e28ee603d083d5c0f5c88f6023f031385fdc851502890c35071eab92a04bf2e44d0d3c8d3e4350232bc0cb2065e034481a401a6c06a4069381a740cba34eb15fa816140814843902948257812ae893208008fff0677233bd0cf48caf032c81978195c0d26034e01a441a6e068c1a758afd40b0a040a421c814a408948546454b8a76850b225f9097cb743425a08e7515be0dfb437f237f91e9c86b5035b035bc0d680d8f06df81b901b8e06c61c7e227986b8e3c9e142cb48d026a8d71c1e4e8a0f023709cf850b21ec96d0a84f471a7360d1ac90a65809dc097e425f2e39c5ada849e0bec90898200216650c4485da05db016746f8a2490424f067dd2fb2066e466f232bc0cb20690069384ec8081497b36f7509a7023c231190bac05d51964a41f01c0c8b2f42cc235bc0d920e2e6dbb040042ccae2e90a42052205a303a580f4007b804038101852361ed6142cb81244eb8147009e809e61c0e0217c080088ef47ff0e229089c089f0240012040e840e97075701d691d6e0ebe43a321344691c07445278a35bc1c0c2ec5470f21ae01bfe3894434f232bc0d1234eb711735c74677219e5195e065c03568355c2bcc286e118607518268810010b3286225c3b217e817ec0c57031601f511fcc879e53a68a6584920897e425f2331d095a04b5280108ef43112e13d0afa0afe07df023dc11fc0f9f43f2a1e6561a835de14f62d71d195e0cef433d232b80cd00d070693088750cb2065e02868287c199e0682034881a3069d62c4b54faac699095c0602021c8117026ec3ff8709407a507d3a1f49ab7c23bd0c448ffe1c18a13d809f00ee603d083d5c0f5c87b24793ad778548c35c74787a19e90cbc24f14346035bc58968e0611cea4021762c16650c44b592135b0a65812fc84be5c1021768176c059d079badf14096a04ad1248240f0cfbc3ff86f4607f25afa879d8200216650948074103b881de81dde84d1042f8a65825f410010b3298d602688217c700a8947025201d040ee2077a0777aa65825ec16651ffc37141bf681fc00eb407ae03f083f5c1f4eb592135b0a6586fe22e384298029d90a500b4744b72d2d82788b5b5093c17d92117040042cca1889214a2feb5b52035bc1adc06c607030dca46f7237ab42ed02ed80c5a062e02ce81f491fbcb592135b0a65809e2097e5be289241093a049e0cfba5f640cdc8cde4657819640d200d27034e84ec857ea102a08008cc74332232bc0cb20cae069301a442764040a443f814c054f4188918ae062c07f32d64869d60fb65147a8c310d6a0dff438a81ae01c3c6a1a6f4207d643d901f946b2426b6027737a39a6f8f2694ca0bb556b6c13c46f3807a507cf8ddcda8d4c3506eb637731bcb092415328bb5611de862242be82bf811ee08fe1bbf233b919de867a4657819640cbc0cae0693088750d22068c1625ac699087204460803214c1607c12f912fcb7794657832b8845c16650d12069009dda2cd812dcc2be080088ef431121a790d40b60d46578197815fc0cee034481a400d4829ec032e825f969d607994a5283eb908dc040a5186220dcc29423bd0c448907027b027bc09f008f6023f031385fdc85151b9d012f912fcb74916062dd0d292e1a26473a8dff435c03878548c2ec51e1f059956062345d0cb80d57030ea187116cc05c4168f04004677233bd0cf48caf032c81978195c0d26034e01a3069d62bf50205210e40a522a46462704004477a1138113e0ebe42788d2380e88aec01762aa6f00e188e1e435a81ae01b3c0dff12cb82cbd0b30858c6c710401450b216691ffc0a470292014981d2e07a103dd01f01081a09a617f5a35bc1b0c06c6037c037d81c4e36fc03e2ad64869d6dbb208f08c464310218856c9636540597a16616d06863e024281264217a847544df8159046343dbd6dc80478528a856a9147c293c15be2c0e5d590b0e045f05668364837f81c5c0b2f42cc28ddd126c8e6e080085ce1b588dad831ac36d21b682203c09a2da821ffc2fb60fd90400450b216651ffc04d1042f8dad16d4089470252012940ee2077403bd01e051ddea9961b52212f1134e0512050f01db910ec04c24acb044c850b213d009a20ba703c2b6a0850b23ff80a40077503de83dfd6d5084f405d387c4850b22e9c0f8889a617f5a35bc1c0c0e276ccb0ffe1b2d0d9d46d2e07f003ad01eb80fc20fd76cab0a165b4623ab81d5e0eb71b39a269c0e88a689043b0217d9c04da1d0bb007ac07df81fb9b2ac2859134cd9ce1ebe34df1e1f04784623229fc66fc14671b1c218850c4086b5031f037dc0b10891f02b50475850b213d1b36c63585fd68d6f07030389c6cca366a1b34a2e9c7ef49a2475f42e9c1fcc07e503d9365582cd218850c40b64b1b2a02cbd0b30afb2438aa1ad40e186a8e1d2e07a103dd01ef81f0c360d2e070c4646fda37fd0d6a06b8038a838780c72863d0bf10c46432481920165e900817df040142cd23ff80a9436344292014941e8c0f7607bf01f011f0e0a1644d32602823c231191b1e07152037059a462323ff86c2c85f902fe02fe80eb80f0603d801f081f8e07ed03f8a15600f9a8aaf02688d8346c340fe74b048217c09e2347f443b34aa850b213d0187e942f1c4f0ffe1ac381fc00eb4078103d703dfc0fc20fd76bed06a0535d26b6842f82e9c4d6c35926b5704014607018850e248714435a81ae80d680d8e68fd0ffe1a6f879082cca29dd586c853c4298918a9778061c8268b5bd82cca3ffc6bbc35c75aeba33b919de86794307032bc0cb2065c05a3a1ab40d42069a06ab852bd0c0415e60295014a015ce18760800869e4350232bc0cbc0cee032eaa7182cca18896b8e8cee433c219e5195e0cb6032e019b81a0e06ad03430355c33ee15e66b870599425f225f9096c41ca186c8602030002d1d18be84b65e0d0ffe07cba1001155e085f135b0d6482e0635ab171c21008668235af4277166882002225d083a04ee5e0304004477a13c468fe8439021d059a02c86849d1780a225d083a0495024b0525908148caf032c219690d0a0659065b01a200d6406ae2c9906895575248b823c237ed1bfc86b506b78363c0d8c0916446b84768200a28590b3485581ab72253c09500ee703be01e0031ac851c0517817b4287004cc46dba1b710d6a06b606fd82cbd0b30858e2b7726b66a3504d11ab522abc5f6cc1526ac8885f1ab1a1e880f7207bd4b770f9660a904004477a28590b32b50a44eb81470145e04f404f3067d060a8b5481aa3a251c094804a603b881de853a48edf425e260d5124e04950677251684e3c1d21a7fcd51115ee07a94b7704004200a16690c448a7f1a90218b80f5a07e007ef23cdd207e10280a2982e9c0bda15dd5232a2fb90b1c05b50af2899b914fc05c902e405011087c08860c1a81049097c8826025a810295908bbc66a3a84f507afb515935b0d4690f62d3f22c6c8438021c810e810ec5e8611de8622427b013e011ec07b253548d3b9548c0438021cb4f297db0c1516a088772077b25bb827704bc9a54b50282948a769a8021f812ddcd3f51d4e96ee0bc42a3e69f687e446b134e9427882e9c69dc8438021c810e810ec34ea1a782d3b135b4429469d85f0269d4162a43d425bb856f9637857ba5bb850b2d37915ee07e5481f8514c65921af144d381e3110ecce02696834bf135b05c0c2c548512027601131198e86644657819640d1a0691029f042946998ae3d0fcd0a1642cd240fc28a616134b268cb240b588f3f42f70283c2bba95d417dd08ef450b2188909ec07a803d92bfb962de236e587a0269c787c285910ec34ad43d401ec91e1e89a746dd26b60b81813b8214a874e09ea074803d481eb40f6207a4535b05c0c09dc162a450b210e00872043a043b01e21134e5f021ffc0eb642ac075087ff34718397238fd094296ee0eb807b007e3a6b6827e34728200a11e1142c8461023aa23b908da046e02360104909ac0916441781400270413c4b15451744774100508f08a164228811480ea08740458b8128408ea949e165f09562693073942ac072e856f346b87ff01f850ab03e7e080088ef59d20cf3068aa8866021a01cb1155e044a4663a19910cca8caf032c832d80d3c0691068b0cdb1149e05761cbf33ee19fe8bfb868948a1e02790bee5155e26bd022629ad999c4d0085f72b414127ead07d195e066e034681a500d3c06ad029f015682a6608ef42cca1211335604484d2aa249c092c0495022c0295867a088e64583033590cda8659032f032fc0d220d2e069b81ab066e805604af722d1d0c3005be5fe304004477a331c0cd404484473a239908b008ae020e0249c80a4100111de85100af32bf010d5a86ae46af232bc196c065e0335019680ce208e7447321070124eaffa155e044c535e89ad809f8cce2127c0a1f17dca2abc675826bd19fa09ad86670a5c6080099f7535e8b2110cdc841e269708ef4311215f015fc08f7047f03e3d155e33e20226224f815de3b3a0b328cc7433221995195e0659065b01a780d220d160b048c45d0a8c8a7742f0014a4168e8531200d0a56022c0239d29702afe155c33c64289013c80898a2825f7333b802262199545040cb6066b81cb01e8e0f8f17dca239d0aec0f8e445719ab824e81278127c2fb94200223bd4504044a4433021fc675633a54577abf98477a18890af80afe161f0c2dd12dc9af53a3423bd11fe048002408ce6d155c3399022628a083a7413c4672e893e05778e7f82cca1d39155e044c4663a19910cca8caf032c832d80d1a069e035681a441a2c0d56029f0cdb12c1215e60294018712b2629de58a804fc66c5071247132389d0d6a06b606b78363c2b760dfe0c6d859887ff8178009600548490884158232048483eeafac9827305482cca2a390a74853c42f01a2382bc854102a7814fb19649590984522abc65e88ade19a3acd2066b23357598107e587ff8ba2439a43ffc66940fd643d90cd3008988665465b0345849d68a5f667d093e1620076d87ff82bb999dccc9875f4ccf41d7c07e5039f01ec84d6cc7de093a049e028916438d20853a99810cc99993c1ea85f58893e48fd04004663a19910cca8caf032c832d8195c068d033f01a441a2c2fd3429e229dd0a5205310815331c661904004477a3ffc089c089e03aaa2bd81cfe893e0a6e84718200223bd1ffe0866039a2a5c50af20cc74332a397d195e0cb6052781a781a2c17030a790fff198322bd80f542fac535b31f6997b2afe40a2426b6611708ef431123ffc0af80afe03eea15e415ec0fae47672293c127c4fa257f226b62c6d04004477a28591ffc0fff194b21134089c089f047f8120009020e3e03a101d201d2e0ea703aaa3abc0eb4875c075f2cb201d3e85580a82053ec659215905843016086596851c0aa0885092c088bbe0587025580ea28a4f2b7315c54afe942d8b06859a995101131198e86644332a1999195e0659065b0197019ec0d26034f01a880d5a067e068b034380b3286224b818beb8168e8a5f053b225fc4b98098742612317d0a820bce02a6a19140c880c8e02e3225d828b414486534869e469fa32bc196c067d6113244e0c41170356d10fff034501a60c67c1669188c8ffe07ff8c97d0bf80bfa031a818d818dc0e77039e81d780f600fc70318818d00fe287ea47f3a9ad8626c07d542ac0c22d08f08a16424e024f833ee876c4337219c109e80caf032e030fd0d200d1f03892389d0a7c06b506b78363c0e2a0dfe0597a166120d00582048b21519161c0a4f1f6f0ffe07ff8c94d1cdc07ac07df81fb11f9ea6b6189b03e990ab0beda1ffc3244439103b981dee078243c329ad8626c0a164b818c54d0938093e1816a4628200223bd0b32859a431123ff81ffe321642188219810ce04340241024180e3c0e4e039501cc80e688739439f2a5c5198e86644657819641a4c069e0356819f84b980987462fa2ef80bc00b4742de8c8600e5c85580d9e816b10bac10a542850bce052f8a9e9900a1e840f7426b618fbac839845c237c4184884a093c30754337219c1195e065c0663819f40cf8044a4d0d225fc12be130a1ffc0fff18e422bdc0f5007de43f121f994d6c31f51845a1448b1b4c4c011de8a1642cd2188908988cc7433221999195e0659032e032b80cdc0cf6069301ab419cc067e0687025fc49d6a5cc02612261d0b7a0a5f04d30317d5d740bce1622297381bf68dfe42422c4d50d6a0d6f04eb81c040b5885d614ba057487d7c10010c44b16542e70c6485fdc044c4663a19910cca8caf032c832d8195c0cf6069301ab40cfc0691068b0c6715896b1a604bf893ad4b980987452f8317d14ec8bce0294815042f822a7a080088ef4311215f015fc05464294829b80814887f6201059a47ff03ffc62a68e6603aa01ea40fba87e158b907e5824e01274093c051218c501f940f6427462c5508ef43112c5f1630a84f8548d27464477a18890af8057d057f0c3500894887f6177059a47ff03ffc62de162a473301d500f5207dd43f0a3e7d0bac05d548cf0ffe07ff8393c0e9207aa43d721e950bac05d502ac103298a92393c1ccc26b61845a1274093c05120cfba51640cdc8caf066381a240d20044a4b1b2b65cd0d472417cfc100508f0b13e422881148121c074903aa03afd4d6cc516142c849c049f3016850b2c22d0938093e03a0213d05c8811d61ffc312d03f281ec81ecc07f2535b0c4bd6260c22e0800b105587e221fc104e102a2e069d1a142c89a648e90599584c2c3d05fdc044c4663a19910cca8caf032c832d81a4c069e033f034582e062fae0a63a2d1d09e004ec1886b1138477a18890af80afe151f0a1647ff8be7d0f5207dd57db8f9f8477a297c5f3e88f7047f0c40110fe8f0208ac26de0c448a5f18800317d179cbf1a11de862242be82bf82a7423bd0c448c5f424221235150c054d43222fc48477a28590c448fff024e01274093c093e02890c33509ea04f803d52afe509e80400450b22698499207a5586a0112910fe30d5434f21a81195e065e033e819742a2e130a2e06a91a198e86654657832d80d3c0d160b81a3e88477a28590c448fff184da15f00afa0afe03d481f751d9c84f404d3093241f3eb0bb443f814c184f4b0f8616e17031796b0af820021a790d408caf032f01a400cba23ff0a8d040042cca5c0c168e8a5f053b214a408149006432c232bc0cb20cee0693812f9170c1536195e401a52e2854e49a60cc7935b05c0c532458da1ffc07ae03f08b8e14d6c308b4289067dd0cdc8caf06638112910fe58da3920be826110694619ee543a0e9c072c61090a16428eafec87ff81f2560e68cee4677a32bc0cb20cf6033f03bb834ac07cd07cb0c1590938c1820f4207ba33ef3053434f234fd195e0cb6033e8337c19ee3056424e024f82a3e305b18310c1810f600fc733ef0ee6077b99f7982e22ab81f1e0f476071151b60b307ac07df99f783d201f200f68bfce5fdc543a12ac25fa0f48c012606e85560a8da3e3c1e8ec126142c849c051f0128441841d966070044c4663a19910ccc8caf032c81970195c0cf60687834980d4406ad0358819f81a1cbfa6093cc08a142cb011424e01278127c151f03e68c0b10f0c98d6427a076197db01e900f9007b4039683a781f1e0f47171e22ab833ee866e4338232bc0cb80cc7033e819f008949a1a44bfad9883a0301383a0213d05ffc11d60e4023580ecd2fee17df81131155c1a5603e683bb81f2c21ed03d2028596006851d03e42ff383e4028595fe68a3e0d5487ce836221b191b1c86b506b781ae80e2a0dfe038a016615f642cbe0e5a0e9e5c790622435681ac5238c23bd120e90d2147c72c208f08dfe46e7040042cca18895f5c0b4757e9228980a18097f12e60130918be895704bb825d8179c040a443f8ba1d0a642f21432285c6979b85998200216650c4494c752e50bb700b7c097f02052973010fe0c5f42a82bb7c191c145a142c851d051f1aa982242331d0cc88caf032c833d80cfc543a15de1d960980133a134c9196142c859a42d482698cfa431190c4086214324a4b882f0012b026243ff81ffe0fcf03f421cd40eac077e07ab01f7809dcbe2a0bc004b009891703020023ffc155e044c5245893ad198e86644332a32bc0cb20cb60657033d80cfc069904bf8130912ae040a429898cf850b23ffc5e68869e469f234fd0d40a6b6465781964196c065e02ab02ab8155e0cc70677019f41a8c0cc6033b035380d640cdf067b81ab80cba07d157b581e39134ebb9e080088ef423c228590c4488760224225fc134c05ed12e60317d5e7885ce17850bd28097889570205221f809088917027f0261d177c05f6438621ad41b1e06d606db824590a10bcc2080088ef42cca3ff8083a05c004b7a11050bd005d4428281834092c15e6191f0400425f225f9083a095720330b4749e7151682b92bfc850b23ffc134c2ee55e4504c1043b01300c99421d8095805e004bf233b919de8caf032c833d80cfc097f130d2f1b5df1040042cca323d0aa08b87041f8a6682ccabb9d10ec044c4663a19910cca8caf032c832d819ec067e033c025fc5e1424ce42e0147182cca16b80b60261a0ae257ba0c1a05060272230d9135e145a11de84be467725165306a8caf023c8589d08726956298ebb9e4920a9960663a25f9195e0cae5ddf1831195d2eb20c3b040048430599855724908242230d90a0a060d09fd851687ff8bb91155e1f261ffe26b6176c87c9821c010e4c69c1889190e06440aa1059945bf8171425f45c0c5daa248b02772525824e812780a2419f74a2c8590d0cdc8caf066381a240d202d970be025ecc0870112a0c042d1e0b348bef42fc22f1c17ac16b21afe86c0435a81ad80e180716350d0a1647ff81f790fcc84a110610ecf835a837ec2cb416650c44860d03070317d17fc2d1e4504053a4344a345d195e065c033701a780d5a0d570cfb888652c1215e60288a86e83068180062fcb9a1747c3ffc1f9ca4650fa508ef47ff819a80d200d360473a2a3d09181616080088ef421902198224cb1a561b42bb875f42bb839f42bb83f2c16650cc0069e0c4d84218200232b80d3c040a4b04a40f855702abc3e341001198e86654657832d8195c0cd70c52840a850b2b7751ade0e3612532b9250b1a05900830a14080bc806050c850cc7433221995195e0659065b034980d380691068b0b9704b74acde0b3285280547290dc0b5c227c42b8053c922c21635724c31191c5c071d17228639850b21404161c049242cb251b4366428590e3a25d8428481844be541b111b1c86b5035d01c040e2a07144a431af02d1f23580f8d059945af82d9c4bf41001142c859947ff03ffc0fe007f1039c81ce80eb40eb603c101eb81ebc0f7f03e001f840fc40fd703f601fa10fe4adf744eb813d013ce0ed643cea24f809a226b61705a10e40874040a5245832b90cb097d906578196419dc06880d28a5c0d652c10011ffe21f402262331d0cc88665465781964196c0cae065f8335c0d32040a4457812b411ce8415452b0ae696ed2267c5be28a1647ff021d8a6d4b7b4142cac8402692ca38200228590b328ffe14cb013480f20aca3424f0144833eea9924bec8102912ae25c74c75059a525ba16914ba41001142c859a47ff013444d6c2c8e16d4212700a320a3602508636d49162ca3476b2363d0d9086c946cb213c00d6a06b606b781ae80db00708038901b700e302ce61681a3e9d087004390205232b9195e0cc706770225d087c1a514b818b1e9411aad2e02da826790bdc2eba08008ffe16caa1274093c05120cfbab21128b2066e4bec832bc0814868903480b65c7cbc255c26145c0c0a528f8249162ca35661a35bc1c0c0e2716b621c550e3086b5035d0373c1b2c0400423c228590b328ffe0d28a5c0c09dc2d6d0b13a10e434ba840a4493032b90cb089164657819640a020cee0344028fd097c8a0f0b350b4f43cec8fa12484100111de8ffe167303e9d5a0684390d2ea1029124c0cae432c21969195e0659065b0331c19dc0685034801a100d100d1e03570225d33ec043e0493812545a969486188c86050e602974850b21665188c8ffe02e703e5d5a58063942810b4b85a788a0f03cea13b1652c12d85a3c2859531c8a3f46e7a1ba11bac86b5035b01ae81b6e15bb0380026790aa21662096804ee097d0a1642cca16690c448ffe0643014240b1c0bde062fab4590a500b4742de816b10b6c0c3f460b818480f3a84ec025b09ce850b2188914ec8a5e1683a1ad41b9e0dfb051fa165913ee058202a2a13b818ec145a14fe0dde0378829f82aac10010b328ffe02262331d0cc88665465781964196c0cae033a81a34197e06910352819e0081499f61668a52940b9c097e425ea3e5d09d8096f42948171453b410011ffc299612482331d0cc88caf032c832b80cea0cbf03488102908722cd142e703e5d47d08529053b213b11dac31191ffc062143102b3240c72861014ba2cc787ff018140fb48a56045b812b420ac1ba4142c8ffe07cbab1c12e06054a165a828fd0a0410614493013b834ba87d208008a1642cca3ff8141e079d4276058a90872040a465721961195e0659067701a20097c84b62c8d040047ff01e414a80887602262331d0cc88665465781964196c0cae067b019f80cf0040a44bf8255c4b948a1e09850ffe056f0694515ec05790b8183b590fb4893e16349637824e867dd34ba066e466f232bc0cb20cc70663011054b8c636d1b1e86c946cb21ad41ade06ba0389038180e30948614fe044503648379c1bfc0e2e02acac578200223bd0d128d16468ba922d195e0cb6032e01444195c06650336023995814840a4493810e54b8c11e1142cac50188d0ffe07ff8548c58901fa20b308b2f51bba14200a12406e0a788a77452fa4a5850b23ffc0cac06541fad0478462322bfc0b00165a1ffe0aef1fad06894345232bc0cb210064348810e40a52151a0800ac2a45cf058250d40a6b6432f013400cba25130205214a429d410010b32853c453ba14a449d4840a45c3832b90cb48caf065b01aa80d5c15e60c390caf032e019780d3c06ad068b81ab02c120b474af3029dd170e187244b829da14be053049d5225b52508a778200223bd0d128d17465781970195c066e0336010290908845511cf0484422a840a8200214f1468e8ffe11de890703b1224f921a421fc0a60288d52e3042e1d8f0401423c2285911be29bc14f121410145c0a0f028402459122e2be04214011d911dc846d52d7040042cca1669576a8521029102d180e520e9603d001ee00f780807020301ed51ece879545570134409d8291b534601f110c42a4b745bb016e00bea899604c7898750f12849d050f867dd10ec09560803219c1195e065c033e819f0853416650b34ab9607c781cb00e9c077607a381f300f9407c6427702ab809a226b614cb05f642116a6be03e721885496e8b7602d6816e0168e85f542e00265828e2098f1e2d04004477a2abc56a0880f022702278113e08ff0240012041d5c0eb7074fa1d1909a204ec15b083af9174e2b7e42570180821a813720b32859a43112ada80b5885bd05a3a1a791a7c8d3f465781964196c0681034201ab809ca860d062fa18014bc4aa840e8884fc04ab0a91909b4897f4340a32bc67b416690c428620525ba17f816ec0c1702dc013950bea8d0744cb032bc131e068103a2213f04dbc10010b32aa3715a1a251c0948072103b883bbd1dbe84d102760a65825e4aba14d7c0599426881740174c2b1b159b8acc00fa807a5135b0b478200223bd0b3284320433039d82a48a5c611de859943112ac0c168e8d3e535b2196413de047e0315090d11e4e8669034201aa40a240c1e027221395096a233e0b32859a431121764176c0fde4310a1881496e8c2614ba02dd80b7007d842faa293c132c098f078f221d809f8095602622a5b8547416650b34862242fd02fdc0c58079e47f32a65809d80621525ba2dd80b7005f544cb0263c0f2284fc04ab051c5136c84b50340a97f9195e066e33ef040043112ab810c580e7603ea21e7909a2a9d2552c8c2f154c8ab540fa407a50797a134409d8162a443b21d38477a16690c44a925427b013e01eae0c4e0793a134409d82abd42d6814a00b588bd602faa2ef8095c060204bf216d119de86590d43040042cca16691ffe2aa202d6216f417ac0b4742faa1a790d408bbe06578197819dc0690069b01974097c897e425a8901d08148adf021c81051186ca91d178e05f542f302658268e898f4657812a8a2a423bd0904296c0e5d04004477a1665550e84320433010d00e6c047d039721cf952e2a4b74663a16b54964100109a22a56135b0a9dc54dc85ad125b891d11e7ea9960bec813b0097c897e425a9083820021f491e6ea9960bec813b0097c897e425a907182cca1669168ea9cb42de81885496ea97405bb016e00bea899604c78a95d54848a5f024e89241491623e8453b213b0149e1e622b2a3c5e11de859a4311213d809f0243443d9214480c42a4b745bb016e00bea899604c783c3d10ec09560261249344bf423bd0b328fff135b01211168e866e452f832bc0d120d2f319f08ef42cd218890af8057d057f01cc40ef40fbe07e3023f80c520f9f43cca134409d82a1003f2a1885496e8c0e05bb016e01f5c85f5452782658131e078c443b025580a8c86904348a32bc0cb2069e067785c0c4bf416650b348ffe05d38a7b1195e06680683834980d3c06a614faa2cd80b5a052805e7816b10a9a8bd60298017d5200c8bbe04af0151512fc90d20d23059949a3a2d1d0b8405c105c301539139c887f119f0400467701a400d4804be44bf25294096a04b60a3513bb8200a11e1142c8a3f54df22f584b2e0916448f0140408ea88ee42600211808dc04ba132f0400420481c840f0aa68b0268813c49cec166548e88f3f4276013444d6c299614b90b478200a111408eca9ac0423843082faa4ce02674100508f0844514da811110824892f5359040142110109423b4166914fe05ac42f2a2e5c098a43464d4e10060b348a7f02dc030380bea870d470f21ad80d7006fc06ff816202cb429fc0d880df706fd81c4808ea85964310a15902c445165088060d6298e849e043b09b65088014d92f670a1654c2828fd0dd08dd6435b01ae82b7607000b2d0478450b231190c820a0602cb241ac48b428590bd8050914baa17d5267028fe13f626de0c428c7e147f286d142d059a47031aac825b04be82252289c224c281851fc33fd0cbc1a4a5288a44608ba104a09a204f102252331d0cca8caf065b034980d38069e033c0345812fc84be425a028590b328fff14a3029d90a500b47425b02e18135c074642a82283c08dc0589058b232184bb08d6f037081b99126c166514be41ca080088ef4407010c810cc0434039b039d808f4047d03962134410be044a4663a199145048caf032c82b7c524e86910537090dd13e432bc1a4c069c034f096e85a3c34980d3896e6080085995488a14840a44080702030a46c7b3c4019269a29da09a2085f053b21a251a2c8caf065b019b80cca19f744310401423c216650b348c465426a10e00872043a043b0a13c513407ca03e6013c4516684280a8aa10a8195c865a465ba197534ba8caf065b019700cbc0926034b034bc0d5406ae034a81a802bcc055a078b292691ade0d6e0363038180e0c0710023b223b908da04124230020d80834045d045f824591b1e86b5036c0a33c168e85bd02d622f1c0b7884ca463f060987ff816b40c04061d4573a14a80802847842cd2188949348d6f06b701b181c0c04764477216b108da045405eb010490ac2845d05830245918be8c864ceb040042cca134409e21835135b05f6412fc84be4205220f812dc04b505a3a62710b328622428a867dd0cdc8caf03550422d0bf40bf6186d288b424e867dd111e1a5d4337233790a600caf032c81a241a4e069d053b215092dcc10010b328622543e21768176c04d1042f8225d2fb20cc74205232bc0a600d26153d085f0268a86682cca3ff8168e8d3e432c8349c0d3a0d4e02a722a794b72858a179f0adf2bdd05ec028484ce8477a16650a9c8a9e424a240b8200223bd0b328ffe0be48225d491617d902422331d08148caf0298019801a4c06a6053b215080a9c8a9e424a01628300a108610fe044034bb04005397a134409e22815424f014540a1a19f743372337919be8671465781964196c065e0663833b80d1206900697834d80d4806aa0359019681a7e0d5e0a8a825f9097c844a4d0d2105050488a76429e22b7c152e245e294b0599431123ffc0f9807ca09d9252950b880b8602a601871186c8c8f0573a2ffc62fc10014f2e27b603e509f39087c087f02200a0242a2a040a53f9a5fe8200a23bd195c865a4657832d8198e0672066f811314c7884844214035bc1adc06c6023b223b908da04124230057487c7416651ffe0a7f0413010b04d6c24904a2c8331d0cca897e425f232bc196c04aa04af019b80d5a069906ab02d1d4c7895e6025b017101ade13a7030e230d90dd807061334a2b9d0bfc0bc7055b814b42de410010b328ffe07ff89bd8112ca6d90a8a8331d0cc88665535b060d4195e0659065b025f9097c86ad034881a940d320d560af3270d8200223bd0b32862247ff8217c4d6c249052458331d0cc8a3e84657819640bb20bb60312832b81a4c069c0348834dc151e8a8e4527814a40b0a840a423c821fc0a6096e608008599431123ff80bf40bf605fb83158166e059e03120313c0f98885f12482922c198e86644332a32bc0cb20cb60657019a00cea0cf60683834980d4c0ccf033f01a080d220d370352819e01aac097f05e7812f9186e8c36456f814380a20275402f109d940814887f4eb704004477a3ffc0804052904b7a152509ca8585423c88cf8200223bd0814853004dba902908f2117209820987530ea21fc0a600a7642a08a9e828a8144833ee9995186d0a76454b890dd13cc1001093c0a1f0cfba19b919be86704657832d80cb80cc7033e81a240cb4067c134f825fc08949a1a4261298e908280a5f14ed0fff07e701fa409a2040042cca3ff81ffe04f1136e89bbc4dec1515135b01129306a0cc743322199512fc84be465781964196c066e035681a440d4a0d16034c8355833ee15e611f409c0d2764895e020a017100c388c364573a2ffc0ab889320800859947ff81029293884b505b3016c816ce18a4430ea1525160e2b9e195c865a4657832d8198e0cdf0cfb8896820023ffc10fe0440137001029195c865a4657832d8198e0cdf0cfb8924110be1f26085814590256897e936ca11004d98842c29b326d04cfba19b919be8caf065b0331c0cb41515089508964a63a331d266e5456080088ef443f8110008148cae432d232bc196c067d066f833dc0908897f4adf26b34d7116094350258d10cbc065d4d3f0fff05d387c98b1a210e408745ec248ca268c134489a284d16268d135489aa9155c9aa2174e1f1a174e3d1e174e9a7208ec882e08eb0a16525fa28b80a121dee42f82675820022158085a102a0f9807ca0a96213440d3c8d3f4350232bc196c065e06638337c0cba19f70a8aa49085d38f8f85d38f6785d3877685d3872c85d3874e8200216650a4205220523262f8200216650a420522052301e2509a0262b424e867dd19bc8659069381a752dcc31191b1e8d96435a81ae80e1807184cab059a42d622ebd0e0286b50e11040142cd231191adc0e060707810490b5884b9029a82f58133c85cd46dba1b710c2a06b5035b01c300e2c16060beb059943112331d0cc88665465781964196c069e035681a841aac0b474b04812c40c0405b4531f0c36842b014c00a501609481b060d05df8c5f836481b41310c16650cdc8cdf4338232bc196c065c033e834fc0cf8252e168f0546454721608177c95b2112c8cc74332232bc0cb20d26034e01ab40d22256d4b7308ef423c210f8088097ba0800859952ff214800e5407a103df03e180f1484d0043b011312c680cc7433221995195e0659065b032b819ec067e033c0102912fe252d12e50b47858b817b40ab0141f48ed040042cca3ff84b68859d02cf02cf84bcc0724078781e411dbc0f1652dd83c5d4b3697ae0908a597048b8916826881740089896341245a3e882002134010ec044c4663a1995195e0cb60657034980d38067812e309728205411e1142c8c464364837f81c5c0596431ca2c3c249c420a0880058a0aa109fe02f0898782cca531d12ae05c0097904004477a3ff810cc0434039101ce508fa072c52dd01cb90ab08d6214be062247ff81539153c8646162d04004477a16654b38880e02190219810ce0434039b039d80e48844942680331d0cc88caf032c81a780cfc069105a3a17802794261a4868964e0872043a020521344becc28590a10046c02c689378200216651ffc2566429081488148c07bc07bfa1f040f1284d0043b01131198e86644332a32bc0cb20cb60337033d81a4c06ad033f01a441a2c097f12ba2173814ec3d9e11dea46503daa95b4090884fe04ab04c28220105386ff01c380b2c85f542c4817982a6c10010b32862252a8a1764176c0bb7078f2134010ec044c4663a1991195e06590657019f80d22040a44c321050547495014a5684004268021d808988cc74332232bc0cb20cae067b019f80814897f04ab813f0261410010b328ffe03f801e4109a0087611a781131168e8cc74332232bc0cb20cae067b019f80814897f02f0012c04c341e4409a2248b11a7894881e2ca1d30b1b28fa022645c0c78b41669188c86204310a30980c221f100b590c464310215a80c22144a0b2d046c02c68ad7820023ff849d485d10537858250d3c8d3f4350232bc196c065e066381a400d480d1e032e81029087204495279067d927a415d87c7423bd195c865a4657832d80cd40cdf09e288e7921b8178854742a5d24bc31190e1c0e2e05f7a17e10bd8581a4966166608008599520382d1d0a50053c4344a1a291a2c8d175245a32bc0cb20cb6032e01450195c069103328355c0c3a840a42d8810e525d417b40ab02fbe131e89960beb059947ff83f380fd22d1e08722a3a188c85ed02ac06bc00b308bef43872520d1ade063e2a310a16462321339482028fe0a0a12120892a43c151d063e0c73059a47030389c358816b209a008760b1a01131168e8cc7433221780195e0659067b019f812fe8f06493e285a0b3285280537014c1250414c1203c901c5a3c37f8165e85984826214211bbc10e034ba892648b1059945a3a1a79195e0690121ba47c82c2048d910ca113108725f26147e85020c730689468b232bc196c066e033288864089888974a0e010e8d2ac1ad40d68104a1ffe05780ed10ffe066381a400d48044942f123fe82f68156055343ffc1faca4650fad0c8f18bf0599431121100125c858a054b090dc151c85d918bf05ac42ac150482ac017b429f62fbe1ffe077e499b215603bc416650c448fff02ec818940b0a1516142c86da037481c3820c285e40281013250bea8996147f059a43892389d0d6a0d6f038081c380b588bd60beb04004477a3ffc09088585466fa1574196c041529730a97029f2299d0d1c86590d1106224547231dc2a3423bd142c862247ff03ffc09ea04f604f7027bc1c9e074903b883b980f4007a103d401ea91eae07ac03d723d7c0f6008f6023f031380c54065611b501d89094223a742ab015600f4a8f474268a3f182811f0b821c814a40892906314ed0b8608430fff034e224b858b1362820021a790d408caf032f01a240cba053c4294840a854b8a8e82cca3ff81ffe0b36052f829d90d1486590348834dc0d4a058544992222027708c1547ba234f112da582415be238a4332219952cd08659065b014a40d220678053b225f914be4eca0b328fff0298021fc112e8cc7433328a09195e065c0330019a01a0e0d26034e01a781a1c0b160b04814590aa08a76430c814a0168e8b860210a1390234421d84c3c19d4443a90064332219950a520659065b029d90d220678052f84ec812de12f60b32a3ac11a785c0c45dea25714ef0530043f829dd112e94bf2e0710a511c022bbd1d048e58472ea34f11aaa25b826883d1d09e28e6a15be230c1e9d064c20370aaf11c888d603d2c8c610800938b020e829dd269e12fa4444238c112da89e10a608d3e15be141002262887508720caf066701a040d0a045c028b218684dbc28590f6484f4057b08db80f4a8aae0268813b9182c4209163e4da20a520bbe0a9305984597a4131126c0b1f210514fb0d7086bc50bac40ca11be231703d2a156009e0236345578f47885288d040f64a0c211ac869c029f61ae1081921758a79c2b782a0814fb2bbd0bd72a790689468b232bc196c10064332938c820021a790d408caf032f0331c0cba4e360bc4151608008cd7068b02399107e29de170e299e142c859a4268817b4464815040a7d82fbd17dc85ce02da8531c2c4e8f4742d623c3d087205c902e4017902cd014b6444ba1ad4087c0dfb058b852490a322cbe08008ade07a3a2e9c2c4e8439118c259a027160897453ba107110a44f9020041528155c22fb4268a30887ff81a080d220d37035288a1c0b0a1526165e859842c681630a33c13c0460a85721e8f0ffe07ff86929195e221d4333219701a1c0d6703280516912503d3909e00a1644d308a480f649a64106108bb144a608af11cf04d10b818888829e48a70453a88c707a3a8ad545c88caf02689a4a8200210051ffe069c0803220dc10fe0466041f83c9d162c0614115c018810e248e264713a1ad40d6c0d6f035a036fc0dc806ed037c81c041bde06e90209228590b3493654507853410b7a0a3f426aa26f809bc05ac429b0295c0adc85900ad105ce053ba13451114100109a222220d25232bc200ca2ac441f8173853bc10011ffe0d26034e0401910fe0466041f83c9d162c061402a8218810bcc1a531c4f225311cd0a1644f383c9d09a21a4a46578341c200c8466025a89c791298239944ea239e188c8dfb038602cbd0b308bef464b01634a33c16651ffc05e242d8816c84db4331d0cca8caf065b01a781a2c896e1ffe0691069b816142a341344174e222214ef040042cca22bc44ac8caf03408895110fe040a432c219750cb2065e033481a100d40226311300b478301012b84db421d82f1411a90c1c04b609c9144220f905420a9d05994b04829dd0a788a5f23151006443f81344a73419a919ae8caf065b0199409a2887609aa273e0bc41526162c4d9609a2890614be2d1e0cd4866c4657819700d3c0d170b04853c91152331d0cca8caf065b034980d380cd70278010010b328fff04732239d08b01006441f821fc162c055049b2a2cd80b7c527208988897421c821fc200c8caf0335013c0a7041a251a2c8caf065b0199408988897421c821fc803469e8477c1131112e843a0220100684732484868bc10050b3485200523814900a4a0526039503a5c0e9a077403d081ee81eec07be07c3010340b4c1a6f10f7a275c09a221ed03da2724043e88439021d0874d2f605c0e089896340663a19952e06585a43d621ec455787b4903807b482cca1304439e85ce03da22abc09a204f010e9811312c6806644332a59a10cb20cb6029481a440cf00d1604bf212f914ec85c527650438021c810e82f605f02188c87b445578850042a421c603db2156028ae51ea142ca19944fb828b80a0209de10dd286ed0d6a06f903088ad6838921748477a11e1188c8639438aa1c590e3086b5035b01ae81bf60d9f06cb01659122c85820493086900908866e46578331d07fc10e808ac048d4673219640cc80cd60224a11c1087c08c7126f0478450b2311914fe217310be028fd430686b506fb837ec0e2405964310216210c9406394a33a1c59093006b6037d0ad7823c22859188c8d8f038a824590a1418e6188c8dcf4374a1ad41ade07150713818e50c221882142c8c46448b885790d6a071510ab018e5147e86e946eb235bc0d740e270380018810b2c8612058701e5909da840a1bf6071202cb21881161c21024276818503cb431190df2071508520639850b231190c60050202f2085080f6ca0ed1079a18851c4c8e27435b035bc2b768508210505580a7d85f8823c2311941ac20ea42428245c423e104c46b78389c0c4286204324884b90bc820ed02fc2514c3db42859188c8639438aa1ad41b9e0dfb051fa1661161c2122058b87b6850b2840909da4ea211de8c4642ac016400f6ca0f3107d818810c920639438aa1ad41bdc061403cb213b442048566422a0134441fc8cc74332a32bc196c066e066b8121108ca11c21ede85700cd58134408988897421c9a1a850b231190e248e27435a835bc0e2a06e9211b05e41076818850c848e26435b071a82ff018143db43dbe08f09150450b231191b1e8d96435a81ae80d7806d2036c0373c0e180712038c028fd0c42862043260581903ac11e1142c85010281027fc4188859002c6824591b1e86b50361037b81c3e07120231018850acc305a08f090f222a10401450b2166914fe0445028c828d80a3a093f0250081bd0a40072a072b83a5c0e9a077403d083d180f740f7603df03e18081a05a60c6da363d0d908d96435a81ad80d7406bc036901b600e180712038e01c6008781a6f03da23119155e207a42e70134409e01bcc03c5282350bc8109840ff08ef4265212a812fc8cee433c25165306a8caf065b011e4088006650a0e1a55862322f7c0bc806394308864d8623218850c40a0704fcc031190bea8648031ca1818fb5472443c5423bd0b348622453f8806115ee057c02be815f815fc0e6603aa01de80f5207b807df03f1831b68d8f4364a1b290d6a0d6f035c0375c0e1806f5070301bc014fc07f5501b215e40b280591059303e3d156c0fae43fc23fbd155e0fee452781ff80fec8ffb07fd01ff01fee0ff603fd01fe40fe8852c42eb016e42fc480c40f18a02a42ab02abcd4f480b50baa1cb042c91dd782cd216b10bac7f020b32859a4268021d808988cc74332232bc0cb2069e034882a3d177c05e005a3a16f40b5885d63ebd0401423c216693b44855602ac016500b240b270fe722f980bac05d502d621c050e048e06435a81ad81ade06bc036c0375c1bdc06ee037d01b243fe28431021a821b81c7c0e460727839581cde073c0396a1324e8bc11e1188c9fda0f87a7d943fb69f670c6da16040e640ea7077b01ee409a21f3e07d7a7f7d0c3c7aca08028a7f0567257bc2b2c1f20eecc11e1188c84f504fb039380e90077203d101e910f5a07b10ef71e0b8f24079753d949fb90fde07efc3f861fc0472701d200ee47bfe08620e3e07231fae8fda059a839903a9c1dec7eba089a071e07431fae82cd239580e9807a203dc8636d0d928d6f0703016b1178e7c720802847842cd231193dfe04d10fc6a10d410dc04890e7d87e5c0b588701470321ad41ade06d80389038b80992862042f21e81862322f1c0bea84c9436c21b650d6a06b6038a83898f89c11e10b348c464fb1816b10e028702470321ad40d6c0d6f03610375c1bdc071206c381bb80df406c90310a18813e1e9f650fb38636d0b020401453f87cf81f5e8c0f0f87220580a5c04620acd0a7f0222810f0d6f410053e0611e20e9207a831b70bc70faea7d6d0e9207a80f8e18db83e807c70f87c11e1188c9f3042c081f9009e01f5142ff030383db23ebe0b348a7f0222818850e248e26435a81ad80dda06f9035e81b641bde1f3e07d7a159516ee0a57021e04ca82b806a11118e1eb2456ba185014bc053643cd27ad1106e0465068b26974a22431193e3818db427801d743e3e06214389238991c4e86b5035b035bc0e2a071a038701908f86417f8181c1ed93e150c4646c7a36590d6a06ba038601c480e3005f54310a18810c9006040c7307d035210536030a1f0882faa17b031cc3ebc0ea4636e08f08c464c6da23780b022b5e08a408a70207014d856bc11e10b348c46427a827d80e5007ad03d881e993dc405ac4380a1c090d6a06b6035e01b480db00712036a01b700c429b960c4106644cd5a196408740b070348854985e387b310d6c0e260310a17f8181c0f4f44ef015c008b208e74335233590cd88caf032c81970195c069406970345cf6241af40db277ba3d8684f5072701d200ee407a23c1b1eba08011eae439903a9c1dec07a803dc81f800fc81c910f1b0570052787ad10ab405300ccf056082b80293c29d4100515ac856c442785368200a11e13d4a0620438921ad41b1e06f90f191e1682cd231193d2605ac4e8b01c051c0c86b506b781c300e2406c90717017d50c428648031ca1814f39431193d0086b5038a87a0c0c428e264713a1ad81ade071a038707a15178c7a06188c86423c930c4643020184431cc1669188c870c0389018850b700c0e0302017d50c900639438c21ae81b2c1e690c6da10c41c7c0e460727839580e4a9e620e61044d038f03a180e92074c03a2a1d4909a0087604ef013f00ae06fee0b348c4643d201f203bb28d8f4364a36590d6a0d6f035d01c300e240e06038c018850c4085ac42dc0181039f817d60b348c4642d2078283c261e3403e4077651b1e8d96435a81ae80e180712038c018850c4085ca03080785c2fac78ac3b928431071f039181c9e0e56073781cf0e8bc11e10b348c46453f8160418cc0c26031021c491c4c8e27435a81ad81ade06f9070b01c380bca05f545cb0ad6831e86398c6da1148114e15b209ea0e4e03a401dc80f4407a443d681ec439221e2208f08c464edc877a113ec072803a503098080286204389238990d6a06b6035a035fc1b6e0e0e035e81b643bdc85f00ef90769820941005088a0816022204ce8200a29fc088a04c944c7a106421e4100508f09dc9421a821b8184c06204389238990d6a06b6038a838dc0db21dbe09930e9e039698db82cd2363d0d908d96435a81ad80d74070c038901c700e3006204edf017282fac77190d6a071235890401423c2363c0df218db42290229c184c15b2188c85f002f2018e50c20193608f08c4642c08399c184c0620438921ad41afe0db7037c838380b34844505eb076980888099e42e60ad68200a12e4133c884e0b9b0401423c2166935ba8aaf057706d9c38861d344437075a03afc85a40e5b2763d2d1e8dff435c03878d38c10050b3484450e58272fd081c070c438721ad41ade0d7f06db8389c0888062045eb02e5c4cf410050b348a7f02228723d38ca9c860b5da2f1c2d1e070d4387272c10d6c0d6f040b81af40db20e27021e0132916ec18860802847842cd2311914fe044502eb017540b58907c0380a1c091c0c968f035a81ad81ade06bc036901b601b8c070c036001b500db806e50364836b81c5c18db42602114408a408a6040b81038087804440e9d82fb9099485ec04b3a18e50c0c138a188c8bdf02f2026790c7284ba430914d08200a11e10b349ce34218810d409120e3e07230393c1cac0e6f039e074610b9c05d602ea816b109a204f00380a1c09392006b5035b01c950db006dc38391d0c0e48872582cd2311914fe05ac4380a1ad40e14071202f2a18f4310c1669188c9cf10e7d85aec17de85f842d6217900e028e06435a835bc0e240e2e03102192031cc16690e18870d435a81ad80e0206d902d6226390b741326188c9cbf438621c350e1c86b5035b035bc0e2a06d90713813250c4085e43981059a4e52216900baa1cb64e6b25a3d1bfc8dff46b781ae01c4e0e1e36dd04014623229fc088a1cb0440b872fd0e18870d438721ad40d6c0d6f038a81af40db20e27021e018850c4084c9431e8184031cc1669188c8bef42fc217a40b9405e4031026ad031cc72c5188c8a7f0633043e4b47c72ac31b68d8f435a81c300e246a560802847842290229c394a1ac717df1acd0b35059a4e340723d0bac05ac483e038192d1e0d6f03648636d089a071e074301d240e98075803ae81d1509a204f037991c6542d6872182d1e1a8f0c6da1c780e8a84d038ff059a46ff237fd1ade06b8071383878d71c1665351e18db422683a180e92074c03ac01d740ea087454d6da21d83564044c4b1a01d490cca8b4742b80293c196c0a5f31db1c5e0e32a6eb4df0c16690b58907c0380a5a3c0d6a070c35b7040142cd229fc088a05ce02eb016b120f807014381238192d1e06b5035b035bc0d7806d8036e01b2431b6844d038f01d24102e04d10278010f0e0e411e10b348c46453f8111409ea04fa04fb039380e50074803a501dc80f4407ad03d88319c0f4c9c1542e7017580baa05ac4268813c037980701438121e210d6a06b6035e01b600db81c1c421c010f1089888262cd1098e4264a12a817be097e4267210f8c1ac166936d81bfa05f7a1c310e1a870e4d5901ad40d6c0d6f07a7a1c040db20e2702b8016b10c4285b805bb0263c13bc07884268021d809f81a610899040142cd21798375086b5035a035fc1b6e06e4037681be40e0205ac42d686f7c132e9509421282058139e0794427686f840f1084d037990a7f02229bd38200a29fc088a04b40de4a205809700794427681344379807884b5da2f1c0e1a86b6035e81b640878132610ec14c74b1a17038200210050b328412429b02098375a07884268021d8089896340663a2d1d195e0a5f0657019801a4c040a443f810850aa088c70233016240f2886140add16bb45e3825980e1a93bc131f059a453f81af00da406d8038501c300e2405f84310a18810b7005ac42f2a1c090d6c06d4036e0185008028a7f022281e5109da1b8104cba5435087c0816021e0263909a204aa044ba60d4198e897e465781a78b81c100514fe0445025a012e9102c1b70421e0303c131c84d107a7a12a80ae014844d4221194a2cc1005102c512617de85ca0c410c2603102389d1ade070e34e3054a0d7805a3c36c085d50d639ae1826504c08200a11e10b348c464d87217380bac05ac4380a1c091c0c86b5035b035bc0d7806d80379038b8363a04d1027806cf436569b3b421a821b81c7c0e46072b039bc0e78058e0a63818e534b21c960862071e2a090401423c26cad086a04360437021bc1c7c0e46072b039bc0e7805544a6382f7c09921c9608028a7f022285411089a0e8603a481d300eb0075d040b8531c2c4e843c362304f5072701d200ee407a203d681ec409a204f00a638589d08700439021d05ec0bd0c311936068c670a79a29fc0e1a9ab2035b01bf00b100b170b2b059a4623229fc35e2870c4386a1c39356406b5035b035bc0e020715037e0389c0b588621430214e98d618c4682cd237ed1bfc8dff435a835bc0d70070107138387835c205ac42eb018850b7017e20baa05ea17df1a8f31b7096709951a5603e41aa982cd2311917de85f84d68818850c4085b8031e81920a76c1c490d6a0701038a9a7685cb017280c408712435a81be42b6c1c391ade0e270613062082fc26af529b0863d0380a6acc310c1669188c8bef42fc22f5c29e285b8031ca18850e2a86b50e25059a438621c390d6a0d6f03808389c0b588c0e0c43072d03d21aa4853f837dc1bf66a7e1d3c6a7a17de85f842dc017282d6416202cac636d1b1e86c9435a835bc0e180712070305718188c8bef4310a18810c90560e0ea0636e1b1e86c946cb21ad41ade06ba0386038180e300bef4d3b05f88477a134409e008e643352335d195e0cb603370199408988897421d0110024241669188c85ec05eb0535031cc2f585f7c1344d3142bb83e2c2bb87f3c3ff8d26c16650c448ffe02a322a39160c05d902d905e283d9215e47a746940d2b4199133568659067319c38200223bd0872043a202905e4099306b4435a8d76857707ce8200252f4477c35bc0e1c2fbe1ffc3e5e1ffc0aaf0d2602bb83f94691515dc1eca1ffc0fff0342835980ca04f2633f219f8449f06901149e67f2347c8aee0f0b1a3c45770fde8200223bd0b329a2242270227808a00eb7075f211c50af2066a466b219b10ea28caf032c819700d3c0d2e068b815810a78853a45af02dfc5a3c686108700439021d021d82f60686e2b28121233f45f36080097d92f83040042cca11312c680cc7433221995195e0659065b032b80d1a0cbf0348834580a78853a45bf867e8168e85ae02d802a390a7c853002052105508b00aee02bb07dc85770fe6842f02bb83b6c58b0477c16652b56188a0b348c4642d502d580bb005dc02ee8177818de0638073701ce01d5e0759077f01eb00f7a0fbf03f701694169e06320838241f00e18870d4387238790d6a06b606b781ae01afe0d8f06d3836dc0d7a0da6036c837380df806c603750636c32868ade0cc106701328a65ea08740b070457048d850b21344333a8a2e0cae8666815de076a449f015d80fb299af423c229fc090a093602c40b2e823c22459122e19724200223bd198e86654657832d8195c066e066b8121111cc88e742320116020542859147e9996457781da909e40aee1fbf199432f5145b0cdd0478450b224f80aec07d94cc4024590a020f1f422c821d8326a239e08f08a7f02428162032742cba115c239e142c89d70517814683288195d0268865e415de1daa142c893e0cb801e7113ce0fdf4a0801131155e3e5a11de84784ca582459122e195a0c9a82cb911cc88e74232812110aec0b1703eca3e591f4c8458055797c9821c021d809923c7e080088ef423c21240161c04c903eca3c7d10ec193504732239d08ca0466022c1014823c229fc090a058d0597215d82c4421787cb4217c7cb428590b308b2f42c10162431d8079c4c98a28bcc9cc126826741005099884ce421304ba866ba32d80cca14d3089104784c79064300ed4893e027681634122c9371448b8124009220b0e0282013240fb28f1f4268021d832388aae31dd08ef42262331d0cca8caf065b019b819ce0cd7024221194125c88e64238211000abc51de08f08a16453f863f5090a0936024c81621147e8475423081180140e951204b384c88200a11e1088a0916448f823b908ea8846058b812e80888133608f084280217044fc3b542c5c7d34345829d411e1142c8a0f026726365093409d704f382798122c8fdf43b521344161c042e03eca5734ae7411e12fcc285a08f09371424d0b2f850b21d8509424cda1ffe18cc42ac05f343e4c29d914ee8a4f0ae90a16462323ffc306018b1432b028dc0ca20ca6032a02f9c0fd40f5603ef01e390fa28fd6431ca13c42a5807154bd981ad4306a06d804bf212a8265410012f9a17cf43da05f6408148837043f860d40f9a0fff0c4d07c9823208e68200216652a58097e425f2527127f4083e05b3184982990b47850b216650f9007a4074f01cb41ddc18380c1b060bd0f9c84ec025a812f1097c85b005a3a16f816fe0b7e0c41224f830f884f40ecb08ef4be48225d09088cc7446714dc8200a23bd142c8fff024e01274127c050d024221d950cdc8cde4657819640d2c0d2f033081a101a4e069d0210a13910aa08a9e44638136409b00589058b21508150e05750643015881f1c985202cb2519d0a10108246b7835b8c26410051bf68dfe435a835bc0d6806c602092118023ac23bd2f92089742422331d0cca8caf065b0339c0d5006ad06ab05798186c8c1f45070162849742bb80f9c84f12b2306784a2ca32d8093a53462b24225e2f9a3e5a08008fff0be685f3d2fb2040a443f81ed00f928478450b231191e2c8f2e49d381f390f9007a4074f01cb41ddc09e70bf2a173809dc18040c0321c491c4e86b506b78363c0e2a0e370374828fd0a020502048b218e5163e5f2e0c281882170c2f3e11de8478450b216690938093f0250812802f92089743b2a24590908866542320363d0d928cb6035a835bc19ae07120703011c10c408621422c8309c1f1c8c0e0b59093f2d7908ef4bef85164090897c94289108b824e8225d0cca8cb6033c013b8845c23bd195c865a4657832d8198e0cdf0242212740880225e1ffe151b0fa31703027717c08309017b0326c10010cdc8cdf4657832d8198e065a044ba21fc2054100111de85994bd0a59a02f660897424e85164090884be4337258ec81e423bd10fe0440207b04004477a1a791a7e86a04657832d80cbc0cc7066f819740908840a424e821f844bc100111de8a1642cca16691ffe17030b21a59a0124c049d044ba10f8092a087e024b0249c08148cae432c21969195e0659065b019a819dc06850344834bc0d1006b20357012f912fc966a0b26012d009540b4742de81714096c0b8602e2026b827fc8a76453ba1938149c0a4f056f015d108e084540b5b05ce52e9807d64797a1d400f4c0fa603bc01ed81f3c8f1744f38283c0c28175302d621c091c0e86b6035c01b940dc45cea178e05d60607018810b788e26435b0705850b23ffc0ab0167903ab03d581fac8f364b432185013ce0a0f036e21b750d6c0d6f037001b9809aa13a22e2896790b5485cd020e05c0a0b348c46438621c351c3c86b5035b01ae01b6e0701036c837bc1bfe16864b4585a3c2e38171f42ee0177809903c7e0b3485ac4b8d14fb823c25a486234100508f088a7075fa1d49181c2b3e08f08a1647ff81f450fac8f2f472f01f400ea007a607d30279c141e1702438624dc50d6a53d623ba1666080088ef423c228590b32859a47ff8590d124c049d0b340225d087c0495043f01258124e040a4657219610cb48caf032c832d80cd40cee034281a241a5e0688035901ab8097c897e4b26012d00954166a05a3a16f40b8a04b6053b229dd149c0a4f056f015d108e084540b5b05ae40fa287d64797a39780fa0075003d301de00f6c0f1744f38283c2d7605ac4703235bc0d9213684250091685e3817582fc459342cf216a92d430a1642cd231190bf80bfa05fd83cf91fce8fb74567a279c1bde9535187f0401450b216690a48052503cb217b4141e501208f08c464b2da41f00e028702435a81ad80db006dc037d05a192d16168f0b44213e413ec098e0f110478462322bfc0b001656080284784437127f8b4083afca82428591ffe0f3642f68283c4cf4100508f0950442290229c1d1c8b17030a056c8200a28590b3484a8025481e190ee085ed0266a185013ce0a0f036ea13a11ade1b9a0b328b362c8b04004663a199529388caf065b014a0195c0678068b029d908148420097d040042cca166910fc040a465721961195e0659034481a202c9a05ac42de96468b0594de82cca57982c8e8b8602e213fe82cca2d1d0a500a6714ed04004477a166528b20484425f219b927e28caf0210025b80d124e02149e14f20b3291dd2c5508ef434f234fd195e0cb606638337c0898849d024f04848b13a1274093c588e08988cc7465781a78b0cc100111de94590242212f90cdc93f1465781074198e112a08988cc74332a32bc196c0cae25d30bef42fc22f5c0bd40bbe0a7915a982ea817582d6416690b6a53ce0b328b9e02e88b4782f2063982da8bee823c2536017de90f205eb824592ab052fa142c8c464aa0a5641134e063e0623237ed0dfc86b5035b01c541c2c152b0c7308360a5d05994311218750c38860105ff82d1d0c18317e2a14188a188c8dde437821ad40d700dfb07179445858b828590b3489a602f682fb917de94ce42da817202d64163823764d86087409fa0583822d8246c24f8a70c19a90cd88caf032e032b80d3c06792b2305d626a715904310a38991c4e86b606b7837f8165e858e058f011e128de311a080088ef42cca18890988867d467fa32bc0cbc068d034901521148c0afe05db053e835a94f4823c228590b348c464a6c016b10c729442038c216610d74093f02500365848b410010cb40d3f0205254b094844930332421d88f244d3433742e1c5a3c32bc663c54b0845c2859188c95710ab1a55e92b06133642cc214701bf685f8435a818f4a71411e1142c8c46451f024fc094005f8448b218f4a31411e1142c955f450b237f91ade0e270310a1470a79c285917ae058e05f7a16550a3809a7037f237f90d6c0d6f070b0389c2a56188608f08a164aa6855600b30851d049f812800c42891648360712850b231191bf68dfe435a835bc0e2a0e27031ca18850a385362142c859a462325505147c059846fda1ad40e2a0639431e81810a364166917de85f84a6c016e0a78c1618142c8c464a33a18e5127e0b1e28f306b61c4d06b61bdf04fe045702c1c11ce848d466b219646734423c2ccc1669188c8a7f031802f5c0be885b80bcb14bf168f0a1647ff019580caa1fca1ffe07c943b2a2bd83e743ff81f2e85580f8d0e270c430957081505e0098904004216010a8205411e114fe04450248043c84ab10a6822281b000db85416193c517a142c8445028c824fc0888265e08f09500142d05e405e394f1870324e951ade093f0250145c823c228590e189453435a824fc09400d8f122d05ed17df0582151f059a462322f5c0bd4063942d6238b91ade381a0c72858802c705958a08089785f7a536017ae18e60e2a18e60ae2045911cf0c7f02f68bee8943044c865781980210c13483c8451649484166917de85f842f502f182d6410f8267419b04734199444bc2859141e13a614fe0b2f46fda1ad41bbc06f1053f0aa6843b011310cca8cb6033c025f90958095729391497198f0b1e165f0cae03370102910fc12120cb4102a19ac86591a5d0c46453f837780de20715053f05214553428590c448ffe04f301e75095c060202da22efca164180061b410010c448ffe021c8105012bc095727ab0dfe46b786c682cca331d27f452620a0228fe168e8caf0d3d0cae03370415d10fc404214fe140444cf229f90db886b61bbf0c464380a38190d6a0d6f06fd838b8a3e4163831cc13c025e431190e188e1e435a81ae00e2a0dff031ca1638597c18e5165e906a0e2b0cc74332232bc0cb2068d0348944382770255825e41b200e2c406e0d6c1bfa0b5885ea0be906a042052197832ec11e1188c8b0e02c3024590c728d96435d071882c30639864f8c5f8230041283648916865786aa86578d07867724d40a02c163817ae141f154d0cee12fd0478462321c311c3c86b5035c0363c0e2a0dff203f0b0f0c730a7f0222810f012ce263a280c1662196c4e3a0a7c151a188c8dfb46ffa1ad40d700715070f018e5178c17e208c0162214fe0b1e044382cbd1bf686b506ef01bc414fc15521ade0dfe058b8b2f862fa1834193c30da0c448c4645df031fc0c728c86062fa327c0c0009fb0c790c464378a503c3794100111de8402021c811290898849d024f0110509088cc6432c8cde884b8599835a81ad81bf6070c038b01661165e8bee42c7031fc31cc4e4c477c2679154e8dbe435d0de68657832b8205418890a2c8c8f04fd8c5f82002331d0cca8caf065b032b80cf0040a44b704be83372337920788caf032c810e4198e0cc60220844a8226215190cc886590d23040a480321961195e06590663833180882225e11de8cee433c232bc196c066e0332934085472151918ee178a142c8fff07e7212843b4c1665168e853e02d902d9c547423bd0c4484f604f70516822b0484823c21c051c0c86b506b78365c0d920492122d06b60db308ef42cca18890af80afe07df02d1d0b640b670a8b040042cca18890872095e020a02d1d0bb20bb6151d06b50e030a0f0f2d0a1645078f2e850b231191c0c903f46b781948194e0e2e0c7304004477a1665128e077103bd02018080a097e481e019e109088cb6024f010e80cca11320814843908990400421001078097c90b4112f0599433a834980d3c06a609bf02d1d0a5029da0800868c432f019e812fc84be44a304dd510fe25be1ffc054e42a8214f45e7c11e1142c870c470f21ad40d700d8f0375037fc979c11e10d92133e122d0ffe069301a98179e154208f08a164623218e50e2a8718435a81ae81b9e0dfb06cb028fd0b30849122a1059a42ea81ed02d6432bc33741a310cbc19ea195e1a26195e349a195e068914ef097e486984da82cca1a780d440b47425b0183814be171a0898843a09090478450b21ba41bfc0a3f42488598826284c086578cae8200a16691ffc0fff020881288129c094f0254012a40e440e4703a103a1c1dcc0ee703ba83bdc0ef8077e477f81e000f048f0703c201030103c0b4e02d4048400ec2893e095d810b8142c92e004d304bc108f08a16462324c000c728715438c21ad40d740dcf06fd83658147e8598424884ba048b411e1142c8c46458f8325809988db7436e21ad40d6c0dcf06fd81b20147e859842488916862322cbd1bf686b506db81c5421a218e60cf0422e08f08c46458f812680c728997438b21ad836e428590a080a2e028c0443009a20478462324b090c980639438aa1c590e3086b5035b01ae80db00dfb036e036580b30891642480245c131c0ede443b049f9195e4a0e142c8c464597a37ed0d6a0715028486398477a28590c448a7f0222818e8214a124b4282028b8085c127146fda1bf90d6a06b606db837780de206bd036601b6414fc10de076f210f409a00876027804995122e0b0f02492115024fc8caf033701ab409088c5f494184a14251e1de212ae25fa142c8a0f02f681dc10aa88465021f011c1089090a319af0a1642c51281850b21624141e127b0ee105ed099b0cc7022622abc777423bd0cdc0ce7024221194125c843e0220013350bda1de208f08b2f42cc24718161e1265448b213401b1e8ede435a81b60858c11e1188c92530597a1661238c0c7f048b2363d0d6a06d80386043780bf08ede42e7021d813bc42be08f08a1646fda1ad41b1e0508122d0cef432c867e823c2285914fe044508dd847010d700d7e06db038780bf085ce090a810f021360ede4268021d8243286b506c782459124c11c60597a1c010d740dd6051fa27dc13bc042e0477a255812fc8cee4677a19e1195e0659065b019b819cc067e0332812110988844c422b01510246c2859188c8dcf06fd91bc850b22818161e46de0cb819b208b01616142c8599453f811141ddc8aaf08d02476d122e0a060587816610dfc8dfe435b035bc0d7a06cc036c81c681c4e10de076f210f409a00876024921150117c0779427e0255809dc11e442e701740174c10e805a3a19090d3c85fe065781a0426ec23bd10be09560277025f919dc91570cf105d005d30b47823c22859236691d3435a8363c122c89a6238d0c464222835d80d8406c406e3037ec0b308641031f0161809c208c622b10478424d024d8238086b8036f0997850b231190dd40dff086b8a3f850b231190c800c7f051fa16611bac86ba0e010478422282cbd1bf68dfe435a835bc1b1e0db706bb81b18122c90a508d2212608c8411142320847844978997823c2453d22d0918f02c602cbd1bf68dfe435a835bc1b1e0d7703630245908d8044502180476850b246010a3005f202c6118982940b478597a37ed1bfc86b506b7838dc0e12064d43088baf823c2111422d286fe46ff237fd0e0086b606b781ae00d7406d9070b035dc0d8c0e1e06eb045b02144848e22b104784222824788ac41630597c11e1188c8445031ca1c550e3086b5035d035d80d880dfb06cb02cbd0b309151448f810c0477432bc196c066e033281211093a113208f0858d122d047846232111422780639438aa1c610d6a06ba06bb01b101bf60d960597a16610860047644772126480ac28592244912e46ffa1c010d7006ba070f03758134c0a16462322fbd21fe443608f08a16462322cbd0b30864c064b01244214a0a3f45f7a4354375411e1142c911a0597a2c7c2230891644d390f2850b22698884411e1188c8a7f058f83258122c8d8f435a81c280e1805e50be90c97147f04784242842f421a02cbe188c8dfb46ffa1ad40d700715070f018e50bd82fbe08f08a16453f812440a020598437f237fd0d6c06b8070b038780bca17e2188c8d8f46cb21ad40d740dfb038601c60165e904117df0c4645df018f409888621067f21e19196c0c06068304dd850b2269c858c31190c82064002cc240202fc419042cc416342b741ae070f425f90d04865919df05ec09990c46453f811141bf686fe46ffa1c010d6a06b6035c01ae80e2a06bd036c838581c3c0dd6031ca10f0851411e1142c8c46458f824d80c728a3f438aa1ad46e7c428c33c41178117c182a0bc8263e0c1a323e12ac04fc04bf233b919de8caf032c833d80cfc097f098509a6142d064a15ad0cb60ccb0a164623229fc147e898e064b817945f742859134e05e40991058c0c730cc74332a32bc196c0cae034f019e021168b9f02e90b47831ca193051fc25f9097c840042cca12b483a412d8096a0b4744af040a850b231190dd20e2e051fa190431cc16691bf68dff435a81ae00e020e1e083805ac8205225b8095c2d1e095a102a0b348c4642ee017745f741ad46c7c363d0d6a37ee0bda1f5608f08c46424302c780faa18e60cca8cb61a2d0478450b231190d9206e90717024590c72850102848a3f820023ff80f020f7f08150622455701519151c854e463b8162862fc11e1188c86c906ff01c381c5c09164597a166117de8b0f064b063984eb84bc823c240a8623412110800866e466fa32bc196c0cee032d025f9097c89460815047842cd2311909ea07a803d601ec00b58870148120e06823c231190d688d6e435a835bc1bf606c9071702cbd0b30858e058f018e5161e245a08008fff03be83ddc2054247c48b4121108148cdf465b065a8477a3ff80f5c07e109090a16432b02fbd0b308e1e435c0dff8200223bd195c066e020521e800f701212

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16729 20824 == neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| pos 100 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| pos 100 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16729 20824 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 9 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| pos 100 ||| neg 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b87 : f 87 = true) (b100 : f 100 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 53, 65, 77, 86, 168, 175, 200, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| neg 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| pos 100 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b26 b32 b38 b43 b84 b87 b100 b107
