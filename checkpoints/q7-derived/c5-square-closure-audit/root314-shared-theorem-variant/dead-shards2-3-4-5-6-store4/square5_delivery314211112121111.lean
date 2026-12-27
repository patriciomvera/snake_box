import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 92919001325701) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 26939175854093))) (.fork (leaf 18143082831881) (.fork (leaf 26939175854089) (leaf 26939175837705))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130303739125925))))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412517)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307581975))) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981))) (.fork (leaf 55530505150469) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 48933166964805))) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 1712209)) (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 140244250453817950360633488) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 1744981) (.fork (leaf 64327672078421) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699579551) (.fork (leaf 123710025212113) (leaf 123710025179297)))) (.fork (.fork (leaf 123710025113761) (.fork (leaf 123709890961617) (leaf 123709890961569))) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 70926621139033)) (.fork (leaf 66528440295513) (.fork (leaf 66528440164409) (leaf 70926621122649)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023825007) (leaf 70927023824991)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276537)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4325697) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4325761)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4489661))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 116559775957036) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 14227767355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971)))))) (.fork (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38119047188))))) (.fork (.fork (.fork (leaf 38521847846) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))) (.fork (leaf 40133034092) (.fork (leaf 40401535092) (leaf 40535769206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5210681) (leaf 5292669)) (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845)))) (.fork (.fork (leaf 5636775) (.fork (leaf 5702213) (leaf 5718705))) (.fork (leaf 46981849669) (.fork (leaf 5784249) (leaf 47653020231))))) (.fork (.fork (.fork (leaf 47787254343) (leaf 48189956681)) (.fork (leaf 5898951) (.fork (leaf 5915337) (leaf 48995361355)))) (.fork (.fork (leaf 5980881) (.fork (leaf 5997267) (leaf 6062811))) (.fork (leaf 49800766029) (.fork (leaf 6079197) (leaf 6144741)))))) (.fork (.fork (.fork (.fork (leaf 6161127) (leaf 6226671)) (.fork (leaf 51143107153) (.fork (leaf 6243057) (leaf 51277341265)))) (.fork (.fork (leaf 6308601) (.fork (leaf 6324987) (leaf 6341373))) (.fork (leaf 6267475) (.fork (leaf 6390531) (leaf 6406917))))) (.fork (.fork (.fork (leaf 6423303) (.fork (leaf 53156618839) (leaf 6488847))) (.fork (leaf 53290852951) (.fork (leaf 6505233) (leaf 6570777)))) (.fork (.fork (leaf 6587163) (.fork (leaf 54633194075) (leaf 6669093))) (.fork (leaf 6677085) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7c99b8c76ec46e31f2b1eb8c2c6c42212d718f2e8d5c63aba1dac92b8c2dc472e30c5d14b8cf4c462e3267110b8c54ac7ce31ceb1738c32246ce31db91b58499c62c463a718f118a9c62cd6327185b5889c614b63c7184dd8b1c62c5a34718ef1891c62dc638718b268a1c63df23071849b881c62bae3fb184188bec63d2a37b18ab889ec63d423bb184ee8aec618ee33b18ac288ec62fea3db18efe8b6c613aa35b18ef9896c63fe639b18f298a6c63ea631b18ae5886c63d963eb185d18bac63d2617c29b58c2dc44d631f491d58c232455632f311958ca2c445630cab1e58c5e6c59631efb1a58c2fec49631e391c58c76f414f928b18f118c2c613b620b185dd8fcc6434215149798c788c6e6315e31398c278c766315151598c58b4666315db1198c5aac2f753d3185b88b4c6145a353184dd894c62a5639318e758a4c62ab631318bed884c63e763e3186038b8c6191236319518898c616923a318ad2888c2546317311918c2414446309dd1e18c5d0c586315550efa4d0c616e2243199888e0c618ba283192288c0c65ba220318fa68ff46145a2fd184dd8df462a5627d18e758ef463fd62bd186448cf463f4a23d18b988f7462bc20cc896e8c76e44ba135d184ca876b24ba30b711ce8c775453a3345118e8c26ec43a315bb1f68c2eec5da317bb1b68c54ac4da30b2b1d68c32ac55a316ab1968c5f6c45a3163b1e68c7cec59a317ab1a68c77ac49a3169b1c68c596c51a30bdb1868c74ec41a308fb1fa8c7fec5ea30bfb1ba8c576c4ea31f951da8c7d3456a3255119a8cb48446a30c491ea8c2e245aa309dd1aa8c55547141255185b88e5463c4629518eea8c5461492215184928f9462f122e518e928d946117a2651853e8e94613ba2a518e898c946190622518aaa8f14611ea2c518eda85bd268a31f4d0516491463ae2385185b88a1463c4630518bb1881462e0e3f9185438be462a5637918b5589e4616d63b91854d8ae461376339184f588e46145a3d918b168b646762235918544896463c9a39918fc48a64618923191852488646126e3e918ab88ba463d2a36918f5089a463b723a9184ee8aa463db23291863b88a4615ae3c918bfa8b2461172349185708924613aa38918ef98a2462fe630918f298824616a63f118e998bc463ba637118bf889c462d9208909d88c2dc4562308cd06444cc463c4623119f088f4462ec62d118b838d4462a5625118a8d88442722309711488c55c4622317491680484463b721d989f08cb7845c2338111b08c2eec4c2317bb1d08c32ac542316ab1908c2fec442315db1e08c76e458231e231a08c59f4482326611bb04e04616e228118f118c046145a20118b168ff8619262fe18f898df86149227e191f08ef862a2a2be18b3e8cf865d4209da91f0c7ae47bc30c110f6b4b78616e235e19f7089786145a39e186668a78645c231e18644887862b7220609f70c2dc45dc309bb1b70c54ac4dc31ceb1d70c322455c31fa51970c76e44ec122e185b88f3863c462ce18eea8d386199a24e18f898e386191228e18e758c3862a5620e18fbd8fd8613f62f61845e821f26ec308930a8a49d863c463b618f088ad861376336185dd88d862a563d6186558b58610d635618ff5895862e0e396185fd8a5862ec631618b3e88586199a3e618ade8b9862c2236618b98833224cc30b711d30c775454c30a491930c749444c3162d1e30c56ec58c30bbb1a30c2cac48c30cab1c30c23ec50c30bfb1830c22f43cf920618f118fe8639d62fa184f58de862a5627a18b558ee8613762ba184fd8ce86150e23a185168f6864502167c96d0c56e4494135a18f11896863bc639a18af18a6862c5a31a19100879f243431de30b164fa86119a1df49750c32ac17f536a18aa9853ca4d430b711d50c788c55430ccd1950c2324454317631e50c5454594317071a50c54ac15b524a18f9e8276271431e231450c775461431e111050c5be47e4316491790c320c6e4309e11390c23d4764315b91590c76d4664315151190c5c4c2de93d2185a98774a5a431e231a90c77544a4315151c90c7b64524308931890c22f414f921218655823aa7c431dbb05164b8861912362184a6898863e9a17629d10c322454431f2b0b754c88613a622218ee98f0863ca62c2185a98d0862ca624218ac58e0863f6628219fe08c0862cba20218aae876b27f830a9917e0ccf04193137c18bb189f06192615149de0c5454578339c10b7c4cf06100223c18f168f70615522dc18b548d706190225c18f74876b273831e05043c4a7062c2615c298e0c788c43831edb1f60c221c5d8315151b60c778c2ec526c184968eb0613762ac185dd8cb062a5622c186558f3063f762cc185fd8d306718214ec9260c5aa43b5938c184968a3063c4630c1841e88306187a0a7c9fa0c27ec5e83152b0e754dd0639d627418a95826ea76830b7115a0c788c66831ec511a0c27142a293d4185b88b5063c4635418b75895063db6394184438a506191231418bb1885063a4a3e418bd2854525c830c011b20c5cac5081264184008e90610522a418b1b8320264832c411120ce60478831f2b0b954b106180234418edc89106730238418f958a1063ed63041858d881066f023f8186308be0614c215409bc0c30044f0315711dc0c25c45703260119c0c5e6447030bc11ec0c2a842a812d8184008d6062d2e2581842b8320273030b7114c0c788c630316eb10c0c76ec7d031dfb1740c221c6d030c891340c28b47503162d1540c59f46503094d1140c7c4c2ec53c818bf88b206100234818e99892062e6638818f298a20616a6308185d9882063aa63f01854c8bc06193237018614832024e0317631d80c253419112b0184008cc063ffe23018f9b8f40618de0c809680c7e24191135018400894063ae239018b4b8a4062f2e3101842b884062fe23e0186408b8062e66360185a98754a4c031d450fcc4e80614a62a018b3e8c8062c5a220185fd8f00619560bba9600c200468031d711200c594c70031d331400c3204600315cf1000c2ebc2fe1) (ReplayFast.packedGroup 6 0x1e229d9ccb6a414652b398aa9858ca6673152b184c48ce616e23d398ff28b4e6142a35398ee4894e62f9239398f7c8a4e61912313997a08296a427321090ae94f8e646921d32971cc794c13a536398400898e63ae23a398b5a8a8e63d2a32398ffa888e614e23c3985198b0e62c6634398f19890e6126638398f298a0e62aa6303985a9880e63ea63fd98f858bf663ba637d98ff989f6618ea3bd98b3a8af66112233d9856a88f6613223dd984268b76611c235d98570897662c4239d9866b8b00253b336a10b194c7664cb23fc090ecc2dc47db31e23176cc78546db31dc9136cc5f2475b31e7d156cc322465b30ae3113448b6616e23cd98f118b3663d8a34d98ae2893662d1e38d984d78a366105e30d98aa2883663a063f598f7c8bd66144637598b2d89d66165609069dacc591456b3154506474cd6616561d3a91acc2ecc7ab31e5316acc74cc65d135598496895662e0e395984438a5662a5631598f95885663c0e3e59863d8b966144636598a81853b24cb330210f164e96655d21762952cc780c2ec532598ad28896616620cc89e2cc5ffc58b30a531a2cc314c3abd245985ac8e1662a7a0ba2942cc788c60b31dd5102cc278c11793f9985b88be663baa37998f0889e6618921ee09dccc784457330c6b19ccc766c513123998eb88f66613a62d998ae98d6663ca625998aa98e6663a66299986398c66612e621998bf88fa6618b22e998612875626d331e9319d449a6616e23a99850a8aa663b9232998be488a6642223c9986448b2665e82151a9a4cc784449330be51c4cc772451330a110f1c4c26639d60c88904cc5d8c7e3314ed178cc221c6e331f2b063d49c662a563b198f9e8ac662e0e1762998cc20344633095105384f4662cd20bd8968cc788c6a3309bb128cc27ec7233162d148cc278c3cf93119904482242423308e11f0cc33847bd12e19859e853b26c330933063849866134a1d049d0cc2ee410092a1985708c866112222198ee98f06616a62c198fd98d0661532241986548e066115231e8940cc320460331de10bf84806618023fe98b608bfa619821ed89bf4c754c190127e984a88efa614e22be98b3a8cfa62c6623e98aa987c2a7bd3080116f4c75c46bd31fe112f4c2f84420139e98ac18570a53d31efd0ae14c7a63c5a21e984e98fba65e522ee98ed68dba63ca6158a9374c54ac2e0d3ae98f29828ca55d31f2b04434cba63fc217f09174c76143e313ce9863d853b259d308011a74c300449d31d711c74c2dc451d315411874c322441d31d411fb4c2a2442012f69859e85d8a6ed31fe11ad449da6129a162c9db4c2bac56d31f0713804cda6165615ba91b4c2dc47ad31dd516b4c32246ad31ceb12b4c54ac72d30abb14b4c26ec62d3154d0b16485a63b763e6986448b9a63c9a162c9b34c2dc44cd31e231d34c793454d3164d1934c322444d317631e34c27ac58d316ab05434d1a616e224698f118e1a63f12286986448c1a639d6206984f58fea62a562fa98b558dea62cd627a985438eea610622ba98b2685d8a6753099305d148ea617a215409ed4c794c19952da98f2982bca6b530bb312d4ccd24495139a984a685d8a53530b5312644c6a63c4621a984dd8faa617762ea98a958daa6195626a98b838eaa617f62aa98bb18caa6167a1e7c9154c550479531ed106444b2a676023d409a54cc8843c5924a98eb88e2a62fe228a98f648b8a2615316530640482a63e561dfa9f94c209417452f2984008dca613a627298ee98eca63ca62b2985a98cca62ca623298fd98f4a619022d298f74832626a5308011294c238472531f411494c2244625308351094c574c7c53155306054b8a63ae2362985d9898a63f663a298f298a8a616a632298e99888a63ba63d489e14c7ffc58531e9f1a14c7f242aad24298eb88e0a62c46282984628c0a6198a09e49014c54ac2ab53fc9859585a6a5f931d711be4c78b44f9316231de4c2a345793098d19e4c587c47931dad1ee4c77b45b9317ed0fea4d726100225c98f168e7262c4629c984708c7263d5221c98fa08fb263b5a2ec98eee8db262fba0c349364c54ac3f753ac98f5c8ab262b720a769964c24b44593159b1e64c7eec59930b391a64c246429d924c98ee982242719308e106404a326190230c984708224241930cd30bc54fd26132a16d497a4c2dc46e9316eb13a4cd52419113b498aa98ad261566158899a4c794c3a6523498f29877ca7a93089116a4c33842fe1354985b8895263db639498edd8a5262a2a31498524858b2429331c11f24c7c4c2cf92e4994588d9265d421e7c9324c236414b13a4986008a926125a32498bff889263ffe3c4984a08b1262a5234498e9489126165238498b948a1262c8e304984a388126174e3f898fd38be26106e3789861b89e26166e3b898b9b8ae26116e33898b5b88e263d6e3d898adb8b6262f6e35898fdb89626130239898bc08a62618da318984b6886264c123e8992448da225d131f2b0edd4da263b7226899a448ea263c462a8996848ca262a5622898b8389882791315bd049c4b2263f663fc09a44c9424145924898f118e2262f4628898edc8c2264a123f089044cf4843c653f098b168bc26129a370985b889c264a123b0985168ac266d623309864488c2639d63d098a958b4263d5635098a8d8f8224a131dbb1c84c7cac521315ab1884c2c6c7c1121098aa9825ca7c131e111704c59842b3136098fa9824ca4c131e231d04c775454131e111904c5ad4441334311e04c5e8c58131f631a04c93c448130a891c04c5c945013094d1804c58b4401315bb1ff8c76ec5fe30b2b1bf8c7cac4fe317ab1df8c77ac57e3169b19f8c2c6c47e32da11ef8c2b5c5be309e11af8c22e44be30ae11cf8c592453e315d118f8c24dc43e31e951f78c76e44de12ef18f298dbc611e614f89378c75c475e321111578c317465e315991178c277479e31ea11678c31dc69e317f51248493c616e238f18f118a3c64ae230f18edc883c666e23f7185168bdc62c5a37719b5889dc613c63b7186448adc67e82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2100956ac5d8c65ab1f3d0eec48b56107215149e6ac5e6459ab1f991a6ac306449ab08191c6ac53b451ab15690aa04c356125a20d58bcc8fd563f322f55860c8dd562cd214ec93aac550476ab0a690fcc4ad564aca17f099aac5ad47aa923558a868757a7aab215516aac54343d5d35558bff895563ffe395584f98a5562c5631558ac9890a242ab22151f2acf0545cab09c91b2ace9544cab1e95130a4e95670aa2a558a86821da64ab17ff112ac5fcc78ab164b162ac5d7413a93455842a82b5248ab150d0b4f4e15660aa28558a868597a60ab0801102ac75c47f2b1e2d17cacf2546f2b0a9113cac5a44772b099115cac2c5c672b0c9711cac7ec47b2b170d16cac28cc6b2b163312cac24cc732b09e714cac794c632b155310cac7d4c7d2b158b174ac7c2c6d2b1ff3134ac31d4752b09d5154ac2b54652b16ed114ac7c743b593c959c4a8b25611c2349586708b7e2492b3e390bf84e256100228958f168c25611222095963c8fc5613a62f158ae98dc563ba627158f298ec562aa62b1585a98cc562ca623158b698f4562fe62d1584ea8d45615aa25158f8e8e456542a29158ed68c45613da2115852a8f85619022e1584608d8563ca226158a868e8562c1a081e950ac543416bd32158576830d2442b1fa11e0ac543411ad2c1597dc875c2682b093d120ac7ea412b1381586008a056125a30158a94880563a5215989ff2c24b45fcb1e231bf2c75b44fcb0b6d1df2c20f457cb0c3d19f2c28f447cb1d631ef2c2d8c5bcb09271af2c749c4bcb16171cf2c245c53cb0ab718f2c54bc43cb1e6f1f72c787c5dcb17ad1b72c29b44dcb08631d72ce30455cb26c11972c27ec45cb15fb1e72c77ec59cb0bfb1a72c54ac49cb0b2b1c72c7cac51cb0cab1872c24ac41cb1ceb1fb2c566c5ecb169b1bb2c5aec4ecb1f6b1db2c276c56cb2b0519b2cbd1446cb0bf51eb2c9f145acb31651ab2c7e844789256586708e596109a296585288562262cb292510b2cba947ccb15e51732cf3146ccb26a51332c743474cb1d571532c272464cb160d1132c77bc78cb30651632c2dc468cb1dd51232c7fc470cb08c91432c55341859306585b88819619123fa585448be964f4a37a5855a822424f4b08011dd2c75c4574b09d319d2c774c474b1e531ed2c2d4c5b4b16531ad2c74cc4b4b1e331cd2c5fc4534b0c7118d2c29c4434b0a311f52c794419012ea58a8a8da96454a26a58e868ea963aae2aa58bc28ca962a1a1e5e9152cb29447893ca59ed4874ca594b0b711a52c2724494b160d1c52c77bc514b3b251852c3224414b0a891f92c24945e4b1f8f1b92c25444e4b214505384ec9616e22b258eea8cc963fe223258aa68f496185a2d258fa48d4963a72252586088743a724b0a5105384a4963e723125845c884963a1e3e25857b8b8964c4a36258b06890924c4b0c011d12c5794544b1dd91912c2764444b15c11e12c5504584b08191a12c57842a71242585b88e0963baa28258a8a8c0963a7220258e928ff1619122fc58aa68df163e920c2c93e2c7c14778b1de515e2ccd14678b3dc511e2c74343aad3dc584e48b7164b8a35c586228333a4b8b1d711ce2c2dc4538b24c518e2c3224438b0a891f62c85145d8b0c711b62c29c44d8b16311d62c5fc4558b160d1962c77bc458b1e5110fc4f3163ec22cc585708d3163bb20af69262c2dc4718b1dd51462c7fc4618b08cd1062c30b47e8b160d0aa64bd162c5a3745851689d16448a3b458bf28ad16468a33458ea28dc12468b2d451ea2c75143aad2d4584e48d516119a254585b88e5161912294585448c51618922f8490a2c75c47c8b0a331722c794c6c8b1d331322c5fc4748b15e11522c7f84648b1d390e874891616e23c4598428b1164b0a34458eab891161392384584668a1161912304585448811618923f8585248be163bb23785857b89e1611723b8585708ae16156a33858eb888e1611223d8584e98b6163ca635858e99897e24b0b0c011cc2c2dc4530b1dd518c2cca14430b1ff11f42c5d245d0b154d1b42c79c44d0b09711d42c2f44550b0c610aa04ca161802228585b88f21619122c858fc48d2162ae224858f388e21616422f809442c28442a71308585b8882163d423f058fd08bc1672221d569b82c7e843aad27058658879c2760b17f3056a4ac16580a0b709982c7a5c460b1fc91d244f4163ffe2d058b6a8d4163daa25058f4a82832720b39f90f164a41614620c709882c240c29d9210585b88f8163c4a2e0594028d8163c0e26058a838e8162a562a058f958c81639d622058f6d8f0162a2a2c058ee48ede2680b1f2b0f6d4901629da380584de82ce2500b1e231802c308c400b0a231ffcc590c5ff3094313fc4dfe6144627f99aac8a96277f31d7115fcc754c67f30b5311fcc5ccc4bf13df98ade82a4a5bf31d711afcc87e44bf308110bf84e7e63b5a29f984348c7e63dd2089890fcc20047df31733177cc2d4c6df31d53137cc5f8419013af98eb88abe62fc232f984088f20245f308011e7cc75c459f30b8b1a7cc5e2c49f30b531c7cc334c51f31733187cc234c503120f98fdc854127ef3083d17bcc28f46ef315d9057b49de65ae21e2c9dbcc5f2419112b798b9e8cde615ba1e7c91bcc2dc47af31e2316bcc56346af31d8d0fe6495e61002397984e98a5e63ba6317998f4885e63ca63e7985a98b9e6132a36798b29899e63f663a798bf98a9e62daa32798640889e62a420c989e3cc7a5413a92c798eb88d1e62b16247985c58e1e63ca6287985a98c1e613a620798b998fee611222fb98b648dee63d9217f093dcc7cac5c813bb98fae8aee615ba14ec99dcc78b447730a5d1edcc25743b592db98f9e85d8a6b7323590eb8496e655d22e409cdcc24b4537316dd18dcc237429d921b98f168fae62c462eb98be18dae6178626b984fe8eae62dfa2ab98ed68cae613060ba2915ccda642c453cb98aa982b2a59730ce11a5cc7f144973084d1c5cc2d442b1128b98ba88c2e6118220b98bf88fce666920ad2979cc27246631373985b889ce676d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd9192ec308c44bb1f3d124e4f176125a2c5d910e8d176175a245d8fae8e176563a285d95ce8c17646f2205d8edd8fe7617762f9d8f958de761956279d8a838ee7617f6214c95cec3004673b1e2311cec77547b3b1e1116cec94746b3b1e8112cece274733b09fb14cec57ec633b1dfb10cec54ac7d3b0b2b174ec7cac6d3b1707134ec5eac753b169b154ec541c653b1ee1114ec288c793b0c23164ec7764693b0ae3124ec310c2ec5389d84968a2763c46309d8b3e882763cfa3f1d8f5e8bc762b3a371d8f9e89c7618463b1d9c0685d8a563b351d198ec788c463b1dd51e8ec318c5a3b3c6111bc4d4767c3a251d95828e47639d6291d8a958c47613f6211d8f038a7d27c3b0c01170ec2dc46c3b1d91130ec5e44743b321d150ecf0342cf9321d9b06824b2443b3b6d1e0ec277468392c1d8ec28c0b2683b236d120ec73b4703b27ed140ec8de4603b384d100ecac147fdb178717f6c319c6fdb08b91af649fb6125a3bed8edd8afb6177633ed8f9588fb619563ded8a838b7b617f6344c9af6c30044bdb0b711cf6c78b453db384d18f6cac1443db0c911f76c56445ddb17911b76c5e9c4ddb1f671d76c5b9c55db1e171976c7c5c45db0c671e76cba3459db0ae11a76cc03449db08911c76cb1e451db15e71876c774c41db1dad1fb6c7fd45edb1e951bb6c2d4c4edb0c551d824edb613ba2b6d91b68cdb6539a3a2c91b6c30047adb0b7116b6c24b46adb14ed12b6c9b0472db1fbb14b6c8de462db152b10b6ce1347cdb09fb1736cac146cdb15911336c5e445d193a6d85b88a9b63c46326d8fa2889b63b8a3c6d86638b1b62d8e346d8bb3891b611ce386d8feb8a1b6179e306d8531881b63cc63fad84ee8beb6125a37ad972689eb6615a3bad8b3e8aeb613f633ad8afd88eb63bf63dad98068b6b62a5635ad8595896b63e5639ad84178a6b63f7631ad8b4d886b62a0e3ead8ffa8bab629da36ad851189ab6103a3aad8a818aab63c3a32ad8b4788ab613b23cad84c28b2b62aee34ad845c892b615c238ad8be28a2b653aa08909856c3004415b092d1f96cdb345e5b152b1b96c24ac4e5b086b1d96c566c565b1fbb1996c73ec465b14ed1e96c76f45a5b322d1a96c78e44a5b34991c96c7484525b17991896c2c6c425b171b1f16c7cac5c5b0cab1b16c77ec4c5b1d071a264e8b63baa2a2d8f08888b2645b081917e6488b656f23c2d8b9e8b0b62bf6342d8595890b62f56382d8b4d8a0b63dc21dd89816c2b84405b2a191fe6cb1e44ef12fcd84008df36180227cd8aa08ef363a822bcd94e68cf362aee23cd845c8f73615c22dcd84488d73613a625cd8f298e7362ca626f894e6cade4639b173d10e6c75a47d9b15fb1766cff2413b136cd849689b363baa3acd8a8d8ab36153632cd8fbd88b3613f63ccd8f038b3363cfa34cd851189336103a38cd8a768a336117a30cd843d883362cf63f4d85958bd362d56374d8ecd89d3615f63b4d85558ad363b7a334d860088d364a9a3d4d8f1c8b5367732354d8e9085e624a9b08191ca6c3004529b154118a6c806476a9214d8b3e8f9362b3a0c229726c790c6c9b0c231326c541c749b1f2b1526c77ec649b167d1126c26f4789b0c110ffb4b1362cc217989a26c288c489b081d0f3e4e136125a284d8f118c13639d6204d85758fe362dd62f8d9b7a8de362a56278d85958ee363e562b8d84fd8ce363c0e238d857d8f63618f62d8d8b3e8d6363cfa258d8ede8e63629da298d840e8c6363a261fc290c6c59843f313e8d860882d1a5d1b092d1b46c788c4d1b167d1d46c79f4551b248d1946c288c451b0c231e46c2074591b0ae31a46c744c4131248d84968e2363c46288d8eea8c2363c0e208d84838fc362a0e2f0d8a958dc361656270d8f958ec363f762b0d8e7d8cc362e0e230d8e9d8f4362d762d0d8edd8d43629da250d907a8e436167a290d840e8c436183a210d8ede8f8363eea2e0d8f898e7d26c1b1d9d1306c5674741b0c231506c781c641b152b1106c7cec2be93c0d8efd8b0363e56340d8a83890363c860c229c06c5c1c501b152b0f034c036125a200d84fd8ffd63bf62ff58a958dfd63e5627f58fdd8efd62a0e2bf58a768cfd612060a2291fac59f47beb1e7d16fac20746beb159d0a76497d66eb21ef89cfac55343f9929f58f118c7d62cfa21f585118fbd618462ef58e89887626deb1ceb137ac5bac75eb09eb157ac54ac65eb1f2b117ac5aac79eb09fb167ac31ec69eb0a87127ac59f471eb20f50f3e4a3d6112230f58670897e241eb092d1fbac788c5eeb15bd1bbac26f44eeb2e190bb14edd6137a167c95baccd5466eb0cb911bac2b947aeb1d6516bac7d946aeb36751e0a495d63ae2397584708a5d6102231758bf8885d6109a3e758ea8856225ceb1e250a8a4d9d654aa2675950a8e9d64c2a2a758b5a8c9d63f4222758f4a8d1d278eb150d05774b1d62ffe23549a3ac200448eb1e2d1c3ac5ffc50eb150d183ac7abc40eb0c971fdaccad45f6b0c711bdac28cc4f6b16331ddac24cc576b1e5319dac554c476b1f531edac594c5b6b1d0b1adac7c2c4b6b1ff31cdac792c536b15b518dac2754436b0ad51f5ac7c745d6b175d1b5ac5bb44d6b0c751d5ac7944556b0a5506404cad6796a22b5861082002796b0811161a4b2d63a4a34b584d285452496b0a691c5ac7fa43b3128b58f168c2d62c4620b58bff8fcd6106a2f35861a8dcd63f1a27358eee8ecd63bda1d3c959ac7894666b0c69119ac54547a6b0adb169ac7b6c6a6b152b129ac7cac726b1fbb149ac2c6c626b39b90ecc484d62e820c809f1ac7abc5c6b170d0fe74d8d63be626358ff98e8d63ca62a358fa98c8d65802223584998f0d63ca20a70961ac2004686b1d71121accf54706b0c81141ac7684606b1e51101ac29c47fab0a3317eac58cc6fab1e5313eac554c77ab1d3315eac2acc56a933d58eb888f562ca63dd58ea98b7563ca635d585a989756196639d58b998ad5253ab15d318eac9e9443ab15531f6ac2acc4ac92ed584008db563ae226d584708eb5619c2) (ReplayFast.packedGroup 6 0x23938be08f64e3df21fd096c9c308c6b271e0712c9c54ac732717db14c9c7cec63270c0110c9c5bd47d2709f51749c5a842aa93693860089a4e16e23a9384968aa4e57c63293861188a4e3c0e3c9384838b24e3a0e34938a958924e1656389386558a24e39d630938f9d8824e3f763f138b838bc4e3d0e37138ed589c4e2e363b138a768ac4e77863313860088c4e125a3d138b118b44e3c4635138f088944e158e39138a938a44e194e31138b408844e3b023e138ea38b84e66c636138b308984e11723a1385708a84e1122321384e98884e2ba63c138fcc8b04e3ca634138aa98904e3e5238138f0e8a04e12d230138ae58804e12e63fe385f18bf8e2e8e37e38bb189f8e2f8a3be38bf18916257c7092d19f1c788c47c73ce31ef1c53b45bc72bdd1af1c7eec4bc70c7b1cf1c54ac53c71f2b18f1c27ec43c71e071f71c5bac5dc708871b71c31f44dc70a231d71c744c55c717631971c580c45c71e0314314f38e3c462ce398b18d38e2a5624e38b838e38e4ac628e385118c38e120e20e38a838fd8e16562f638f958dd8e3d0e27638efd8ed8e5ac62b63859e8a58a66c70c0111b1c5a047ac71d81121e4b58e3c46356385f18ea8a4ac71e231cb1c280c52c70a430bb14c58e125a21638f118f98e13f62e638f038d98e14462663840e8e98e2a062a6384818c98e14062263863e8f18e3a262c638bb18d18e150e24638b558e18e13d6286391d18c18e560a20638f308fe8e3f0e2fa38f238de8e158e27a38ae38ee8e3a8e2ba38ba38ce8e43460bc691d1c32447b47178716d1c5e9c6b471f6712d1c5b9c73470c6714d1c259c634715e710d1c22e47d470ae11751c26146d4717c51351c7fd451593aa3906e831f25547092d1951c2eb4454723431e51c8f0c59470c011a51c24b449471e111c51cf88c51472b031851c2104414716811f91c76045e471e431b91c308c4e471e071d91c741c5647152b1991c32ac4647156b1e91c7cec5a471dab1a91c5c6c4a4716611c91c5e6452471f9d1891c5864424709b10efa4f88e16e22e2384968d88e3c4626238eea8e88e171a2a2386318c88e3c86222386118f08e3c0e2c2384838d08e2a0e24238a958e08e165628238f958c08e3e762023847d8ff0e3bf62fc3845e8df0e18fa27c38ece85bd277872b0515e1c76446787179104fa48f0e18023dc385b88b70e125a35c38f118970e3baa39c38ae28a70e11ce31c385318870e3c863ec386118bb0e3c0e36c3848389b0e2a0e3ac38e838ab0e2a5632c3859588b0e3e563cc386558b30e2ad634c38aad8930e3e7638c3847d8a30e3bf630c38b8d8830e117a3f43863e8bd0e3b3a374385ce89d0e3bea3b438a828ad0e2f3233438590826c246870b711ea1c788c5a872a031aa1cf60c4a871dc51ca1c5b1c528708e718a1c790c42870c011f21c308c5c871e071b21c241c4c871d071d21c54ac54870b2b1921c32ac4487092b1e21c566c58871d7b1a21c5eac4887169b1c21c5c6c508737831821c2ef44087314d1fc1c55045f0735fd1e264de0e180227838eea8ee0e3c222b838eec8ce0e13b223838ae087b827b070c0116c1c2dc46b072b0312c1c75847307176114c1c790c63070c2310c1c781c7d0709071741c54ac6d070b2b1341c5c1c750715871541c5a6c65073e030eec48a0e125a3c838e758b20e15d6348384f58920e2a56388385958a20e2d56308384fd8820e3c0e3f038ec38bc0e150e3703861189c0e7c063b038ace831f256073d031981c54ac46071e0712064f40e18022d0385b88d40e39d625038f9d8e40e560a29038ec88c40e2f2221038f21827d27c071e231701c2ef46c071f3d1301c5d8c74070c4305494a80e16e232038f118880e171a3c0386138b00e3c86340386118900e3c0e38038a958a00e10d630038acd8800e3e763ffd8ebd8bff64ffa37fd86088783a4ffb092d1dfec784457fb09bd19fecd7f447fb0a111efec2ce45bfb1f9d0b7a4d7f6180225fd8a8c8e7f6167229fd86508217263fb0c0110fec2dc47dfb092d177ec5ad46dfb150d137ece9b475fb39bd157ec5d8465fb09dd117ecc9f479fb0bad167ecac7469fb277d127ec8de471fb09bb147ec2eec61fb152b107ec32ac7efb1f1b17bec2fec6efb3b750b2c49df618023b7d84968adf63c22337d928e88df6713a3d7d85c08b5f613f6357d8efd895f62a56397d8f958a5f610d6317d8f8d885f62b363e7d8a838b9f61422367d8b2c899f618463a7d84de8a9f62f3a0b38993ec300444fb092d1e3ec775458fb1e111a3ecd07448fb236d1c3ec9fb450fb2b79183ec5cf440fb23791fdec57ec5f7b1dfb1bdec94744f7b0b2b1ddec7cac577b1e8119dec5eac477b169b1edec541c5b7b1ee11adec2f644b7b1e1d05114e6f6180229bd85b88c6f678ba21bd8eb08faf611122ebd8b408daf63b0226bd84ee8eaf6125a2abd8f088caf643ba22bd929e8f2f64e7a2cbd8f958d2f63bf624bd8b3e8e2f6173a28bd8ace8c2f6184620bd8e838fcf619562f3d8ed58dcf62e362c4c939ec24b4767b1e11159ec56ac667b0b1b119ec541c7a7b1661169ec5e646a7b179d0611494f6125a393d8f088a4f6487a313d8f3e884f613f63e3d8efd8b8f62a56363d8f95898f63f763a3d8ad58a8f61636323d8a83888f629da3c3d8b308b0f61446343d8f0e87e62487b092d1c1ec7844507b2bdd181ec2874407b081d1feec288c5fbb1d071beec32ac4fbb1dab1deec5c6c43192bdd84968cf763c4623dd8eea8f77629da2ddd8fdd8d7762a5625dd8fbd8e7763c0e29dd845e8c77615c60a2290eec24b47dbb1e23176ecd5746dbb3f5d136ecade475bb167d156ec79f465bb14ed116ec7cf479bb1fbb166ec31ec69bb152b126ec7cac71bb1e07146ec221c61bb0c23106ec744c2ec53f5d84968bd7613f6375d8afd89d762a563b5d85958ad763f76335d8b4d88d7629da3d5d8f6c8b576143a1dd89aaec788c4abb389d1caec27ec52bb15fb18aec77ec42bb152b1f2ec2cac5cbb1f2b1b2ec5c1c4cbb169b1d2ec541c54bb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x249b84e688a0a7137092d144dc53b461370add1df54826e3c5a3f1b84968bc6e1172371b857089c6e11223b1b84e98ac6e2ba6331b8f2988c6e2aa63d1b8ac58b46e1816351b851a8946e2c7a391b849e8a46e3b5a311b8e8e8846e29da3e1b856e8b3aa5c3731fd1b0dc32d44c3717cd1d0dc273454370bcd190dc277444372aa31e0dc87cc583725eb1a0dcf7ac48372beb1c0dcbfac50373beb180dc331c403717671ff5c7f5c51152feb8f308dfae3f0e27eb8f238cbaa77d73eeb04964afae3f8e33eb85f388fae3a6e32ea9ef5c32445bd717871af5c5e9c65d525eb84968e7ae2b8e29eb8b738c7ae179e21eb8bd78fbae560a2eeb8b758dbae3e5626eb863d8ebae29da2aeb8b9e8d3aa65d7288b1e7548bae3e7a29629e75c304446d52ceb95828d3ae3c4624eb8e758e3ae13d628eb8a958c3ae2d5620eb84fd8fdae3c0e2f6b85438ddae18fa276b85118edae18462b6b8e898cdae1406176291b5c30047ad70b7116b5c24b46ad71e2312b5c775472d71e1114b5cbb2c62d7173d10b5c86ac7cd7151b1735c746c6cd70b1b1335c5c6c74d7152b1535c2cac64d71f2b1135c32ac78d7156b1635c73ac68d717db1235c7cec70d717071435c5eac60d7169b1035c77ec7f571d0717d5c31f46f570a2313d5c308c77571e1d15d5c280c67571d1311d5c2f647b57176316d5c75846b571ee112d5c7f9c73570a8114d5c5554635715431215486ae18023eab85b88baae4e5636ab851189aae3c0e3aab84838aaae2a0e32ab8a9588aae16563cab8f958b2ae3e3634ab8b4d892ae3bf638ab863e8a2ae415630ab8eb08f462415729f31f95c59645e570c391b95c59a43b31272b84968ecae3c3a2b2b99e588caa665715bd0bb148cae18023d2b8fcc8b4ae3b32352b8b90894ae7f96392b8a958a4ae2ad6312b8e75884ae2fb63e2b8f9d8b8ae2aaa362b9915898ae3fd23a2b8f078a8ae2cce2b049915c300444570b711e15c90ac58571d911a15c5e443de9242b85b88e0ae3c46282b95828c0ae1362202b85c687bd27f970c0117e5c78446f971eab13e5c2a6c7797166115e5c33047a3133cb860088f2e16e23dcb8f088b72e3ac235cb8b408972e3b0239cb85ec8a72e3f3231cb8b4d8872e2cc23ecb8595826aa5d970c011b65c2dc44d97092d1d65c53b455971fbb1965c21ec45970c7b1e65c29ec5997167b1a65c54ac49970b2b1c65c7cac51970cab1865c5aac4197166b1fa5c546c5e970a9b1ba5c296c4e971ddb1da5c54ec569717fb19a5c781c46971d9b1ea5c7f6c5a9708bb1aa5c5bac4a970c5b1ca5c2aac52970a2318a5c308c4297324b1f25c75845c970b611b25c5d844c970b471d25c74e454970bbd0eec4c92e1802224b85b88f12e3c462c4b97458d12e171a244b8ff38e12e18c6284b8f078c12e7916204b99c58fe2e3dde2f8b8e818de2e16ea278b8fe88ee2e14d22b8b856087e6267170c0111c5c2ed47b17168316c5c31a46b17154312c5c7e6473171d9914c5c21e46317081910c5c5be47d170ac10aa04ba2e1802368b85b889a2e560a3a8b8ec88aa2e2f22328b85c088a2e2aaa1ef49e45c300459171dd51a45c7e5449171fc11c45c7b043f31288b85b88c22e125a208b8f118fc2e3b8a2f0b8b638dc2e11ce270b85578ec2e54162b0b8a768cc2e3f76230b843d8f42e2cf62d0b8a958d42e1656250b8b558e42e2a36290b854d8c42e3b36210b85558f82e669a3c4c9705c554c6c170ce11305c213474170c0b0b1a4a82e2e7a320b94f98882e16563c0b84838b02e1446340b8e7e8902e2a06380b84818a02e2d1e300b84178802e130a3ff38ffa8bfce12a237f3853889fce14663bf38b198afce126633f38f2988fce2aa63df38fa98b7ce2ca635f38e85897ce3e1639f38ff98acca53e717ab18f9c5a6c6f0521f385b88fbce3c5a2ef38f118dbce666626f38fa28ebce3b8a2af386638cbce2d8e22f38bb38f3ce11ce2cf38feb8d3ce179e24f38e978e3ce155e28f38f318c3ce2aee20f3845c8fdce15c22f7384488ddce58f2277384e98edce2ba62b738ee98cdce3ca623738aa98f5ce16a62d738b298d5ce18e625738e858e5ce12e629738f858c5ce2fe6217394d98f9ce39da2e738ed68d9ce18aa267390298e9ce105e2a7384818c9ce144622738f038f1ce3a0e2c738a958d1ce1956247384958e1ce2b3628738b8d8c1ce1002207386008fece2fc22fb386408dece3a8227b38aa08eece789a2bb386008cece103223b39aa6878e27b67080116d9c31c46b670a7112d9c2b5473671e31109a4a6ce100231b38496886ce29da3eb395ee8bace3f7636b3843d89ace2a563ab385958aace13f632b38f0388ace15f63cb3863e8b2ce144634b38ede892ce39fa38b38bec8a2ce18b230b39599882ce105e3f338e818bcce2d1e37338be289cce12b23b3384d489be2566720d304004ccce1002233385b88f4ce125a2d338f118d4ce6d26253385c68e4ce3f8e293385f38c4ce3fce21338e9b8f8ce185e2e338bd78d8ce123e2633844f8e8ce2cc62a33847b8c8ce1172223385708f0ce11222c33963c8d0ce13a624338ae98e0ce3ba628338f298c0ce2aa6203385a98ff4e2ca62fd386398df4e3a1627d384b98ef4e3e162bd38bf98cf4e5b2623d394a98f74e29da2dd395ee8d74e3f7625d3843d8e74e2a5629d385958c74e2a3621d384fd8fb4e3c0e2ed38eb58db4e3fb626d3845d8eb4e15f62ad3863e8cb4e144622d38ede8f34e39fa2cd38bec8d34e18b224d393a98e34e3b1e28d38e818c34e3dde20d38ffa8fd4e3d2a2f5390298dd4e2b6a26b493a9c300476a717c515a9c256466a71f2911a9c7e647aa71d9916a9c5c846aa71fe912a9c555472a709b10f7a4a54e3c5a31538e768854e3b5a3e53862a8b94e2a86365390298994e3dde3a5384818a94e144632538f038894e120e3c538a958b14e165634538fcd8914e3cd638538b2d8a14e3a763053843c8be4a40a71ff51fc9c7a5415a92f9386008de4e125a279384818ee4e2eea2b938eba8ce4e123a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd1c8bcaf9c522f1f63188bc83ec422f0a231f0bc241c5c2f1d071b0bc2cac4c2f0cab1d0bc786c542f1d3b190bc76ac442f171b1e0bc5984582f1f991a0bc2da4482f0c791c0bc805c502f1daf180bc59343ae920178f168ff9e3fea2fe78f4a8df9e566627e784ea8ef9e2dda080295f3c788c67cf39e711f3c54ac7bcf1f3b16f3c5c1c6bcf176312f3c7d344ecd39e78f088a79e3d5631e78b0d8879e2a363ee78f038bb9e2cc236e7851189b9e39fa25da9d73c277455cf16b51973c811c45cf39471e73cb29c59cf0bc51a73c579449cf1d251c73c789451cf1e8f1873c261441cf2b671fb3ced9c5ecf152b1bb3c7cec4ecf0a430b7a4ed9e3c0e282695b3c75c466cf0b7111b3c788c7acf1e1116b3c5d8c6acf170712b3c7c1c72cf0a8714b3c54ac62cf0b2b10b3c5aac7ccf1eab1733c546c6ccf09bb1333c781c74cf081b1533c22ec64cf09eb1133c598478cf082d1633c308c68cf0c891233c5e3470cf1e831433c792460cf3ea71033c5fc47f4f1d3317d3c2ccc6f4f1e5313d3c554c774f09d315d3c5bcc674f3efb11d3c7ce47b4f166516d3c303c6b4f179912d3c7fa4734f176914d3c553c634f0a0510d3c30c43de93ea786708ba9e18a236a78ac489a9e15663aa78aa98aa9e2c6632a78bd888a9e2bc23ca7861883322594f0b711a53c788c494f1dd51c53cf31c514f30271853ca89c414f15151f93c849c5e4f152b1b93c2aec4e4f09bb1d93c781c564f082d1993c308c464f154d1e93c5c4c5a4f17631a93cd9a44a4f1f071c93c2d24524f0b2b1893c22ec3de9212785b88f89e3c462e278e758d89e2e0e262786448e89e3f4a17629513c788c644f0adb1113c7b6c784f152b1613c7cac684f17071213c541c704f17631413c290c184530278f088809e538e3fc78a958bf1e758e37c78a8a89f1e2db63bc78f6d8af1e2bb633c7859588f1e3e563dc78b558b71e3ff635c78ad58971e163639c78bdd8db1a538f1e1118e3c7aac438f151b1f63c26ec5d8f17fb1b63c59844d8f3c8704164eb1e3c462ac78f9d8cb1e2e0e22c7919085d8a798f1e231663c7844698f0a231263c781c718f15071463c741c618f152b1063c7cac7e8f0cab17a3c246c6e8f170713a3c7b6c768f1dab15a3c5c6c668f176311a3c54547a8f166116a3c5e946a8f1da512a3c74642f3139478f118a51e2f46314785928851e3e7a3e47907d8b91e59f6364785118991e129a3a478f038a91e120e32478a838891e2a563c4785958b11e3e5634478f8d8911e6e72384794f98a11e6382304785d285962408f0b711fc3c788c5f0f1e111bc3ceeec4f0f3b7b1dc3c7fc4570f0a8919c3cb21c470f39811ec3c7cac5b0f15ab1ac3c2c6c4b0f08071cc3c541c530f166118c3c288c430f0c231f43c2c4c5d0f20fb1b43c788c4d0f17631d43c5c1c550f152b1943c26ec450f162d1e43c793463f52c878eb88d21e3c4624878f088e21e2d9a2887967d8c21e6df6208785118fc1e18462f078e7e8dc1e3d06270785898ec1e2ec62b078b838cc1e2a5623078f558f41e2a362d07856d8d41e2a7625078bfd8e41e2cc229078a8a8c41e114a21078aa18f81e2a9e2e0785428d81e63f6260785ba8e81e3a062a078fc88c81e3d1e220797fd8f01e7df62c0784e98d01e3ba624078f298e01e16a628078e998c01e3c6620078bf88ffee2c6217b097fdc75c46ff71d6513fdc5e6477f71f9915fdc5da467f71f2911fdc53e47bf708f316fdc794c6bf71d3312fdc2bcc73f717f114fdc58c4140931fb8b41887ee18d21f989f7dc22445df708e116fc4dbee3c4626fb8f038ebee2a0e2afb8a958cbee3e5622fb8b838f3ee3db637c0967dc7cf469f720fb127dc288c71f70be3147dc241c61f70b2b0f43483ee39fa3f7b8f018bdee2c06377b8f4789dee40161dae9dbdc2dc456f72b1119bdc788c46f71e111ebdc73ac5af71eeb1abdc27ac4af7152b1cbdc32ac52f716ab18bdc7aac42f70bab1f3dc546c5cf70a9b1b3dc2b6c4cf709fb1d3dc326c54f70a87193dc598444f715151e3dc324c58f72db911ed4d1ee16e2247b9fdd8e1ee1912287b8e758c1ee40c2207b8a958b4627f770b7117ddc23246f7726a113ddcbcc45c913bbb85b88aeee3a4a33bb859288eee3c4a3dbb955d8b6ee2d9a35bb8466896ee191239bb8e758a6ee2a5631bb8b35886ee2a763ebb8bfd8baee3c0e36bb8fe889aee14463abb85ba85a0a55770b71195dc8184562122bb86008f2ee125a2cbb85f28d2ee3fca24bb850a8e2ee3b9228bb8be48c2ee51b620bb8e8a8fcee138e2f3b8ee38dcee15ce273b8f738ecee146e2b3b8be78ccee3f5e233b84378f4ee11de2d3b8ac08d4ee3f02253b84368e4ee560a293b8e758c4ee3dd6213b84f58f8ee2a562e3b86558d8ee2d56263b8f558e8ee17562a3b8b0d8c8ee2a36223b854d8f0ee13f62c3b8f038d0ee1936243b85438e0ee78ea283b8f088c0ee2d6a203b8b308ff6e13ba2fdb8f118df6e144627db86118ef6e39fa2bdb92ed8cf6e45d623db9bc18f76e18fa2ddb8b2c8d76e1872179892edc2ddc73b708b914edc2b8463b7089110edc274c7db715d3176dc774c6db71f99136dc794c75b71553156dc2d4c65b70b69116dc594c79b71d0b166dc7c2c69b717f3126dc740c71b72b330ed74a36e3ae230db84968836e2c463f5b8eea8bd6e5c36375b864689d6e151a3b5b8b468ad6e3d1a335b84c688d6e104e3d5b8bf38b56e2a6e355b85178956e175e395b8b0f8a56e2e3e315b95828856e39d63e5b8b758b96e3dd6365b8a958996e3e563a5b86558a96e3bb6325b84fd8896e3c763c5b863d8b16e1076345b8aea8916e2dbe385b954d8a16e2e1a305b8be68816e3d9a3f9b8ee68be6e3b6a379b8b7789e6e3bbe3b9b8aef8ae6e2d6a339b84ef88e6e3d2a3d9b85bf8b66e3dbe359b8f3f8966e10fe399b85df8a66e3d7e319b865f8866e2e7e3e9b8a9f8ba6e19be369b8bca89a6e15ba3a9b860e879f255373c9b194dc7ddc453716b5104d4f26e71362c9b8fae8d26e4a3a) (ReplayFast.packedGroup 6 0x3def84488b7be182235ef8570897be2fee39ef959b825da53df0c0118f7c750443df08e11f77c55045ddf08911b77c28644ddf15d31d77c766455df15531977c7ca445df0c691e77c25cc59df095904bb4d3be3b7224ef84008e3be445e28ef8f578c3be457620ef9b978fdbe14022f6f84708ddbe168a276f8aca8edbe495e2b6f8f298cdbe1066236f8ad98f5be15e62d6f8ac58d5be3e96256f9e578e5be54de296f86388c5be2c66216f84998f9be2aa62e6f8fa98d9be669e266f8ff98e9be2a6a0ad49537c78b464df17ff1137c7ffc78df36af1637c2b5468df0bf31237c7fcc70df28d71437c554c60df1f531037c7ce47f5f08b917d7c302c6f5f1e8b13d7c552c775f093315d7c5fdc675f097711d7c29347b5f0a7116d7c58d46b5f165112d7c74f4735f0a8f14d7c54b4635f335710d7c2fa47d5f1e4f1757c5e0c3ff136af862a89abe2a623aaf8bc18aabe3ff232af860882fa2455f155319a74f2be19722caf93bc8d2be51ae09d49257c7ffc715f1df31457c202c615f168b1057c2b547e5f0a4d1797c54d41069372f8f1689cbe76ae3b2f8f298acbe2fa6332f851988cbe3d663d2f84798b4be3be6352f85a5894be6aaa392f85388a4be1172312f865c884be2da23e2f95178b8be132a362f84ea898be13da3a2f8b7682de2545f1ffd1917c5ea416f1222f9c878f0be539e0a709617c794c76ad342f8f11890be1376382f84fd8a0be145a302f8b16880be2cfa3fcf8f898bf3e119a36689be7c24b44f9f159b1de7c7eec579f14ed19e7c26f4479f0c19059c4f73e3c5a2dcf8bff8d73e3a7a25cf8af68e73e3bda0b7894e7cda3c639f0c7919674873e13a63ecf8ee98bb3e3ca636cf85a989b3e2b163acf8bf98fc3a559f0c110bfb4cb3e100222cf8fff8f33e2fc22ccf9e278d33e11c224cf8ba08e33e6a9e28cf8a9a8c33e669e20cf8aa98fd3e17e62f4f9f878dd3e2b16274f8f298ed3e10162b4f8b458b53a669f1fff11a7c302c7a9f1e8b16a7c29341069354f8f168953e489e394f856a8a53e2a5a314f852e8853e17e63e4f8ff98b93e51ae364f8aa98993e3ea63a4f8b728a93e2e96324f8f658893e180617c29e27c5b44589f2c011a27c794c2fa5244f84008e13e3c5a284f8fff8c13e11c2204f8ba08fe3e15aa2f8f8ef98de3e17e6278f8ff98ee3e51ae2b8f8f298ce3e2aa6238f8fa98f63e2dca2d8f8ac58d63e1816258f8f458e63e3d96298f8ed68c63e6772218f85268fa3e2f862e8f8af6858d26d1f0a8f1347c5944751f3b571547c794c651f1df3178748a3e134a3c8f8ff48b23e2e0a348f8ecc8923e2ab6388f8a958546a511f0ae10e9e4c23e635226c09047c749419113f0f9e87878b25e1f08011b87c78b44e1f17e11d87c3204561f08d31987c334c461f178b1e87ccee45a1f1ed51a87c27544a1f0c551ae84e43e1466290f84998c43e3ca6210f8fa98f83e2b162e0f8ff98983a6c1f1d3d0b1a4983e696e3a0f99dc8a83e2b2a320f8f6a8883e14aa2c009e07c9cdc581f17391a07c7ce4481f08b91c07c32e4501f1f651807c5fdc401f09771ffbc8fdc5fef1e451bfbc2d144fef0a8f1dfbc7abc57ef2f3719fbca7645e7123f79a7b8f7de17ca2df795828d7de2dd625f78f958e7de18f629f79cdc8c7de6dea21f78be68fbde79362ef78f4a8dbde3d5e26f79a5b8ebde436e2af7979c8cbde3c9e22f785478f3de3fd22cf7863489a6269ef1e2d127bc7a5471ef39b7147bcf9dc61ef1e4f107bccd5c7eef0a8f17bbc25446eef0a7113bbc28cc76ef163315bbc24cc66ef1e5311bbc554c7aef1f5316bbc562c6aef14f312bbc7fcc72ef177914bbc814c62ef17fd10bbc31543b593e779c3b8b9de146636778499899de3ca63a778fa98a9de2b6632778579889de3e963c778ff98b1de40a63477852a891de18aa35b69c3bc200450ef0c71183bc29c440ef1e311fdbc79445f6f0c811bdbcd8d44f6f09531ddbc814c576f155319dbc3154476f1db31edbc5bcc5b6f08cb1adbc5e0c4b6f0be90ffc4e6de696e29b790db8c6de5e723d3690dbc20047d6f34b7175bc31c46d6f0a71135bc78c4756f1e51155bc3204656f3635115bc234c796f2c3704ea4b2de2f1633b89a5bc28cc496f09331c5bc794c516f1f53185bc562c416f1ff31f9bccee413a92f3784a88dcde3bfa1778939bca35c6a6d3b37857082562566f1f05199bc2a14466f09851e9bc793c5a6f335705474d4de100225378f4a8e4de40a6293784ea8c4de14aa2137862a8f8de18ba2e379a1b8d8de1122263799eb8e8de11c22a378a868c8de190222378f578f0de11a62c3790648cee2686f1e2d121bc274c706f15d3141bc794c606f1553101bc562c7faf2c0117ebc5b4c6faf1dad13ebc238477af1e5115ebc27b4118133d7840088f5e11223dd784708b75e15c235d786088975e580239d786408a75e12ee31d79d648875e2fee3ed78f298bb5e11a636d7866989b5e2f163ad799dc8ab5e3d5e32d79aaa88b5e3e0a3cd785428b35e130a34d78f278935e151e38d784d28841251af1df3186bc5fcc41af1e531fabc2d4c5eaf1dd31babc22444eaf08e11dabc5f8458012b57947a875c266af1fe911abc269456693d579e5a8b55e14aa3557915a8955e40a6395786388a55e6c121ff298abc300442af1e111f2bc55045caf092b1b2bc2aac4caf152b1d2bc5aac54af1eab192bc546c44af167b1e2bc598461a92c578f4a8d15e712a245786708e15e4f4a3efa942bc300460af092d102bc74547f2f089517cbc32546f2f0a9513cbc271c772f0ae715cbc7b9c672f0a3711cbc773c7b2f1faf16cbc21bc6b2f08ef12cbc5604732f1f8114cbc21b4632f1e6d10cbcf1d47d2f0b45164b4ba5e11223697963c89a5e13a63a978ee98aa5e4ef232978f2988a5e16a63c978b298b222592f3ae71a4bc2ddc492f08b91c4bc2b84512f16b5184bc7844412f08911f8bc274c5e2f15d31b8bc774c4e2f1e531d8bc554c562f0b53198bc594c462f1d0b1e8bc7c2c5a2f174b1a8bc5fcc4a2f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d53f60c574cbd830c553760c554c9d831dad3b60c5b4cad831fd33360c53cc8d830c0b3d60c7a2cb583154b3560c2934958316353960c24f4a5831ded3160cf73c85830cd104605f30610025cc196009b30619024cc18f299d30612a654c184e99930613e644c1943f9e3062aa658c184489a30613ca48c185479c306186650c18b799830615c240c186089fd0619865f4184989bd0612ee4f418bfb9dd06100a574199ab8793ace831f0523a0c76e4f68346412da0c5614d683168525a0c2a3ce6831e4f29a0c5f84c6832f3f21a0cfc3cfa830bf52ea0c5fd4da831fcf26a0c32c4ea8317d12aa0c79c4ca830b6b22a0c23acf283152b2ca0c32acd283092b24a0c7eece283171b28a0ce6e4c28329ef20a0cb004fc831e532f20c274cdc8308912720c2b84ec830c112b20c25dccc8333570bfb519063d5e7a41844696906ec026a4184ee92906908272418bf094906559e62418bec90906d1027c41856a971062b2a6c419600931063ca6744184e9951062fa664418f599110611e6784185a5961061122684185709520290831e2d3820c5f84a0832f3f3020c3044808317f73fc0da204bf03618137c0c794c9f0308333bc0c2bccaf03375733c0cb0048f0315d33dc0c774cb70308e135c0c56549703155339c0c2d4ca70316d531c0c5b4c87030c0b3ec0c7a2cbb031ef336c0d16049b031dad3ac0c2274ab03171d32c0c24c4920145818f169e6063ffe598184f69a60615da498184609c6062c6a51818fda82932c303080120c0c274cfd0317d32f40c7accdd0308f32740c2d2ced0308912b40c2384cd030ae12340c3204f50309532d40c554cd5030c332540c76cce50316f32940c232cc50354812140c5b54f9037b012e40c78b4d903089d2640c5c74e90309312580552063d2a648184ca912063f9e78818468962063ffa7e00b440c200491030c553840d8c04a1031e533040c274c810308913f80c2384be030c813780c254c9e0315533b80c30ccae031db33380c5bcc8e0308cb3d80c24c4b6030be93580c5e0c960316053980c793ca6035401152f58c06106643018ad99f40615e65d018fa59b4066eae4d0184989d40617d255018bc1994063ba645018b029e40616a659018f279a4063de65100a480c5814e2031e4f2880c7e14c2030c79152f5040615c21d58bf00c25dcbc0317a93700ca17c9c0308f905475d8063ffe56018642998063d0a46018f279e806151e5a019b7f9a806a8024a0184e99c8063ba652018f299880616a642018ac59f00615165c0193bc9b0064ffe4c01852a9d0064a0a16d4aa00c2244c8030ae12200c5784f0030c112c00c25dcd00317f72400c7894e00309a52800c5454c00321052000c2b6c7fff0add17ffc5ef46fff152b196449ffe2b663bff9bab8affe580233ff8ae988ffe3ba63dff8aca8b7fe2aa635ff85a9897fe2daa39ff86058a7fe3f6631ff862a887fe6b923eff844c8bbfe182217e89b7fc78b44dff17e11d7fcbcfc55ff2779197fcf2bc45ff250f0f6a4f3fe3b722cff93df8d3fe3a1a24ff8ea28e3fe16e228ff98bf8c3fe3e7220ff845c8fdfe2fee2f7f84bb8ddfe42fe277f9cdc8edfe11ba2b7f8b6e8cdfe18f6237f93608f5fe3e562d7f8b168d5fe145a257f8b758e5fe677e297f85d28b2a262ff3e7f10bfcd6fc16e13e7f862e8b9fe2d6a367f846e899fe2dba3a7f93608a9fe51ae327f963f889fe3daa3c7f9c3f8fc3a58ff17f51a3fc967c3f9d247f864989c0270ff0a55179f4a1fe2fa6307f8479881fe13e63fbf84688befe13ca37bf8f6185de24f7f1eaf1ddfc5d14577f088d1edf4cefe638223bf86668bd227b7f0b7116dfc27746b7f2e4112dfcc904737f1f2b14dfc76ec637f162d10dfc9afc14593ebf8b168bafe145a36bf9cc089afe11923abf86668c702557f1e23195fc2774457f2e411e5fcc904597f1f2b1a5fc2e94497f1dbb1c5fc77ec517f162d185fc8524145920bf8ad8884fa7e7f0b2b0ead4bcfe1002373f8ac589cfe2f163b3f8f298acfe19a6333f84e988cfe11a628c89e9fc74f43fa92d3f84008d4fe3c66253f8bf98e4fe18e2293f849087b52627f0c210638484fe156a3e3f9f0f8b8fe17ea363f8edc898fe5b3e3a3f8f9c8a8fe1172323f865c888fe3eca3c3f8bfb8b0fe12ee343f93ef890fe17ca383f850a8a0fe560a303f8b75880fe3e563fdf863d8bf7e793637df860687aba4fbf08011defc7fd457bf0c0d19efc7f3c47bf1eaf1eefc27745bbf0b451aefca17c4bbf0a8f1cefca97c53bf1e4f18efcad7c43bf0a011f6fc23845dbf15951b6fcc37c4dbf15531d6fc76cc55bf16f3196fc2fcc45bf08cb1e6fcd6dc59bf0c551a6fc5b5449bf1e2d1c6fc227451bf171d0ffc4c37e3ffe20df8a798fd7e18162f5f8f458dd7e2a96275f9ee78ed7e149a163495afcb0bc66bf1e2d11afc7acc7abf08f316afc77cc6abf0b4b12afca8bc72bf152d14afc265462bf2e5f10afc29547cbf262f0b6a4b97e1002365f86408997e12a63a5f8aa988eda54bf09a5192fc7fa444bf15431e2fc308c58bf1e071a2fc54ac48bf1f9b1c2fc556c41f1285f8f128c17e18d2205f8e818fe7e66ae2f9f85118de7e3c0e279f84838ee7e2a562b9f85958ce7e3f36239f8b2d8f67e10f21ef896cfc867c6b3f1f051f4f4967e145a399f8b168a67e119a319f8fa68d9a2433f249f1f4fc30345d3f17ff1b4fc7ffc4d3f35551d4fc794c553f3757194fc2f4c453f1f531e4fc57cc593f1e2b1a4fc564c13c9249f84008e27e150a289f84c28c27e2f0a209f8f278fc7e151e2f1f8f578dc7e13ba271f915d8ec7e500a2b1f9ef78cc7e3c0e231f8e838f47e13a62d1f8a958d47e1956251f8f298e47e1256291f8b8d8c47e2ca6211f94f789be27c3f3c0f170fcd3bc6c3f1f05130fc7d94743f0a85150fc2614643f1785110fc793c783f0a8f160fc7abc683f3e35120fc76e4703f09dd140fc8aec603f2805100fc781c7fdf1d0717f7c54ac6fdf0cab13f7c24ac77df171b15f7ca7bc67df3def11f7cb0bc13a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64d18ad88eb9a89a31e833c68c550cb1a31ff90aa75a3462a561f3aa468c78b4e1a316232868d5d44c1a31ddd2068c5f74fea308a32fa8c30d4dea3626127a8c2384eea32e5f046755d463c5a67518b1191d462ffe7b51b42896d4612466b51ac2892d462a6a7351861a94d46106a63518b1e90d463a7a7d518ef69754639da6d51a32893546184675518f41955468aa2655184089f1428aa308013ca8c75c4b2a31fff34a8c5dc492a3084d38a8c7a24a2a30a0d30a8c230482a317b13f28c3204bca309533728c554c9ca30c333b28c76ccaca316f33328c96dc2a61465184969e9463c0e5a518a839a9462a564a518f959c9463f7652518efd9894629da425184de831f2f8a308012e28c75c4d8a31fff2628c5fc4e8a30a4d2a28c5cccc8a31fb52228c2d4cf0a308c11bf45614610222ed4b428c200490a316233828d0e44a0a30c813028c754c80a30b533fc8c5cccbf230bcb37c8cad5c9f230ba33bc8c7444c7215791849699e46137647918edd9ee462a565b918f959ae463f764b91858d9ce4629da5391860c87662c723153528c850e463ae27d918f16976462c466d918bff9364611c275918a9a95646186a6591841a91646a32279918e9e966463bda699185d192646118271918f449fa42a323162330c8c30d4832308e3041a5fa463ae25e918be59ba4619a64e918459897e2ed231d712b48c588ccd2317ff2348c7ffcf5231f452d48c2314d5230cc52548c2b14e52316c52948c2b1cc5231f672148c5f5cf92308372e48c573cd9231dcf2648c30bce923162f2a48c24bcc923152f2248c5cbcf12308af2c48c32bcd1231f712448c73c4e12317232848c2a8cc1230a532048c82fcfe2317972f88c7f24de233cff2788c32d4ee2377c12b88c5ce4ce231f392388c22e4f6230cb92d88c5b94d6231f652588c5fdce62309772988c7514c62342612188c7abcfa23088d2e88c2774da232e412688c7cacea230b9b2a88c7b6cca2308872288c5f84f2237ee12c88d9044d22362612488c793ce2232e5f2888c2384c22315952088d4844fc231e532f08c2b4cdc231df32708c202cec23088b2b08c252ccc237c112308c2754f42315352d08c2834d42308352508ca2d4e4231fb50460548462b6662118579908463e9635b6be08c78b4b82317ff3608c202c98230a4b3a08c5d74a8231535190a5904697c24411b4089e0462bc25811972f90d82d02317ff2408c2384e02315952808d9f84c0231e532008c2b4cffc31df32ff0c202cdfc3168b27f0c292cefc30ad52bf0d16042eb967e18ad991f8615e67be18fa596f866b6e6be1b1308793a97c3796139f0c5654a7c315e131f0c5b5487c37d613ef0c77ccbbc31e4f36f0c794c9bc315b33af0c2bccabc30be932f0c7fe48bc317f93cf0c7a0cb3c30c3134f0c308c93c30b0738f0d8584a3c316ab30f0c318483c314eb04b85fb863c5a5ee18a969bb8618aa4ee1b1309db863c9e56e1be7099b86f2c246e18aca9eb862daa5ae18ef99ab863ca64ae184199cb8615e652e1849898b862ff242e18b4e82012f9c308012e70c5ffcd9c31fff2670dcd84e9c324df2a70c794cc9c31d112270c5bccf1c30ad32c70c5f4cd1c31eb32470c23cce1c31df32870c202cc1c3088b2070c252cfec30b4b2fb0c554cdec34b6127b0c74f4eec309532bb0c2b54cec3163523b0c3204f6c30a0d2db0c7ed4d6c317b532b052d862b2a5480b9b0c2bcca6c324df31b0c578486c31e4f3eb0c788cbac31fe936b0c26949ac315153ab0c2ce4aac30b251995595862ef2456185d482302f2c32c012cb0c794cf4c1696184d99258629e6322eb8b0c5454a2c30ba51ea058586180241618f039f9863a0e5e618a959b98619564e6184959d9863f7656618b8d999862a82466185308c352f4c317d32d30c7accd4c308f32530c77cce4c30b4b2930d52042da9626199ab8a97a84c317e13e30d4684b8c34ba13630dbe8498c33f0f3a30c77cca8c31ff33230c794c88c31f533c30cb004b0c31ecb3430c238490c315953830c2f0ca0c317c33030d9c8480c37ca13fd0c760cbf431dfd1e9b5be8610024fa18ac59de862f1657a18f2999e8619a647a18ef99ee8611a65ba184ea9ae862b2a0c80a5d0c2004e74317ff29d0ccee4c743095d21d0c562cfb43178b2ed0c794cdb430cd326d0c77cceb43080b2ad0c252ccb4308d322d0c74f4f3430c812cd0c2384d343159524d0c2b54e3431535061a546862ffe61a18fff906862fea7ea1b89097a8611c26ea18aca93a86f94276a18ac595a863ca666a18ef991a8610167aa18b4596a8612966aa1852692a86106a72a18b1a94a862a6a62a18e9e90a8612ba16d4be50c7ffcb94333b93650df484994367213a50c5b54a94358a13250c794c8943080b3c50c5a2c7e5d58a184199a2862b6648a185799c2863e9650a184989828617d240a1a4109fc862ff25f2185659bc863c9e4f218aa99dc8666ae5721986f82a3ace431df32390c7fccf6431e532d90c7d4cd64308332590c56cce6430af32990c7d2cc6431ecb2190c24c490417d218f16974862ffe6d218fff934862a5a7521862a954862daa652185f9914862aa679218605964863d1669218aa592486149a360eb890c2004a2431e2d3090cb00482430c813f10c794cbc4309533710c234c9c4317d33b10c7accac4308f33310c2d2c8c430ccb3d10c554cb4430cd33510c234494430c333910c76cca44316f33110c232c8443178b3e10c24c4b84333b93610d20849843152d3a10c5ea4a8431d793210c2a3c88430c033c10ccd5cb04315c33410c760c3c9d48218f169c0863b5a502185f4980862ff240218f279ff0610865fc199ab9bf062b864fc18afe82a3aef8328d72be0d9d04cf831db923e0cba7cf78317e12de0c7514ab816bc18ae992f063ba673c192bc94f062aa663c185a990f062b2a7dc18605977063f666dc18b6a93706153275c1862a8d722ab831e2d32e0c7ffc8b832f3f3ce0cfc3cb38333b934e0c5fd493837cc138e0c2384a383159530e0c22448383) (ReplayFast.packedGroup 6 0x67498f1691d262c467b49ab2496d269f626b49afc492d263afa73498b5194d263e2e6349847790d26165a7d498a919752616be6d4984ee9352614aa7549b130955262d9e6549a0a4915263ca67949af249652611c2694986409252612a671498aa9945263b6661498b79896da829315b33f24c2bcc4b6d5e498bff9b92610164e4984a59d9263a7a71a0ab24c3004cc930b712324c788cf4931fff2d24c5634d4931d8d2524c2e34e4930c272924c7f9cc49317372124c21bcf8930a1f2e24c5424d893169f2624c20b4e89309dd2a24c26ecc8931dbb2224c54acf0931f2b2c24c55acd0931f3b2424c7eece0930b1b2824cb904c09330d52024c7bd4ff13626119a157e26e2e26f898f2993e262ca67789841995e263a6667898ad991e2615e67b898ac596e263e966b898ae592e2618567389bfb894e269f626389840090e2618027d898eb89762616e26d898fff9362614aa758986409562617d265898ea09162611c27989a8049662618626989a8449262613ba71899cdc946262f3e6189854b906263d4e7e898fdd97a2610f66e89863d93a262cf676898a9595a26165666898f9591a262d567a8985b596a2615b66a89845d92a262dd67289855594a262a826289b84490a2611ae7c89a244972262fe26c898a9893226151274898ffc95226191264898f418fa8289130b713c44c7924b11316313444c322491132cb504e75c22618c20970a844c3004c1130b712044d9c24fe1317912f84c2a5cde1345f12784ce834ee1315430eb355c262a260ba2b384c20048e131d713d84c2dc4b6131e2d3584c24b496130a553984c3204a6130be93184c7504861308e13e84d4024ba130c313684dc0249a131ea73a84c597caa1347f13284c76b48a131ced3c84d2824b21317f13484c7924921316313884c235ca2132e413084c7cac821316eb3f04c77ecbc134c313704cf5049c130c893b04c7cf4ac130b893304c31f48c131e713d04c26f4b4130b6b3504c9b2429d94a098eb89c8262ee252098498988262b62420984289f02662ae5c09840c9b026b0124c098b279d0263b5254098ebc99026118244098e799e0263ea61ed2ac04c31a4d0132b352404c2e94b7e17009a2f891fc2a0131d713004ddbc480130a0b3ff8c582cbfe30b5337f8c7d4c9fe316b33bf8c2044afe3257533f8d53c42fe147f18408854c2f7e362610fa356fc662ae6bf1840c92fc63b3273f18e8d94fc6163663f1859590fc63e567df18b4d977c63db66df18efd937c67a8275f18f9e957c6164a65f1b418892828be31e2d3cf8c588cb3e31e2334f8cd6dc93e31ff938f8c228ca3e317e330f8c7a0c83e31dad3f78c308cbde31ced3778c781c9de3271923285dbc63ae256f18f1699bc62c4646f18bfc9ebc63f065af184089abc62fe24af1a0789cbc6a9e252f185a998bc63ba642f195ab9f3c62dca5cf18b9a9b3c63e6a4cf18a9a9d3c62a2670f0aa78c7ffcc9e31e332278c5fccf1e30a8b2c78c2754d1e30a0d2478c21442f6170f1a8c8943c6186a60f18eee82e8a81e3084d17975fdc618025f7184969bdc63ffe4f71844a9ddc6152a5771847699dc63b8e47718f739edc614de5b718ac09adc63f024b7184369cdc615de537184ee98dc614aa437185f49f5c689a25d7186119b5c6741a4d718f039d5c6186255718a95995c62ff245718f9d9e5c62a9e59718b7a9a5c61962497190238315ae2e3080128b8c2b4cc2e309d320b8c28ccfce308f32f38c77ccdce3080b2738c222cece3168b2b38c252ccce309d52338c5884d4e17a7199ab969c650be1d4eb538c300494e30b713938d3ec4a4e359b13138c790484e31d913e38c5e44b8e31e173638c2a5c98e309dd3a38ce834a8e30a433238c790c88e358513c38c788cb0e317ff3438d8e4490e315353838c30d4a0e3163d3038c74f480e33dcf3fd8c73b4bf63096737d8d19446ff14fb186009dec6125a57b18f1199ec62a5247b18e949eec616525bb1863b9aec613ba4bb18ecc9cec62a3653b18e8d98ec62e3643b18a959f6c616565db186559b6c62e0e4db18b4d9d6c63a0e55b18611996c6148645b18bb19e6c6164a24a0acd8c2dc4d3631fff24d8d2744e363179f28d8c7a9cc363165f20d8c2bbcfd6355312f58ce6e4dd631fbb2758c21eced630c7b2b58c29eccd63152b2358c2cacf5631f2b2d58c32acd56315eb2558c2a6ce5630a5b2958c2b6cc56309bb2158c766cf96316eb2e58c221cd9630c5b2658d9cc4e96363912a58c5784c96315352258df584f1630c352c58c20d4d16308792458c58f4e1633dcf2858c5e34c163164f2058c20b4fe631e252f98c31a4de6316f92798c2334ee630bd92b98c2e241911673185b891cc63ec27b31976a96cc63c926b319ea092cc6191273318f9e94cc6164a633184a690cc617b27d318b24974c63e526d318634934c63f2275318ebc8593aaa6308013298c78b48a63092d3c98dc0c4b2631f613498c238492632ed53898c3204a2631e493098c254c826308d33f18c554cbc630cd33718c76cc9c6316f33b18c5e2cac630be93318c76b48c631ced3d18d30c4b4631f2b3518c31ec9463177b3918c53b4a46309bd3118c30648463085d3e18c7a0cb8630b433618c7fe4139d4c318f4d9d0c63db654318efd990c67a8244318f9e9e0c6164a58318eec9a0c618fa4831851c85452e0630b712818c78b4c06317ff2018d8e44ffa315352fe8c30d4dfa3083527e8c58f4efa31d3d2be8c77b4cfa33dcf23e8c5e34f7a31ced2de8c593cd7a31e2525e8c31a4e7a3081129e8d5e44c7a37c5121e8c20b4fba30a892ee8c2334dba30c8926e8c73aceba3152b2ae8c2eaccba3151b22e8c2a6cf3a30adb2ce8cde0cd3a322d50ecc52746180271d18f1694746125a61d18bff907463ffe7ed184ee97b4691a26ed1844a93b46152a76d18ee395b4614de66d184b791b462b027ad18fc096b4610da6ad18f3692b46b0a272d1b1c894b462a6a62d1861a90b46106a7cd18e9e973463bda6cd1840893346f8a274d1842695346141a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69598f95925663f5671598b759456617d661598f6d905663b767e598a7d979663bf66e59844393966f3327659841695966119a66598fa69196619127a598bb19696615126a598b92929663ec672598a8a94966114a625984d2909663cee7c59b02c971663ca66c598569931663be674598405951662d16645984ea91166b0a278598f1696166102268598a9a92166186a7059841a941663bda7c50b02cc200480b31d713fccc7754bf331e1137ccc594c9f331d333bccc56ccaf330af333ccd05248f330c813dccc5fc4b7330be935ccc7a0c97331d4139ccc5fe4a7330c2331ccc278487330c313eccc58c4bb331e0736ccc59249b333a0d3accc265cab33152b32ccc57448b33163b0eda5e6663c465999942c9a6668ca24999863e9c666144651998ade986662dc61762a0ccc24b4fd330c7b2f4cc541cdd33240d0a7653a6611727699857095a66127a6699844891a6613a67a99b44c8574ab5331e2d354cc597c95330b5f394cdb2642bed52998f1698a663ffe42998f4f9f2663b3e5c998a7b9b26611724c9985709d26658f254998448992663b5a449984e99e2662ba65899849e9a2663ca648998aa99c26618e6509984b99826618b24100a04cc7964fe3374e92f8cdd7a4de335719278cc7ffcee331e9537a455c66963267198b2f91c6616be7b198f1696c66132a6b198eaa96462963309dd398cc78b4a6335649318cc7a54863315953e8cc2654ba331d55368cd54649a33096f3a8cc23bcb23155198f1699466923245198f0b9e4663e2e59198ed69a46614aa6fa0a48cc2004e2331e2d288cc2954c2330c81208cdbe84fc3316532f0cc254cdc331d53270cc794cec3315532b0cc2d4ccc3309d3230cc7accf43308f32d0cc76ccd43316f3250cc5ccce43345a9290cc5ea4c4330be9210cc5994f83354192e0cc7cacd8337fe9260cc549ce8330ca70ed65506616366419863d910662a0e7819851196066184668198e7e920663d067019b8f49406616f260198ffc90066f4e20c8ebff4c75c4bfd30b7137f4c788c9fd316eb3bf4c2e6cafd31edb33f4c77ec8fd308873df4c2044b7d317f135f4c578497d30a8939f4c3224a7d30ba531f4c545487d30b253ef4c5d8cbbd315bd36f4c31f49bd308d90e9c5d7a63ffe55e98b9b997a6116e45e9863b9e7a69f6259e98b869a7a63d2a0936a4f4c76ecbdd171e98496947a63fd261e984a1907a66eaa1d98bf74c794c10155ee985169bba62c5a4ee99cc09dba6174a33beab74c588ccdd30af32374c7d2cf5d30c052d74c5fe4d5d316130bc152ba63ec272e9976a94ba63c924c30b174c78b485d31dad3e74c562cb9d31e533674c202c99d351912f245d3a6100254e98eb8993a63c5a44e98b119e3a63ffe58e9bd649a3a6114a48e98b329c3a612ca50e9b764983a613aa40e985fa9fda6ac925f69a7d89bda614aa4f69979f9dda6a152576984ee99da68b52476984e99eda62ba65b698f299ada62aa64b698b299cda6106653698e9998da62b66436985799f5a62b965d6985599b5a618164d6984159d5a61902556985f4995a611c24569aa349e5a682d259698f4f9a5a63b3e496985379c5a63b5a5169b130985a6bb521f4ea0b4c75c4fcd31e2d2f34c588cdcd35ba92734c771cecd3096f2b34c23bcccd31dad2334daf24f4d31f2b2d34c541cd4d30a232534c308ce4d31cfd2934c550cc4d3154f2134c2a94f8d316a52e34c5fc4d8d30ba32634c78f4e8d30c4d0671551a6180264698eb8911a616e278698b11961a63b2268698bc8921a63c2e70698f8b941a6741a60698f41901a62a867fa98eb397ea6154a6fa98b5293ea6180a77a98bf895ea6174667a9849891ea63b627ba9862685622b7531d7135d4c78b49753162339d4da6a4a753152731d4c329c87537bf13ed4c76b4bb530aa536d4c5a949b5317f13ad4c2e8cab531e3d32d4c31342c6945a995ab9e6a6112259a98470887e2d353080124d4c75c4e3530b7128d4c7ffcc35309d320d4c574cfd531dd32f54c794cdd5315532754c2d4ced5316532b54c74cccd530c0b2354c2a2cf5530c812d54c7504d55308e12554d92a4e55315b12954cb904c5530a0d2154c7cacf95340f12e54c5bacd9531edb2654c5fc4e95315152a54c7924411d64a998ab912a6103278a9b5e4962a6c45268a98f95922a62cd270a9858d87662a15308013054c2dc481531e2d3f94c7ffcbe531dd53794c5e7c9e530a973b94c7a9cae53165f3394c2bbc8e530b5f3d94c76b4b6531ced3594d88a4965339b93994c7eeca6530c7b3194c54ac86531f2b3e94c2b6cba530abb3694c26ec9a5316eb3a94c5454aa531d253294c2c948a531e253c94c3224b253164f3494c7924925308cd3894cbb54a253082d3094c22448253154d3f14c274cbc5315d33714c774c9c530bb53b14c794cac5315533314c2d4c8c5316533d14c5b4cb4530a8b3514c320494530a0d3914c76a4a45316510460588a61802422984969f0a63c465c29b5e49b0a63e564c29858d9d0a618f654298bbd990a65c824429986a9e0a629da582984de9a0a618324829842e9c0a63b3250298ea1980a614d2402998ab9ff263a425fc9859c9bf266f9e4fc98ecd9df262a5657c9859599f2615b647c98f839ef262a2a5bc9859285d8ad7930b7125e4c788ce79316eb29e4c7b6cc7931dbb21e4c77ecfb9308872ee4c5454db931d2526e4c2c94eb930c892ae4c5d8ccb931e4922e4c2334f39315bd2ce4cbb54d393082d24e4c31f4e393089128e4c5e34c393163d20e4c574cfd933e290b1a57b262c420800b764c77cc9d9317f33b64c794cad930b533364c74cc8d931dd315ab5eb26ae925ac985fa9ab2613aa4ac98ef99cb2617e652c98f2998b262aa642c98b299f3263a665cc9855994322d993179f2664c743456e974c98fff953263e9e64c999ab82e3a89930c473c64cc55cb1931d973464c2064b01148c98fff9c326161a0956a864c2004c1931fff2064c2954fe930c812fa4c95d4de93261527a4c5e7cee931e0d04f755d261002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4245852a9f116888a5c458a8693112d88b55850496531163ffe7445a464951163c1a64459e5a827ba888b1fff36645e1163c5a584584969a1162ffe4845a6429c1162d3e5045854b981163d4e40458b2f9fe1615de5f8585af9be1618ee4f8585aa9de1614aa5785a2c299e163ca6478584799ee1610165b8585259ae162eba4b858e769ce1615da53858b7698e1613da438585bc9f6162c9e5d8586349b616e3424d85a5749d6163e565585858d9961618f67390a2c2c2004f30b1e2d2cc2c594cd30b083324c2c74cce30b15b328c2c562cc30b0c8120c2c2fa4fd0b1dad2f42c7504dd0b08e12742c73b4ed0b0aed2b42daa14cd0b09cf2342c2694f50b66792d42c7cac8f716a858eb892a16add27285a504897e2a50b09d93142c28e418f942858f169f2163ffe5c858f4f9b2163b3e1daca642c2004e90b1fff2a42c7d54c90b0b552242d5924f10b4fb12c42dd814d10b1e9f2442c767ce10b16272842c305cc10b0a6f2042c58849e097f058b3297c16154a6f05976a822429e0b1fff3b82d8984ae0b47050fa759c1611c20c34a382c78b4f60b1dd52d82c7844d60b61052582c794ce60b15b32982c2bccc60b158b2182c7d2cfa0b0be92e82c76b4da0b45f12682d5ba4ea0b1ced2a82c2294ca0b0bf92282d99e4f20b43f92c82c7cacd20b15bd2482c28ece20b1dfb2882c7ad42cf961058f16904162ffe7e058525978162eba6e058e769381615da4fb8bb02c3004ac0b0b713302d27e48c0b1e413d02c5644b40b1d913502c2e44940b17913902c785ca40b1f173102c2954840b08013e02c78b4b80b092d3602c5ffc980b3a0d3a02c7a0ca80b0a433202c790c880b15433c02c759cb00b43f93402c794c900b08f33802c202ca00b0a4b3002c252c800b78713ffcc5d74bff308e137fccbb549ff31ced3bfcc5bb4aff309ed33fcc32048ff30aa53dfcc53b4b7f3587935fcc7eec97f31e2539fcc31a4a7f3152b31fcc296c2df143f98f169f7e62c465df98f119b7e62b164df98ae59d7e6829255f98ed6997e62d4a45f98e769e7e6174659f9a0cc9a7e63ec63a58a4fcc2004e3f31e2d28fcc588cc3f317ff20fcdcbe4fdf31ddd2f7cc5f74ddf31d2d277cc5d74edf332552b7cc292ccdf30b53237cc2954f5f31e532d7cc282cd5f31653257cce324186972f9860094be616e262f98f1690be63c467cf9b9dc973e6165a6cf98e76933e615da74f984f6953e6cef264f98520913e63ac278f985b0963e62ec268f9a0cc923e63e5670f98f4d943e6173660f98f6d903e6110e7f79a7bc97de62bca6f798bd28ab529ef31e233bbcc74e4aef355610a8a59de6100247798eb89ede69f725b79852a9ade6ecf24b798f299cde62ca653798e9998de62b66437985799f5e619025d79bfb89b5e611c24d7984529d5e62cca5579a2d4995e6d79245798ae99e5e63e5659798aa99a5e62a0e49798b699c5e6181651798611985e6118241798b1a9f9e62a865e798f449b9e62a9e4e79855285fc2ecf3080b2b3cd6144e34166798600919e6125a7a79858d969e618f66a799720929e629da7279986a949e6137a6279860c909e63b327c798534971e662ae6c798e90931e66f9e74798a95951e615b6647984fd911e62a2a78798b6c831f2b0f31653343cc254c90f31e53383cc554ca0f308f3303cc76cc80f316f33fdcc2de4bf730be937dcc7fe4191d4fb9a0cc9dee63e5657b9a3dc99ee614aa4ae8a3dcc54d4f7730c352ddcc202cd7731e5325dcc74ccffd173b98f1694ee62c4663b98bff90ee62eba7db9992a976e614966db985a9936e63ca675b98ee9956e62b1665b98ed6916e63afa79b98477966e614aa69b9a2d4926e62cca71b9b130946e6829216ceb0dcc78b4837317ff3f5cd4a64bd735a99375cd80e49d73150d3b5cc7d54ad730b55335cd04e48d730b773d5cc73dcb5731ef7355cc2b5c957308f7395cc751ca5730a55315cdb2e48573175d3e5cc76b4b97336e905255b2e616e24cb98f169d2e63c4654b98e76992e62dda44b984f69e2e6833258b98f959a2e63f5648b98b759c2e617d650b98f6d982e63b7640b98a7d9fce63bf65f3984439bce6130e4f39a4f49dce6f3325739841699ce6119a47398fa69ece619125b398bb19ace615124b398b929cce62a2a5339845298ce6134a43398f3b9f4e6c0b25d398f299b4e611e64d3985bc9d4e62cee55398f01994e61446453985f19e4e63c0e593985de9a4e657ba49398a959c4e6183251398f21984e63af6085ca09cc78b4fc7308b92f1cc2b84dc730891271cc774cec730b532b1ccc954cc731d2d274c518e681327a39a94c968e6b5326a3984ee928e6c07272398a86948e690726239b61c908e615ae7c39847b970e63a8e47d8b61cc78b4987308b93a1cc2b84a8732c79321cd60e48873091f3c1cd3a643b595839b7ec9a0e62d6e67d8a41cc329ce07317b7281cc227c8fb160398f16900e63c2e7fd98f8b97f66d9320c66b7ecd1f649fb315273becc329cafb31d4733ecd3a64deb147d984009ef662c465bd98bff9af663ffe4bd9b26c9cf6681b253d9847798f662a4643d98f919f7663dee5dd9845c9b76615c24dd9852a9d7668b5255d984e9997662ba645d985e99e7663ca659d98aa99a7663ea649d98b299c76618e651d984b9987662be641d98f159fb6619025ed9862c9bb663ab24ed984ac9db662b2656d98b1e99b66135246d984f29eb66189e5ad984529ab6685b24ad98f959cb662a0e52d9a0cc98b662a060a22a16cc788cf9b31edb2e6cc77ecd9b30887266cc5454e9b30c7d2a6cc5494665564d98f16913662c4678d98eee963663fba68d98e7b92366117270d98570943663ab260d9909c916a281b36f593facd3a64beb30b7726ac5bd663c5a4f598ed69dd662b1657598bc599d663ca6475986699ed6610165b5984699ad66a6b24b59845c9cd6615c22c78a9acc2004c6b37b1921acc2954fab30c812eacc2384dab363912f245356616e275598f119556639da655984ca915669d327959852a965668332) (ReplayFast.packedGroup 6 0x5b9585e99ae563ca64b958aa99ce563ea6539585b998e56121643958ae59f65618165d958af99b6562f724d9585dc9d656a32255958be299656174645958b529e65613ca599586099a656102608b4a4cac2004e32b1e2d28cac5ffcc32b609520cac2c54fd2b17152f4ac7c54dd2b1637274ac75bced2b1d772b4ac22e4cd2b0ae1234ac2244f52b09d32d4ac574cd52b1dd3254ac794ce52b1553294ac2d4cc52b090b214ac302cf92b17f32e4ac30d4d92b0835264ac58f4e92b178d2a4ad1254c92b0c5d0b6a512564f7278958edd962563bf6689584169225618fa70958ea694256197a08b4b04ac2004812b1e2d3f8ac588cbe2b4d15378ac77749e2b17dd3b8ac7f74ae2b1cf7338ac22e48e2b0ae13d8ac2244b62b09d3358ac574c962b1e53398ac554ca62b1653318ac25cc862b0c0b3e8ac3204ba2b1559368ac7d0418694d15a60a9d456ca2a5515856b9e852ca2b0801228ac78b4f22b08b92c8ac2b84d22b2f3f248ac2244e22b09d3288ac574cc22b1e53208ac554cfc2b16532f0ac31ccdc2b0973270ac3204ec2b0c592b0ad9f94cc2b1dad230ac5edcf42b72152d0ac7cacd42b0c7b250ace6e45c8172158fd5948562dd6621585f59085618367c158f6d970563b766c1584439ef92982b08013a0ac78b4a82b17ff320ac257c882b16f73c0ac22e4b02b0ae1340acbcfc902b0891380ac76b4a02b09d3300ac574c802b1e533ff2c554cbfcb165337f2c31cc9fcb09733bf2c3204afcb0c5933f2c24f48fcb15a90aac5ef9616325be5a5f29af962e624c24a5f2c2004e7cb0b7129f2c78b4c7cb1e2321f2c7754fbcb1e112ef2c3224dbcb0a8926f2d6394ebcb0bc52af2c7594cbcb0c6522f2c5454f3cb2f3f2cf2c2694d3cb17a524f2c5d8ce3cb094d28f2d7394c3cb0ae120f2c5f14fdcb08912f72c274cddcb15d32772c794cedcb15532b72c594ccdcb16d32372c3204f5cb1d412d72c2784d5cb16492572c7e44e5cb09d12972c313cc5cb15952172c76b4f9cb15a90460573963ae26ce58f3b933968b5274e584e9953963ca664e58e9991396a84a78e584a485fc2b1cb08013472c78b491cb16233872d7694a1cb49653072c22e481cb0ae13fb2db514becb089137b2c75f49ecb17b73bb2c274caecb15d333b2d2e948ecb1e533db2c554cb6cb39b935b2c594c96cb15b339b2c31cca6cb0af331b2c25cc86cb0c813eb2c2fa4bacb0c5936b2c25649acb09a93ab2d0404aacb0c4f32b2c58f48acb42d93cb2c2294b2cb09a534b2c7fe42d9d496586009c5963c4651658eea985963c2241658f7b9f99615ae5e65a5d29b99673724e65b4329d996e0ca56658afb99996c8ca46658bbb9e9963c9a5a658ae89a996105a4a658f389c9963e9a52658475989962ec6426586559f1962e4a5c658b8d9b1962c924c6584f09d1962b825465853087e62c8cb1e952232d8294f0cb4fa52c32c5fd415a96865858392196a3c26ca4b832c24b4a0cb1e233032c308c80cb0a233fd2c790cbf4b0a4337d2ccdac29d94fa584009de963be657a585f999e963ca647a58aa99ee962ca65ba58e999ae96156644c4a5d2c7eece74b167b29d2c54acc74b16ab21d2c2dacfb4b0aab33e25769618626da5865893696116275a5ba92956963dee65a58f3b9169615ae79a5af92966962eee69a5b7529269618ba71a584ee946962bee61a58bfa906963d2a7ea584ea97a96439e6aa4b752c7a549d4b60a53b52db294ad4b52a53352c57dc8d4b17f53d52c873cb54b0ad53552dfc14954b1df33952c794ca84952a58f1198a96184642a5857a9f29614865ca59cd4820b2d94b0c012652c781ce94b1d072a52c2c1cc94b152b2252c32acf14b16ab2c52c24acd14b171b2452c53ace14b15412852c29846f0160a5842a90296b48a7f258bfa95f12be4b0c013792c788c9e4b1dd53b92c7844ae4b1e4d3392c57448e4b082d3d92c7d34b64b1cf53592c5d8c964b17253992c5924a64b09e13192c7704864b0a613e92c2dd4ba4b15713692c74ec9a4b0b2b0bb55d4963c5a55258b11994961172452585709e496da8a592584489a4963afa49258b679c49613a651258f29984962b66412585799f89617d20c04af12c79c4dc4b1ef52712c57d4ec4b17d12b12c7d34cc4b1fb92312d3f142e857a258b9896896119a1ef4b512c2dc4944b1dd53912c7844a44b0c893112c73ac844b152b3e12c2eacb84b0a9b3612c7b842bb14c2585d29d096119a3dd0aa12c56ccc84b0af32212c2fa42ff1782586009609616e26825b3e2920962e627025845894096191260259ea0900962a827fc58e9297f162dc26fc58f9e975129f8b1fe93be2c2694120957c5852a97712cf8b0c0123e2dc224f78b2f8104b856f1610026bc58fff92f1617ea73c5a4e294f163d3e63c58ecf90f16da8a7dc58b109771610026dc5a6a29371612ba75c585aa95716677265c58bc59171619a679c5846996716190269c5847096d12938b5ec93c625c7167b524148a8e2c29c4c38b29d90ebc507163ae27ec58b2997b163aa66ec58f2993b1616a676c5851995b162e6666c5853891b1618a217f0bd62c2004b58b1e2d3562c7504958b0a693962c3204a58b6c453162c234c858b1ced3e62c334cb98b178b0ed65b31618024cc58b959d316163654c5863d993167f0230d4a262c95d4190178c58408963162a6a68c5976a92316ae8a70c5afa2943163a1a60c58b06903162aae7f45961a857babe8b6d4537a2d35149e8b095d3ba2c2d54c5d157458e8699d162c1a47458bab9ed16586a17eeada2c54d4c5d16b458b9285922968b1e2339a2c77eca68b088731a2c59f4868b1e7d3ea2c56f45b715d45853482f62da8b6c990f1653516100275458f1695516df4265458ed691516132a794584ea965163be6694585f9925163fe67145b764945163ca661458aa9905163ea67e458b72979162ca66e458605939163d9676458be195916190266458af69191611c271a0bd22c295479695a45a31c9a91618ba4a45b0dc9c9163cb25245bc229891617ea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518d8644986362a82418d8e759fa3614c25e8d8a959ba362ae24e8d854d9da363f22568d85e899a361782468d84e09ea362b125a8db9469aa36109a4a8d8ff78e6e2e51b092d2946cfde43c45628d8ac190a363c7a0ba2be46c3004b91b092d3646c74a4991b0b293a46ce924a91b17bd3c46592361272448d8af282762f11b08012c46c5784d11b17e12446c54e4e11b0c812846c766cc11b179b2046c754cfe1b0b2b2f86c32acde1b0b532786c2bacee1b0a1b2b86c5ccc9de9670d840091c3618027b0d849696c362fc26b0d864092c363aa6730d85a994c362e66630dba8690c363e567d0d858d974365c826d0d8a94934363a521d98ba86c5bacaa1b0c1b277a5943639d6450d8b759e4362a56590d8f959a4362a36490d9c0a8b902e21b09712886c2dacc21b08eb2086c54acfc1b0cab2f06c5f6cdc1b1f3b2706c5c6cec1b15f52b06c5e64cc1b08190aaa518362e627a0d84669683612e26a0d84fa92836d1a20b6ab906c24b4a41b1e233106c20f4841b0c3d063e5f036125a5c0d8a769b036137a4c0db4069d03618fa540d852c9903611b2440d866c9e0362a2a580d85d2930c2d01b1e112406c26f4e01b0c192806c24e4c01b15392006c5e64ffeb0ba52ffac2844dfeb171b27fac22c4efeb0cab2bfac23ace11167f58f1691fd63a667bf58b9996fd63e666bf58f2992fd616a673f58fa994fd63ce663f585c590fd62ce67df5abf2876b2bbeb080136fac78b49beb63353afac3204abeb0b1532fac5c548beb1f153cfad3bd4b3eb1d3334fac2ccc93eb1e5338fac554ca3eb080b30fac542c83eb08353f7ac30d4bdeb178d377ac58f4f1294ef58eb89dbd69a6a0b70ab7ac2004cdeb1d71237ac78b4f5eb17ff2d7ac7454d5eb09c7257ac773ce5eb096f297ac2dbcc5eb08ef217ac2ddcf9eb08b92e7ac2b84d9eb7775267ac2e84e9eb0c812a7ac594cc9eb1d53227ac234cf1eb1e532c7ac2d4cd1eb0cd3247ac79cce1eb1733287ac29ccc1eb178b207ac3164feeb1dad2fbac2044deeb093d27bacba642fe17775840095dd63ae2677585b891dd62c467b75858c96dd617426b75862a92dd6190273758b2994dd612a663758ea990dd63ca67d758aa9975d616a66d758f39935d613e675758ed9955d6189665758b99915d614e6797585e5965d618b269758af0925d610227175b9ea945d62fe2617585d1905d615127e758612979d6157a6e7584ac939d63e527675a53a959d63f3266758a8d919d62a567a758e75969d63fd66a75b12a8322294eb0c5d393ac2774a4eb0aef313ac8ae484eb09833e3ac2794b8eb099d363ac5a943bd14c7584009d1d63c5a5475aeda991d63a2a447584e39e1d63b9e587584b79a1d611de487585bb9c1d6117250758570981d611224075963c9fed6dd925fb584e99bed62ba64fb58ee99ded63ca657b58aa999ed616a647b58b299eed63a665bb586399aed615664bb584b99ced6151653b5864098ed618b243b5b3f29f6d69faa1dacaedac78b4db6b17ff26dad9754eb6b1f2d2adac22b4cb6b0cad22dad58d4f36b15472cdac25dcd36b16f724dac2b5ce36b0c5528dac2004c36b0b7120dade4d4fd6b39b92f5acb904dd6b1f2b275ac5baced6b0c1b2b5ac221ccd6b6335235ac3204f56b15952d5adaf94d56b0c89255ac2a24e56b6cb5295ac2974c56b15f7215adc194f96b6ca52e5ac22c4d0c96cb58eb8932d62daa74b5b764952d6102264b58b32912d62fe278b58f16962d63a6668b58599922d62e6670b58f29942d62aa660b585a9902d63be67f35861997cd62de66f3585c593cd62daa7735849895cd667726735844e91cd62e3a7b358afb96cd6140a6b35b83292cd63cee7335b65294cd63d626864b19ac75c4866b0b713e9ac754cba6b0b53369ac5ccc9a6b08113a9ac5784aa6b17f1329ad89548a6b0a8906445e4d616e259358fdd9a4d618f64935a5d29c4d6dfaa51358a95984d63e5641358b989f8d614c25e3585b59b8d62dd64e3586449d8d63da21570ab1ac2004cc6b08b9231ac2b84f46b08912d1ac274cd46b15d3251ac774ce46b1e53291ac554cc46b0b53211ac594cf86b1d332e1ac562cd86b0ab3261ac5fcce86b0a8b2a1add754c86b7691221ad3f541901783585b8960d63c4668358b75920d63b7670358443940d6105a60358bb1900d6129a7fd598e097f56174a0c88b7ead0f5418014fd58eb89df563ffe57d58aca99f5618aa47d58b6a9ef5615aa5bd599dc9af56141a4bd5b1ea897e2e7ab0a2529eac54f43ab163d58612885d287ab167b3eead2e94bbab16ab36eac22c49bab0aab0aa05d756100255d58ab0875c2cbab080122eac75c4f3ab15612ceac2004d3ab1e2d24eac588ce3ab769128ead2654c3ab0b7d20ead7354fdab0aad2f6ac7774ddab1fdd276ac73dcedab08b92b6ac2b84cdab0891236ac274cf5ab15d32d6ac794cd5ab1553256ac594ce5ab0b73296ac25ccc5ab0c81216ac2ee4f9ab09a90aac57356a0aa6cd5a60a93356a8aa74d5856b95356beaa64d59cdc9135618f678d58b3d96356974a68d58f95923562d5670d58b9894356116260d58b759035615567f5584088b3a2beab080137aad9d549eab08e13baac3384aeab3bf9064059d56100247558eb89ed5616e25b558f169ad563c464b558eea9cd563c225355972098d563e5643558fd59f5562dd65d5585f59b55618364d558edd9d556110e55558408995562bc24555b12a9e5561912595585449a5562fe249558e999c5562e6651558f299855616a6415585699f9563aa65e558bb99b95617164e5586409d956177256558ed6999563a82465585ca9e9563b525a5584f09a95611824a558fc89c9562ea25255ae2a85ddac4ab0ba5212ac5cc4f8ab08cd0664571563c9a6c558b2493156105a74558b9289882a8ab08b9322ac2b8488ab6d453c2ac2244b0ab17c5342ac274c90ab0bb9382ac794c16e550558400981563c5a40558b119fe56162a5f958b8a9be563e2a4f958ebb9de5611725795857099e561122479584e99ee562ba6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1512aa4ec78b4c93b1623224ec7774f13b17dd2c4ec7f74d13b2e41244ed5474e13b1f2b284ed81b439ed609d8572902763eca7f1d8bf097c762e22751cb78ec20642a814f1d85b89dc763c46571d8eea99c761512471d86449ec76174a5b1d84669ac762a2a4b1dbc1a9cc76105a531d8bd198c762f1a431d8aa69f4763e4a5d1d8ac49b476176a4d1d863c82b42ea3b4c752a8ede4d4ca3b2e41228ec7cacf23b1e9b2c8ec7b6cd23b1dfb248ec221ce23b0b873f665447613de611d965c82e3a823b1dd53f0ec7844bc3b7935370ecb9049c3b1f2b3b0ec28ecac3b1dfb330ec221c8c3b1eb5127a5e8762e365a1d9090855c2d43b0c25250ec544ce43b0b4d0bf8548763ffe621da1f6908763d3e7c1d8ecf97076144e6c1d840b930763e6e741d8b179507618de641d860f91076f26a781d9720960763e56681d8f4d920763db6701d8efd94076110e601d85c390076fd9a7fed8a7b97fb611726fed857093fb6156a67ecbbf6c54ac125557ed861282562cfdb33b923f6c5e2cf7db2c792df6c334cd7db08d32af652fb6156a73ed963c94fb611c263ed867088be287db42ad3cf65f7b69ef25ded8af29b7b62f4a4ded9bc19d7b6177a74ccaaf6c2004cbdb15a122f6c2e84190179ed8eb8967b62c4669ed8bff927b6163271edbc9a947b642fe61ed9720907b6196a7eed8f9597bb62dd66eed844d93bb63d3676ed85cd95bb63db666ed8efd91bb6110e7aed84c396bb6170e6aedbf6692bb614b272edb7b694bb6151a62ed8b4690bb6131a7ced8a9b973b62c3e6ced8b8f933b6194674ed8fbb953b614ba64ed99dc913b615c278ed8ac5963b63b1668ed8f29923b62aa670ed8405943b62a1660ed8ea5903b6106a7f6d8b5e97db616aa08b4b7b6d5db49edb095d3bb6c29748ed9576d8ed399db62fae6fcca3b6c2004f6db1d712db6c2dc4d6db1e2d25b6c24b4e6db162329b6c788cc6db426d21b6c2314fadb16c52eb6c231cdadb0b6726b6c24bceadb08af2ab6c25dccadb1dad22b6c22e4f2db0ae12cb6c562cd2db178b24b6c794ce2db0cd328b6c79ccc2db08d320b6c7564fcdb09592f36c58f4dcdb0c7d2736c26f4ecdb15bd2b36c53b4ccdb78352336c5d8cf4db08cd2d36c5b34d4db0c892536c5c94e4db0be32936c5c0cc4db3b330547509b610027c6d8eb8971b698da6c6d8ab0951b298db0a173a36c2c5c9159546d8f16991b62c46446dbdd69e1b63bba586d8bee9a1b63fba486d8e7b9c1b61172506d8570981b61002406d8bf09feb6ea1a5fad8e999beb62e664fad8f299deb616a657ad8f3999eb6101647ad8ea99f452f75b1e2d2dd6c588cd75b48ad25d6c75f4e75b0b7d29d6c7bdcc75b08b921d6c2b84fb5b15e12ed6c5f84db5b081126d6dd434eb5b1d332ad6c2ccccb5b1f3322d6c794cf35b15532cd6c7d4cd35b1e7324d6c30cce35b1db328d6c5bccc35b167320d6c24c4fd5b0be92f56c3164dd5b46ad2756c3014ed5b16cf2b56c7fa4cd5b09a50f1c51ab62aca7aad8ac296ab62d0a6aad8eac92ab6189e72ad8b6794ab62c7a62ad84d290b62855b15cf3e56c2ebcb95b166f3656c5dbc995b0ab53a56c9ee4a95b16eb3256c7a6c895b1edb3c56c77ecb15b08873456c2e1c915b08013856c75c4a15b0b713056c588c815b1e233f96c2c64be5b79353796dfb349e5b5a2d3b96c7c04ae5b08813396c7a448e5b16f13d96c5404b65b08673596c22e4965b0ae13996c2974a65b33b93196c562c865b1d8b3e96c2e2cba5b1e533696c554c9a5b0b533a96c79ccaa5b1db33296c5bcc8a5b0a733c96c2f2cb25b0be93496c3164925b73d53896c2e8ca25b17e33096de0d4825b17633f16c2334bc5b0c893716c5c949c5b15153b16c2294ac5b09a53316c559c8c5b16853d16c560c3ff15a2d84009a8b63ae24a2db7e69c8b62ac2522d8bf0988b61022422dba869f0b63a665c2d85999b0b62e664c2d8f299d0b62aa6542d85a9990b61016442d8a859e0b61716582dbfe69a0b66772482d84009c0b63c5a502d858a980b62e2a402d8f8a907d2ff9b0ae12fe6c75dc5da96fcd840093f363c5a77cd851495f362c5267cd8f1491f3612527bcd852396f363a026bcd866b92f36117273cd857094f36102263cdba8690f363a667dcd8599977363ca66dcd8aa9937363ce675cd8619957362de665cd84ac91736126279cd85e2967362aca69cd8632927362ff271cd8a8a94736134a1dd6b0e6c2244839b0b6504ac5fb36125a5ecd8f119bb36959a4ecd8a769db36137a56cd863e99b363e7a46cd8bb19eb367a825acd8bd29ab36159a4c4ca566c788ce59b173d2966c59a4c59b0c7d2166c56f4f99b17632e66c2c94d99b15152666c28e45b4174cd8f119533639d664cd84f5913362a5678cd8b559633613f668cd854398532919b64090a7c5c336f0b216d4a866c75c4c19b158b2066c2e2cfe9b1e532fa6c2d4cde9b0ad327a6c5cccee9b08c12ba6c55442fe1674d85d091d362b2a7b4dada285b52b69b63913c2c5ad3618024b4d84969cd363c46534d8b9598d3618f6434d8bbd9f5362a825d4d8a769b5362a324d4d84aa9d536137a554d859c9953610ba454d8acd9e5363b36594d8ea19a5362a56494d85959c53613f6514d8f83985365b720c7ca0a6c78b4fc9b16232f26c274cdc9b15d32726c774cec9b1e532b26c554ccc9b0b532326c562cf49b15cb2d26c7e2cd49b16cb2526c76b4e49b33b92926c76a4c49b15fd2126c7fb4f89b628d0ae15713641522e40b626de4d473714c4d8ea182a4ae89b4fb1056b5513616e2644da618911367a82784d8644961361092684d8f9e921361712704d8a8a9413618fa604d8ab8901362c727f8d847597e362f326f8d865585c6a9f1b17b93bc6c553caf1b44d133c6c32c47419478db3869ee36f91a5b8d84009ae3618024b8d8eb89ce3616e2538dbc9a98e362fc2438d84089f63619025d8d8ea99b63616a64d8d8b999d636ea1a558d8bf8996363e56458d85449e6362e56598d8fb59a636cf8a498d8b989c6361162) (ReplayFast.packedGroup 6 0x1fc93481c223492072e413881c7caca20708873081de4d48569410385b89f80ed0061e22af01c5ffcdc071fff2701cf164ec0747fd0acf5580e1802660384969180e3c467a038fff9680e2efa6a038fbe9280e154e7203844b9480e173e62038fab9080e2ebe7c038fe19700e3f926c0384469300e3a0e7403b4329500ed94a640386559100e16427803840c9600e2e361798b401c58b490070a2d3801ccefca0070ba53001c5e944e01400384ea9fff63daa5ffd862a9ec62dffb172b27fed9bf4a6b977fd851d95ff63bf667fd8443917f28ffb1fff3dfec294cb7fb08530bcf5aff62ca64bfd8ea99cff63ca653fd85a998ff613a643fd8b999f7f68b525dfdbff49b7f611720996a6fec2dc4ebfb1e232afec5634cbfb1d8d0416517f63c4679fd8fff967f63baa69fd8f08927f63c5e71fd850f947f63d6a61fda5a2907f62cfa7efd8f3e97bf6137a6efd8ade93bf65ed22bdcbb7ec7ffcadfb1d0d0bcf59bf67f020c00a37ec3034f5fb52fd2d7ecfc3cd5fb6cbd257ecbcfce5fb08b925d054bf63be662fd85f990bf63ca67cfd8aa9973f658026cfd8605933f611c274fd8aca820d2a9fb0801327ed7df489fb0a5d3c7eccee4b1fb178b347edcfb491fb0cd3387ec22e4a1fb08d3307ed771481fb0c813fbec565415a95f7d84009bdf63c5a4f7d84ea9ddf63daa577d8aca99df69a8a477d86409edf6153a5b7d8b299adf63aa64b7d8f299cdf616a6537d866598df61796437d915c82f0afafb1e532ebec7d4cdafb0cd326bec562ceafb15cb2abec7fcccafb09cb22beccee4f2fb1dad2cbec8ae4d2fb1ed524bec2a741785717d8400945f61862617d8ed8905f6e8fa7e7dacde979f62e666e7d9674939f616a6767d840c959f63aa6667d8ecc919f619027a7d8f94969f62b2a08c0b53ec200494fb0c01393ec7844a4fb1653313ec74cc84fb0c813e3ec7504b8fb1661363ec204498fb0b213a3ec75c4a8fb0b71323ec5fc488fb0a893c3ec5784b0fb59bd06445a1f63c66487d8a999c1f616a6507d8669981f63ba6407d84e59fef68b525fbd8b728770adf7b080127dec78b4ef7b16232bdec7ffccf7b0ad523dec5654f77b0c812ddec254cd77b08d325dec554ce77b0cd329dec542cc77b098b21dec5e2cfb7b33b92edec2f74db7b17dd26dec228ceb7b08b52adec20442e9965bda0e2916f62a6279bd85dc87fe2b37b0ba53e2a5a6f63c5a49bd8bff9c6f62ca651bd8ba9986f63ca641bd8fa99faf613a65ebd85199baf610164ebd85259daf63ee656bda2d499af618e246bd8bae9eaf63aca5abd85769aaf6b48a4abdb8d09caf62f7252bd8b188bb52c57b17e1215ec2044fe797cbd862a972f614aa4d44b65ecfc3c997b69190f6a5d2f6100254bd852e992f6677244bdabe29e2f62b1658bd8bc59a2f63ca648bd86699c2f63be650bd8469982f615aa40bd8aca89be2fe7b08012f9ec75c4de7b1df3279ec7fccee7b1e532b9ec7d4cce7b1653239ec74ccf67b09332d9ec3204d67b17f1259ec214414e1733d851194cf6aa7a0c22b19ec78b4867b73ed3e9ed16a4ba7b1dad369ec574c9a7b27a53a9ec2bb45c15553d8600994f6125a453d8eea9e4f63c22593dbf6e9a4f61206493d84de9c4f62f3a513db622984f618fa413d8b609f8f6117a5e3d8fac9b8f62cc24e3d8e90854e2ec7b08012b1ec2754cc7b2d3f35d0518f63ae27a3d85f8968f62f2e6a3d84e49da42947b1e53391ec74cc5829523d846c8f222c47b1dd5211ec2dacf87b0abb2e1ec26ecd87b1e07261ec79c4e87b082d2a1ec288cc87b15750aa6510f61136783d85cd960f63db6683d8efd99772907b14ed381ec2cac10f5503d8f11980f616d6403d8bad9ff763c0e5fdd8f389bf7614464fdd857c9df763dc61f24abeec74743b5967dd84088d6a28fbb43dd3deec5454b7bb16db35eec576c97bb0b2b39eec5aaca7bb373931eec5eec105943dd85b89f7763c465ddd8ef19b7762e4a4ddd84169d7766e820c88aaeec54942a2965dd8ade917762f4a79dda52e9677618fa69dd93248545293bb0a2338eec7b8c2a2951dd8fc4879c2c3bb14f320eec554c17e57edd849697b7618f63bf4b76ec28ec9dbb1eb525a25db763a1a56dd8fff99b76144e46dd840b9eb762c5e5add95809ab7691924add8b299cb763aa652dd846998b76121a42dd8bcf9f3763ca65cdd85a99b37619a64cdd84f79d376199654dd85e5993762f166a5ca26ec7d8c174578dd85b8963763baa68dd8f08923762dd670dd851d943763b7660dd9ea09037619127f5d84da89da2bebb17250a8a5bd7612e24f5da5d29dd7616d6575d847599d762a56475d86559ed7612565b5d8b8d9f572d6bb092d25aece6e4e6bb4acd0a7654d762e56635d858d90d7618f67d5d860097576125a6d5d9cdc8f3529abb1f993aaec3004aabb0b7132aec546c8abb171b3caec54acb2bb0cab34aec24ac92bb08eb38aed9f14a2bb157130aec5cc482bb08b111545f9763db67160af2ecb254a4b96e5d866a939762b0a765d862a959763ea2665d8ed69197613fa0c74bd2ec55c4b4bb08b111d45a9762fea21b8a52ec56f4e4bb17a50e9c54976823a625db04e909763c5a7c5d8b119717680ba6c5d8abe931763afa745d9720951763e56645d8b75911761836785da42e96672b0bb1d33342ecb8e48b51485d8f729c17611ca505d960a98176794a15c2a02ec7ffcff3b549d2fced5674df3b1ec927cecb054ef3b1d332bcec5ccccf3b1e5323cec2d4cf73b1df32dcec202cd73b168b25cec754ce73b0b8b29ced57b4c73b3f0f21cec5fd4fb3b2df92ecec5654db3b16d526cec54d4eb3b519116a7556765c82659d8f95916762dd6799d860d96676c66a699daaf6926768b52719d84e9946763ca6619d8e999d432833b08013f4ec7b24bd3b0b65374ecb0549d3b1d333b4ec5cccad3b1f33334ec794c8d3b0b533d4ec7d4cb53b1e73354ec77cc953b1d53394ec59cca53b55ed314ec3164853b2df93e4ec2564b93b67f5364ec7d04993b0c550b6a5d2763a9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae12209c7bdcf3c5781384009604e3ae268138f169204e2c4670138bff9404ef3c660138bf09004e16fa7fe3859697f8e115a6fe38f7b93f8e117277e3844895f8edd9267e384e991f8e3ba67be38f2996f8e16a66be38b2992f8e3a6673e38b2594f8e190263e38bf890f8e2eba7de38aca9778e184a6de38b6a9378e10aa6fd8baf1c2004abc71d7132f1c25848bc71f2738f15e78e100259e38eb89a78ee3c649e384b08b252e3c7080128f1c75c4c3c7156120f1c2004fdc71d712f71c588cddc717e12771d6d8cedc708b92b71d16a4cdc76ec92371c274cf5c715d32d71c774cd5c71e532571c554ce5c70b532971c594cc5c708332171c74ccf9c70b732e71c2bccd9c715cb2671c5b4ce9c70ab32a71c78ccc9c70c812271c5fc4f1c715952c71c2144d1c70c252471c5ec4e1c708c12871d9364c1c715892071c54c4fec709a92fb1db514dec7239927b1c238ceec70bb92bb1c3154cec70ba323b1c5b54f6c716a5126f56d8e10026b638eb892d8e16e273638f1194d8e3ffe63638eea90d8e3c227d63a2319758e3e566d638fd59358e2dd6756384439558e130e6563a4f49158e8a4679638fa69658e2d9a696384669258e2ec6716386449458e3ec6616385449058e2e4a7e638bf89798e3a666e638b999398e3ca6766385a99598e1466666384059198e2d167a638ea99698e19026a638af09298e3a8272638aca9498e13c26263a3119098e3f227c6385389718e3fea6c638bbb9318e149a74638b019518e2c6a64638b1e82f8a88c715073c31d0664b0c754c33431de08c90c70a233831c540ca0c717773031cb0d480c71cfd3fd1c59dcbf47095137d1c75946c714fa384009de8e3ae257a3854899e8e2d2247a38f489ee8e13225ba38a809ae8e156a4ba3a6d19ce8e3f4253a3bad198e8e2f6243a384339f68e3c665da3845c9b68e15c229a8a6d1d240c134d75a38f169568eaa3a65a3b1309168ead4679a384d39668e2ace69a38fb09268e2f6271a385199468e3c6661a38f299068e16a67ea3857997a8e3ba66ea3844893a8e2cca76a3b17095092ad47551d3351c269c8d4717b13d51c58ccb54715533551c7c2c954742a33951c7caca5474c313151c23348a4542a38a839f28ea9865ca385119b28e13ce4ca38e7e9d28e3d2a54a38ffa831d2c9471e232251c221cf1470b872c51da48c2ec568a38be69228e560a70a38b759428e6dea60a38f959028e18f639b8bf91c2dc4be470c893791cd1ec9e4735a110305dc8e2ec657238ade99c8e152647238ea19ec8e18fa5b238b9e853b2d6471d252591c7934e64716492991c20b4c64733690ef550c8e18627d238b189748e139e6d2399ab9348e3f724fc4ba91dc3e43c4555238fe49948e51b61f96a291c2e1cf24778352c91c5e94d2470a431efc5248e17ca71238ff29448e142a61238be49048e3f927e23946d9788e139a6e2384cb9388e2b4e762395829588e13ba662391418efaa8c470b713d11c788cb44716eb3511c2fac944708873911d208ca447443d3111c3224844716cd3e11dad142ec55c2385b59b08e29d64c238a959d08e2d5654238fdd9908e2e0e442385839c192f04709972c11c7fd4d04754c30bbb5208e887a7834b811c788ca04709fb3011c57ec80470bfb3fe1c54acbf870b2b37e1c32ac9f8717073be1c5aecaf8709db33e1c2eec8f876d430bb15ef0e150a5bc384c29d322d7870b7125e1c2f24e7873a21366254f0e125a63c38bb490f0e17d27dc3859c9770e3a3a6dc3a41e8766a9b8709fb3ae1c57ecab87152b32e1c2cac8b8737cf3ce1c5a6cb387173d1e8c5a70e3c5a49c38f769c70e2fda0a98a8e1c5ffcc3871fff20e1c257cfd87155f2f61c2c9cdd8717272761c545ced871d172b61c56dccd87172f2361c7cbcf5871d6f2d61c2dbcd5871d1f2561c2c7ce5871f9f2961c217cc587159f2161c757cf9870b452e61dc30cd98717ff2661c5ae4c18574c38fa6820b2a987092d3261d066489870bad3f6e5e30e13da0b58ac61c78b4d1870a9d2461c5c742da970c38bff9430ec68660c3860882c3a8187092d3fa1c7b74be870cdd0a765bd0e14464f4386119dd0e2c0657438b2185d8ace87165323a1c754cf6871e532da1c2d4cd68709d325a1c5ccce6871fe129a1cb054de0963438bec9850a868727793ea1c5654db815d43b5e0916a2da871e2326a1c7754ea8717a52aa1c2c4cca870c4322a1c5454f287082d2ca1dfb74d2871d250aa65250e18aa71438bf49450e6b920898b0a1c24b482870b193f21d690cbc871edd3721c33749c8714ed3b21c31ecac871f2b3321c5bac8c872b053d21cb1d48d055a438bff9a90e84864a4385649c90e13925243b48182d5ac487152b05b55090ecf067c4385fa9710ee0866c43ba219310e3e564682ba21c5ffca88715073221cb904888741993c21c288cb0870b573421c240c90871ff505f75c10e560a50438e759810e2dd6404384f59fe0e2a565f838f959be0e2d564f838f039de0e18f6578385439c192cf0717ff23c1d640cf7070b572dc1d740cd707658325c1cac14e7071ceb29c1c5bacc70709eb21c1c54acfb071f2b2ec1c5aacdb071e0726c1c31eceb070a872ac1cb1d4e0c9658386009160e3c5a7983a0019660e58ea6983b1419260e15aa71838f8e9460e982a6183a3419060e3e567e838b9597a0e16366e83bd6293a0e833276838aa095a0e2cd26683840c876628d071dd53d41c7844b50716eb3541c28ec95071dbb3941c221ca50709b5208158a0e100242838f169f20e2ffe5c8384ca9b20e3d2a4c838aca9d20e17de548386409920e2ca6448384a99e20e2ea658838f299a20e2aa648838fa99c20e13a6508385199820e1496408386199fc0e2de65f038fb99bc0e8b524f038bae9dc0e117257038b3299c0e3eca47038e8e9ec0e2e3a5b03844e9ac0e2dee4b0386389cc0efdba5303b2de98c0e3e5643038f249e372fa070be905025740e3ae26d038ff99340edd9275038fa99540e3eca650384999140e18e2790384a49fcf2b207) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154129f9c2064c7e71d2121f9c8444fbe71f292ef9c59a4dbe76b4d26f9c53b4ebe70ba52af9c5e94cbe709bd22f9dd334f3e70c892cf9c2a24d3e7081124f9c75c4e3e71e2d28f9c5fc4c3e72ed520f9cd404fde71d332f79d4334dde71e532779c76b4ede70ad32b79c202ccde7168b2da651bce3e867af3a17996bce95e66af3a481903ca95e71fff3979c255ca5e777fd3179c7cacdff942f38ad89f3ce81e66cf2ae79c29a42a816cf38eea933ce3c2274f3bbfe953ce3e5664f3863d913ce2a0e78f3a0cc963cee0ca68f38b83923ce2a5670f3861d943ce13f660f38f5a8ade281e74cb33fb9c7a84aae55f738b34999e2dee71d4127b9c5654eee716512bb9c2304cee71f292df851dce10027b7384e996dce3ba66b738f2992dce16a673738b2994dce3c66637394828320286e717ff3eb9c77ccbae70a4b36b9c5d743da94d738fe29d5ce18a251c4aab9c2004cae70c0122b9c2dc4f2e71e2d2cb9d8984d2e76c9324b9d48cce2e75b3328b9c7cacc2e716eb20b9c7a6cfce71edb2f39c77ecdce708872739c261cece70b872b39d27a4cce745232339dfb34f4e752a32d39c32d4d4e708cd2539c5b34e4e71fbb2939c7d84c4e70cc12139cf504f8e70c892e39c54acd8e731572639d6fc4e8e70b252a39c7cf4c8e70a892239c781cf0e708212c39c7ca4d0e70c692439c5454e0e70be32839c308cc0e708a52039c73f4ff671e832fd9dbaccdf6709c927d9dfaccef6743b32bd9c58a4cf67092923d9c775cf7671e372dd9c275cd7671ff925d9c7fd4e767095129d9c2bccc7673ae9053850ece9f467db38eb8976ceeb666db3b0d9936ce2be249b2bad9c75c4ab67162332d9c2a348b6716ef3cd9c563cb3671ff534d9c7a544fd149b38eb89c6cecfa651b38a78986ce8c7a41b3840899f4afd670a852f59c2614191d6eb38b4b93ace2f2e76b38b2b95ace134e66b3842391ace14ae7ab3a26496ace3d2a6ab3b65992ace2d9272b3960a94ace6a0262b38e9990ace2ea27cb38f29972ce15a608c0b659c2044f1654cb3b6499d2ce2f3254b38fcc992ce103244b385348c55af1670b712c59c215cd16778332459db24ce16752332859c295cc1671e952059d6cccfe671f2b2f99c5bacde6752a32799d148cee6741332b99c2334ce6708212399c3224f66716e118ab56cce18026b33849692cce18f673338a8394ccea6ba6333a0cc90cce14467d338611974cee0ca6d338f0e934ce2e7a75338501954ce2e0e65339088914cee04679338a95964ce10326933863e924ce1536713398ab944ce18726133866085762826708013f19c75c4bc670b713719c5bac9c676bfd3b19d148cac670c813319c23348c671d413d19c3224b4675bf13519d132494670a893919c7ca451715233aa61988ce3e56423384c39f0ce93d25c33a2919b0ce119a4c338b669d0ce7a8254338592990ce3e7a44338b0182f8af06717e1176a560ce9faa26f8b419c2064142148338f719c0ced0ca0a22a819c2004c06708b92019c2564ffa71d592fe9c2d04dfa7163d27e9c5624efa7178d2be9c5f54f12967d38ad891f4e3f427bd3bf0996f4e2d6a6bd3baea92f4e100273d38f1694f4e3c4663d3b26990f4e162a7dd38b8a9774e3e2a6dd384809374e160275d38b969574e195a65d3bd699174e3fea79d38ad79674ea98669d38f959274e3d3671d38f6d9474e3bf661d384439074e170e7ed3a29197b4efd9a6ed38fa693b4e3f7676d38bb195b4e2a5666d38b0191b4e3c0e0a22bd69c75c4b5a70ad53569cc95495a71df33969c7fcca5a70b533169c794c85a71f533e69c282cb9a72c013669c24cc99a70ce13a69c29c4a9a71e89041a5934ed32644d3976a9e34e100258d38eb89a34ec4c248d3b6499c34ea6a650d384e99834e2ba640d38f299fd4e2aa65f538b299bd4e3a664f538b699dd4e190257538bf899d4e3a8247538aca9ed4e10a25b5398ab9ad4e11824b53840c9cd4e3e521d98a9a9c2244c6a7166521a9d754cfaa71e5336895754e3ae26d5385699354e146675538ef99554eb0a6655386389154e2f6279538ffa9654e9ca669538bf89254effd2715386289454e3e5661538a839054ea9867e53a0cc9794e14466e538a818263a9ca708013b29c2cccaca717333329c554c8ca70b533d29c76ccb4a716f33529c754c94a717733929c3204a4a71d413129c565484a716513e29cc55cb8a708193629d602498a70c8f3a29c313ca8a70bb93229c201488a717f93c29d630c17d1585384009a14e18624853a1c99c14e166650538b999814e2aa6405385a99fe4e18665f938ea99be4e2a624f9386409de4e3a8257938aca99e4e62ae4793840c9ee4e3b325b938f949ae4e11824b938ed89ce4eec7a53939ed998e4e18aa7c10a1c9dffa4fb271f2b2ec9c31ecdb27150726c9d0664eb2770652ac9c5cf4cb2734eb22c9c7c1cf327747d2cc9c2cac1035699386009264e1042719398ab9464e14d26193b6499064e3f327e93908897a4e19826e93a95193a4e3e567693863d95a4e2a0e6693b62291a4e14467a93861196a4ee0ca6a938b9e92a4e140672938b8394a4ee04662938a9590a4e18fa7c93854d9724e187215d8b649c546c99271d1b3a49c2c6ca927152b3249c2cac89271f2b3c49c7eecb12717073449c561c9127169b3849c7b6ca1271dfb3f665824e3e927834a049c24b4fe2715b32f89c2bccde270a052789c5da4ee270be92b89c7664ce271d1d1baa51c4e10027b138eb896c4e13a66b138ee992c4e3ca6731385a994c4e2ca663138e9990c4e3c667d1386409744e91e217f0b689c20049a27092d3a89c594caa271d333289c32048a277fe93c89c7504b2271f2b3489cc55c92270b1b3889c541ca22741993089c2064822725bd10885f84e10025e138f169b84e2ffe4e138b5a9d84ee8265613858a9984e2e2a46138f639e84e16025a138b969a84e195a4a138ebb9c84eff9a5213845c9884e112242138ee99f04e16a65c138bf99b04e2c964c138bae85b52e82775e32a09de04cc827) (ReplayFast.packedGroup 6 0x1dd33775c794c9dd715533b75c2d4cadd716533375c302c8dd7763d3d75c3204b5d70b5533825abae8b524aeb8eb29cbae102252eb840098bae3ae242eb976a9f3ae586a5cebb8759b3ae3ca64ceb8b299d3ae3a6654eb8640993ae2fe244eb8aca9e3ae10a258eb861a9a3ae14e248eb959c8302ae1d71d712875c7ffcc1d70a332075c202cfed7168b2fb5c29c4ded70a3527b5c7a241499776bb7de87b52aed7756b0b2f59dae3c5a476b8b119edae3ffe5b6b8abe9adae3afa4b6b85be9cdae3d46536b84d198dae3e4e436b858b9f5ae115a5d6b8ecf9b5aeaad64d6b85af9d5ae2a1a42f2aab5c5e14cad70c0d22b5da1f4f2d762bd2cb5c29c4d2d717e124b5d29ace2d753cb28b5c5b3cc2d7766b20b5d16a4fcd77f052f35c5b94dcd741492735cf6a43b85766b84e9959ae3ba6666b8f29919ae16a67a6ba0a4969ae2d966a6b84b28770a94d71d713935d31aca4d75bc53135c759484d716893e35c5834b8d745a93635c9e942fdd4c6b90299d1ae2c1a17eeaa35c2004c8d70c012235c75c4f0d749ab2c35c5e14d0d70c0d2435d2eace0d70c712835c5a44c0d775d52035d76acff57463d2fd5c2084df570a5527d5c78c4ef5715412bd5c29a4cf571d9923d5c7fa4f7570b4f2dd5dd2f4d75762bd0f6a52eae146673ab849994eae3ca663ab8fa990eae2b167dab8ff98fc3abb571d7136d5c588c9b57463d3ad5da6acab570a8d32d5c26348b5708f13cd5c2bc4b3570b23237e5a6aeba0654fca4d5c7ffce3574cab28d5c2fd4c3576acb20d5c289cfd5708172f55c58bcdd570c1f2755c5e7ced5717e12b55d740ccd5740032355def0cf5571e2d2d55c7ffcd5575cab2555c7c74e5570b552955d3114c5571d652155c7834f957633d04f7572ae3ffe6cab90299dd22995746f33a55c2a7ca95716a73255c7abc89570c973c55d4f2cb15709cf3455c2a14915717e13855c2004a1571e2d3055dccac815762bd3f95df72cbe5740033795c21549e571f1d3b95c2d54ae577ac53395da6f48e5731573d95c3204b65708193595c2384965708113e155ccae3fea532b840f98cae1022432b84009f4ae18025d2b8eb89b4ae125a4d2b976a9d4aef856552b860c994ae1032452b8b4c9e4ae29da592b8aa09a4ae39da492b8b9e9c4ae3a82512b8f60984ae2a3a412b86409f8ae39fa5e2b84419b8ae2ca64e2b8ea99d8ae2c9e562b8f29998ae16a6462b84e99e8ae3d665a2b84799a8ae2e664a2ba2d49c8ae2f52522b8bf8988ae3aca422b8628853e2f85708012e15c3004d8571d712615c2dc4e857092d2a15c8444c8570a692215c59a4f0570c692c15cc55cd05714ed2415d99e4e057164f2815c7c84c05709bd2015c2174ff971d432fe5c2e94df9774cd27e5c3224ef970a892be5c5fc4cf971d3323e5c5cccf7971e532de5c2d4cd7970ad325e5c754ce7976f73064054f2e3fd263cb84d290f2ebee62110bee5c2004bb971e2d36e5d8af49b9740033ae5c2b54ab97159532e5c26548b970c813ce5c594cb397095334e5c5d4c93971e5338e5c554ca3971f5330e5c274c83970a333f65d0dccbd970c333765c5bcc9d971f733b65d16a4ad970c713365c5c748d97089d3d65c5994b597432332de5ab2e17ea4acba96598b2ae597150d064b54b2e2a1a16a6b165d33248597150d054f5f32e2c9e5ccb99ab8273ad9971dfb2665d622ce99709bd2a65c3064c9970c7d2265c8444f1971f3d2c65c5b64fcb968cb8f119232e2a3670cb858d9432e2a5660cb8f959032e2b367f4b8fdd97d2e2e0e6f4b8efd94d2a9e971e233ba5d4d74ae971f2b33a5c2e6c8e971dfb3da5c221cb697654b35a5c546c9697152b39a5c7eeca697588b31a5c26f486970c193ea5c31f4ba971f3d36a5cf5049a977e5d3aa5c5d8caa970ba5291e5952e1802454b8bcc9e52e3f32594b986a9a52e1032494b85349c52e2cf6514b8aa09852e2d560aaaa0a5c7ffcfc971dd52f25c7844dc9716b52725d192cec9709572b25dbff4cc971f2b376e5192ed9267a4baa8e9692e2d2e6a4ba6599292e3d42724b8fff9492e2f2e624b8b2b9092e134e7c4b84239712e10ae6c4b8bab9312e2aae744b846b9512e9966644bbf859112ee716784b8b649612e3d92684b8f729212e15ca704b960a9412ee7da604b8e999012e11667f8b99dc97e2e3ca66f8b866993e2e3be6778b840595e2e2d16678b866591e2e2f967b8bb52e96e2e2fc26b8b9a8092e2e5daa5d9cb9c5c2004a7170c0131c5c2dc48717468b3ec5c2954bb170c5536c5d422c9b175dc53ac5c7cacab171d5532c5c5bac8b170c1b3cc5de474b3176bfd34c5c59ec93170c8138c5c5aaca3171d4130c5c2aac831744c93f45c5504bd1708193745c2c849d171d213b45c8444ad1759bd3345c7ca4f3e5468b84089ea2e2fc25a8b976a9aa2e85164a8bbc8e9ca2e3e56528b8b9598a2e2af6670aa145c2004f9170c7b2e45c59ecd9171f2b2645c5aace9176bfd2a45c2aacc9170c812245d582cf11733b92a855622e3d36688b8f6d9222e3bf6708b84439ad72a117172b3045c31ec8117157b3b855fc2e2d0a5f0b8ac29bc2e172e4f0b99ab8765aee174ff32b85c5f84ce1708012385c2044f6172ed52d85d582cd61733b92585d542ce6170c812985c594cc6171d532185c794cfa170b532e85c77ccda170ccb2685c2f2cea1722b936055542e1802650b8eb89142e3a82790b8aca9642e8992690b8aa09242e2daa710b840c9442e3be6610b85f99042e42227e0b8f299782e2aa66e0b8f949382e3a66760b8b699dd32ac1708013305c30048c17178b3d05c334cb41708d33505c320494171d413905c5654a41744c93105c5504841750cd3e05c2064b8171f2910885b02e3c5a4c0b84969d02e6772540b8b6a9902e2d2a440b84ca9e02e3b5a580b8e8e9a02e29da480b8b349c02e2e7a500b8ecc9802e2a3a400b8ff49ffce39fa5ff385cb9bfce3b0615c2a7f9c3004efe70b712bf9c24b4cfe70a5523f9c3154f7e75dc52df9deb14d7e71d5525f9d1324e7e7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe32a7dc5834150564fb8400913ee3c5a78fb8fff963eea3b668fb8514923ee2c5270fb8494943ee148e60fb8ed3903ee2fae7f7b8a9b97dee3e6e6f7b865b93dee3b6e777bb5bd95dee3bae677b854291deeb6f67b7bbab5821dab6f70c0d20bd5adee18024b7b84969cdee3fd2537b84d298dee4222437b85349f5ee2cd25d7b98ab9b5ee3a424d7b9be79d5ee2a56557b856d995ee13f6457b8a8a9e5ee15b2597b8bac9a5ee2db2497bba919c5ee18fa517b8f95985ee137a3ce8a0bdc75c4fcf70b712f3dc57e4dcf74ddb273dc30c4ecf716312b3dd34ecccf71f2b233dc216cf4f71e5b2d3dc31ecd4f70879253ddb4ece4f74b3b293dc275cc4f74d73213dc5fc4f8f71d332e3dc2cccd8f708b3263dc794ce8f715532a3dc334cc8f70a33223dc23ccf0f716f32c3dc5f2cd0f70a71243dcbce4e0f71f91283dc78dcc0f7160d203dd5cecff7708912fddc5784df771f6127ddde6ecef7717072bddc7c1ccf770c8723ddc2a1cf777152b2dddc2cacd7770cab25ddc5aace77715eb29ddc2b6cc77709fb21ddc206cfb771d9b2eddc326cdb7709eb26ddd66f4eb7765dd2addc3224cb77366922ddc74942c9179bb85b8966ee125a69bbba5d926eecd7671bb8644946ee174a61bbacde906eeccf27ebb8ff597aee175a6ebb8a9593aee153676bb856d95aee13f66b5cb35dc73ac8d770aeb3d5dc7bacb577152b355dc2cac95770cab395dc2a6ca5770adb315dc27ec85771d9b3e5dc326cb9776b5d365dd9774997709bd3a665d2ee3c4654bb8e92992ee3c9a44bbb5919e2ee2c9258bb8fa69a2ee3bd648bb8bf59c2ee2ec650bb8595982ee195640bb8f9e9fcee2db65f3b8afd9bcee13364f3b863e9dcee137a6b5cab9dc588cce771665239dc7594f6771ff92d9dc2de4d67715833ded52cee1802733b8f1294cee18d2633b8b7c90cee3b327d3b8560974ee10323156b69dd78ec3ae14d3b8eb89d4ee2dd6553b860d994ee3db6453b84439e4eed996593b8fdd9a4ee14f6493b8a959c4ee1956513b852d984ee18b6413b843c9f8eec4765e3b84e99b8ee3ba64e3b8f299d8ee16a6563b8e99998ee3c66463b8bf89e8ee14e25a3ba6b99a8ee3f224a3b84eb9c8ee3c4a523b863485be2c4771d71211dc588cf8771e232e1ddb76cd87717f1261dc74cce8770b332a1dc22ccc8771e53221dc554cf0770cd32c1dc23ccd07716f3241dc5f2ce0775bdb281dc7d84c0774c31201dc2e94ffb715152fedc2f14dfb71e2527edc2c94efb709d72bedc5d8ccfb70b7923edc5f8cf7b71efd05d156f6e2c466bdb8f1192f6e112273db8af094f6e2cca63dba21e90f6e3ff27ddb8bb19776e2b0644dcb6edd11f416e14ddb86389d76e146655db8f199976e3ca645db85a99e76e3a6659db85799a76e3ba649db8bfc9c76e2cca2b56a8edc7754c3b71e1120edd746cfdb71fbb2f6dc21ecddb70c7b276dc29ecedb7167b2b6dc54accdb70b2b236dc7cacf5b70cab2d6dc5aacd5b71eab256dc2b6ce5b70c3b296dc31acc5b7081b216dc766cf9b71d5b2e6dc5bacd9b70887266dd2d14e9b70c5b2a6dc2aacc9b71eb5226dde66cf1b768db2c6ddd754f6b568db84009236e3ae270db84409436e152260db8b489036e142e7f5b858b97d6e2ace6f5b854293d6e2f62775bb3ad95d6e181a4baab3addab2c8eb746f3064b5ed6e3ae25b5b8b119ad6e8c7a4b5bbcad9cd6e151a535b84c698d6e175e435b8b0f9f56e2e3e5d5b84789b56e15e24d5b85919d56e2fc2555ba37e9956e8596455ba37982a7af2b76b1b3e2d5656e2c46695b8f119256effd2715ba2d49456efe0a615b85999056e11667e5b8af09796e2dca6e5b8aa99396e19a6765ba21e9596e9046665b85159196e2f967a5b8bb19696e3a9a6a5b8fb19296e3e7a725b85d19496e18fa625b8ac19096e197a1512be2dd866cb8b70bf5362dc303498b746f33a2dd7a6ca8b7799b322dc273c88b717e13c2dd2ba4b0b7639b342ddf66c90b70c31382dc58c4a0b75f9b302dc794c80b70ad33fcdc5784e2f95f9b84009be6e18024f9b8eb89de6e16e2579b8b2999e6e3a66479b86409ee6e2fe25b9b8ea09ae6e15124b9b98ab9ce6e1912539b8e90966f2c7371df321cdc794cd4f97d9baacd9766ed4fa6d9bb2cd9366e3ca6759b851985ec2ab37081123895966effd2459bbf829394af3370c012ccdc7844d3376d2324cddf584e33716b128cdc2c841421619ba74d9066eead67e9bb34d97a6e150a6e9b84c29f32a9d371785334d5da6e2ec6569b8af0910f2cd3762bd234dc5f84f53708012d4dc788cd5374ae9254ddbc6ce5374bb9294dc794cc53709d3214dc28ccf93745a92e4ddffa4d9370811264dc29c4e9371d652a4dc5cccc9372c35224dc5784f1370b532c4dd10f4d1371d53244ddd8f4e1371763284dc3204c1373db3204dc2d54fe371f632f8dc2144495d6f1bb5dc93c6e1466771bbff495c6e1022671b863891c6e16667b1b8aa996c6e18661530b58dc200496371d71398dc78b4a6371fff318dc2c54863717153e8dc7c54ec355d1b84009b46e3ae24d1b8f169d46e3ffe551bb6659946e3e56451b8b959e46e10b6591b85ad9a46e2af6491b8bbd9c46ed7d6511b858a9846e2e2a411b8f8a9f86e3d8e5e1b86739b86e2b9e4e1b85d79d86e18de561bb40d9986e2f0a461b86069e86e15aa5a1b8ef99a86e17e64a1b8ff99c86e3ca6521b8aa99886e3ea6421b8e999f06e18165c1b84999b06e18e24c1b85389d06e1862541bb6919906e129e441b8b189e06e2fe2581b86709534ad037756b0e775206e3ffe701b8f4f9406e3b3e601b8fa79006e3c627feb863897fae14666feb8a9993fae3ca677eb866995fae2b1667eb8ae591fae13967beb99dc96fae457217c2b5f5c200497d71e2d39f5c588ca7d71fff31f5d9dac87d7546b3ef5c7774bbd717dd36f5c568c9bd71da33af5c789cabd70a1732f5c748c8bd71e9f3cf5d5dacb3d7178534f5c303493d762bd38f5c5f84a3d7776b30f5dabac83d709d33f75c574cbdd7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5767b67999d9e14aa4767862a9ed9e17ea5b67ae819ad9e592a4b67bd629cd9e80065367b5a698d9e16aa43678e7696d12facf1ceb2eb3c2bacdacf152b26b3c2caceacf1d9b2ab3da59ccacf1d9922b3db114f2cf08192cb3c5cf47f95696784969259e2cd271678b4c89012a2cf6c4530b3c5cf417b1416784009f99e3ffe5e678bcf9b99ed9e64e6785fa9d99e2fc25667b15e9999e15aa466790299e99e2b2a5a6784089a99e13de4a6786409c99e2ca65267a0e29899e3ca6426785c79f19e14665c6786349b19e3a064c6785389d19e3f2209f8aa33c2dc4c8cf1fff2233c589cf0cf15272c33c3024d0cf1e092433c7f24e0cf0c472833d019cc0cf28db0f535019e181a7a86bfd3c3004bf4f0b7137d3c7ffc9f4f1e113bd3dc51caf4f1e6133d3c75848f4f0b613dd3c5d84b74f1f0935d3c2224974f1f8739d3c791ca74f0ac731d3c571c874f08273ed3c589cbb4f152736d3c329c9b4f16813ad3c7604ab4f752332d3c7cac8b4f15ab3cd3c2c6cb34f085b34d3c2d6c934f0c7b38d3c55eca34f177b30d3c541c834f30d53f53c7a84bd4f16613753c5ad49d4f15b13b53d329cad4f1ea73353c22348d4f0c233d53c790cb54f092d3553c53b4954f16693953c5cf4a54f15d93153c2a6c854f26e938325f29e14aa5ca7862a9b29e12627d02a653c78b4e94f5b272a53c7b94c94f08e52253c2b94f14f2c152c53dcfb4d14f1d332453c22cce14f33b92853c794cc14f0cd32053c77ccfe4f0ccb2f93c5f2cde4f6a5d2793c2f1cee4f42272b93c2154ce4f0c552393dbb1cf64f1ced0ed656c9e3ae26b278f1692c9e2c467327a06394c9e2fea632785e390c9ed28e7d278fa39749e2d0a6d27bae39349ee44e75278ef99549e17e66527b7649149e3ca679278aa99649e2dca69278b329249e3aca712784199449e3a6661278ac59049e2b967e2784159789e2fc26e2784089389e2fe2762784989589e8126662784619189e2b067a278ec19689e17466a27a634876b2944f40bd04005c89e844e5227b9f69889e2cca4fc6a113c78b4f84f092d2e13c788cd84f33b92613c5b54e84f16952a13c2654c84f1dad2213c7474f04f14ed2c13c59a4d04f173d2413c5764e04f151d2813c2a6cc04f0b032013c54acff8f159b2fe3c5c1cdf8f4a5d0bb153f1e3b1677c78bc595f1e2aa667c7866991f1e18667bc78ed996f1e2de66bc7846992f1e2fc273c7840094f1e102263c7864090f1e12627dc78aca9771e2daa6dc785619371e14ba7d02bae3c78b4ab8f085532e3c7d548b8f0a553ce3c3154b38f7b1934e3dbb1c938f1ced38e3c76b4a38f158b30e3cbcfc838f1e533f63c5b94bd8f1df329635bb1e125a4ec78f119db1ed88a56c78a7699b1e2d3246c784de9eb1e10ba5ac78ea19ab1e2a724ac78acd9cb1ed29a1d9aa963c2004c58f1e2d2163c562cf98f178b2e63c794cd98f0cd32663c2b4ce98f080b2a63c252cc98f0ccb2263c234cf18f0c812c63c2384d18f43912463dc684e18f674d2863c560cc18f15ed0ae15031e439e7f47a2d497d1e2dca6f478fb293d1e928e77478ef995d1e3fe667478f2991d1e3ea67b478ac596d1e2b966b478f6592d1e677273478be194d1e178663478f4190d1eea8e7d478fa39751e3fd26d4784d29351e66ae20f8baa3c78b4aa8f162332a3c560c8a8f1d833ca3c2e8cb28f0afd0ed65a51e19626d22a4a3c5f84a9f971478fff9451ed08e6147b7fe9051e3e567e478f6d9791e3b766e479da09391ea88e7647850f9591e3a1a4dfcb323c873c8c8f0ad53d23c77ccb48f1ff33523c794c948f1f533923c74cca48f158b3123c572c848f1ecb3e23cb054b88f2b573623ccee4988f22b93a23c7d94d4b95447a7a59911ed1964447b6659e11ecdfa5847b0a5859ead08f0b712423c788ce08f53872823c7b14c08f09c52023c7714ff0f3b412fc3c2b6cdf0f16db27c3c7b6cef0f152b2bc3c2caccf0f1f2b23c3c566cf70f169b2dc3c2c6cd70f535d25c3c8064e70f2bb318ab54e1e16e263878f1190e1e3ffe7d87bf039761e191a6d878ac69361e3b1a75878fe39561e17ce65878e9b9161e185e79878bd79661e143e6987848f9261e113e718786319461e3cae618784e49061e2d6a7e878fd097a1e950e6e87858d93a1e3e5676878edd95a1e9bfa668785fa91a1e48aa7a878bc296a1ee97a6a87b15e9000a950f1e2d3943d952ca50f67073143c5e14850f0c0d3e43da6acb90f08213643cc55c990f0a693a43c7664a90f1fe93243c5d3c890f1e313c43c31c4b10f0a333443c54cc910f34b73843c794ca10f0cd33043c2654810f158b3f83c572cbe0f09cb3783c76b49e0f33b93b83c8ae4ae0f1d8305e159c1e2d3e47078a869ec1e105a5b0784dd9ac1e2b764b078edd9cc1e177653078a9598c1e165643078f959f41e19565d078acd9b41e11f64d078ad59d41e2a0e5507a9e59941e17f645078ba79e41ee67a590785429a41e3dde49078ffa9c41e3d2a5107b15e9841e15aa4107842a95922fc0f1fff2f03d3d2cdc0f1ea12703da32cec0f6b7b2b03c5ad4cc0f6ffb2303c2724f40f1ee52d03c2394d40f0ae52503c5a5ce40f09572903c5e5cc40f16572103c269cf80f08472e03c215cd80f17572603c555ce80f73ed2a03cb054c80f1d332203c22ccf00f1e532c03c334cd00f0ccb2403c5f2ce00f5dfb2803c7d0cc00f33b92003d052cfff76a5d2ffdc583414ad6ffbb27d93fee2cae77fb84d395fee3ffe67fbb27d91fee2d2e7bfb84ab96fee2f2e6bfb842392fee10ae73fb8bab94fee2aae63fbbefd90feefe165dfabefdd37ecbbf708d736fdc54348de54dfb8fa19d7ee829655fb85fa997eec3f645fb8f959e7ee2e5659fb863d9a7ee2af649fb8bf09c7eece1651fb862a97712c3f71e2320fdc7a6cfdf71edb2f7dc77ecddf70887277dc261cedf74b452b7ddb32ccdf74acd237dc5734f5f71fbb2d7dc29ecd5f7152b257dc32ace5f70a5b297dc5fecc5f70c5b217dc21e4f9f74b3b2e7ddda6cd9f70b25267dc7cf4e9f7) (ReplayFast.packedGroup 6 0x92d3f3bc788cbcef0815373bc58549cef1d933b3bc5e4cacef6bb7333bc5d8c8cef17073d3bc221cb4ef152b353bc7cac94ef151b393bc5caca4ef0c7b313bc5e6484ef1f993e3bc53b4b8ef1e192e795b1de18024c7784969d1de125654778fdd991de2a8244778f0c853b2f0ef151b2c3bc27ecd0ef78790fcc521dea0ee7077908c82242a0ef09d3303bc2f4c80ef7ab73fdbc794cbf6f1f5337dbc7f149f6f15cb3bdbc57ccaf6f22b904f259ede125a47b78b0c9eede14325bb7badb853b2d76f166925dbc5cf4e76f1f9929dbc546cc76f1d1b21dbc54acfb6f0b2b2edbc7c6cdb6f169b26dbc596413b175b78600956de3f7665b78b3d916de2a5679b78b55966de2a3669b7855589d52936f1fff38dbc5f64a36f70b730dbc7c14836f0b453f5bc3114bd6f1d45375bc5e7c9d6f09573b5bc2724f16d56b79ac2875c2cd6f4b45235bcdc64b86d7ab78eb896ade13a66ab78ee992ade3ca672b785a994ade2ca662b78e9990ade3c667cb79580972de2fe26cb78b288ffea996f17e115805d2de125a54b7859c992de18fa44b7860c96c8af16f16b52c5bc3034d16f1fa1245bd1f9cd35570b78f11942de3ffe60b7b71b902de8ffa7f37852997cde3b266f378bc993cde3d3e77378ecf95cde144e67378b1391cde102e7b37860b96cde3e6e6b378b1792cde3c5e7337863794cde183e6337850f90cde2ec67d378b83974de110e6d378a95934de3e5675378a8d954ded98a6537a9ae914de12ae79378f50964de139269378bc2924de2d6a71378606944ded35661378410904de8fce7e37925a8c55abc6f0a690ecc5b8de18024e3785b89d8de3ffe5637a56b998deff4e46378ac89e8de3b225a378e849a8de16124a378b849c8de182e52378f40988de1702423784049f0de2c127436ae1bc24b4d86f167d261bdd65c3cf97437baeb950de164a64378f11910de3c227837afeb960def5ae68378f95920de14d67037844d940de173660378f6d900de3bf67fd7844390f5abfaf1e2337ebc78449faf5dd73bebc7434afaf1e7133ebc2dac8faf1f6b3debc54acb7af1f2b35ebc21ac97af1f1b39ebc566ca7af170731ebc7b6c87af0a113eebd97742ec55dd78efd9b75e3e564dd78fb59e75aebaf59d72aebc7caccbaf1f6b22ebdeb5cf3af1d0d0f385675e3c4669d78eea9275e3c2271d78fd59475e14d661d78f6d9075e3bf67ed7844397b5e3dc26ed78a8a93b5e2f4a76d7850895b5e2ec666d7ba9191b5e3e7a6284bd6bc7844b5af15ab356bc5984e72d4ad78fff9cb5e159252d785f298b5e3fca42d7b86b9f35e3cc25cd78fc39b35e3c8e4cd785639d35e2b8e54d784139935e2c4e44d786539e35e3f9258d786239a35e156a48d78fd09519ae1af0801286bc3004c1af0b71206bc24b4feaf1fff2fabc7844deaf659727abc7a84eeaf73972babc7cacceaf1fab23abc29acf6af16eb2dabc7a6cd6af1dfb25abc221ce6af7b9729abc289cc6af081721abc305cfaaf1f372eabc58bcdaaf1e2f26abc31bceaaf0c1f2aabc287ccaaf654b22abd579cf2af151b2cabc746cd2af095724abc54ace2af0b2b28abc7684c2af09a120abc7eecfcaf1d7b2f2bc25ecdcaf0c81272bc594cecaf1d532b2bc794cccaf0b53232bc32ccf4af17332d2bdb15cd4af14ed252bcdf3ce4af09bd292bc3064c4af1549212bc2844f8af0c7d2e2bc3284ac2d6c5786009315e3ae2745785b89515e3c4664578fff9115e3baa78578f089615e2cd268578b9e9215e18fa705785ec9415e2b7a60578ec49015e3dc27f978bb197e5e19126f978ee093e5e3c9277978a8e95e5e2fe26797858191e5e2e06511cbdcbc7f24b72f4d9735cbd8e5c972f1fa10ad35ce5e16365397863d8c352c72f535d21cbc7cacfb2f16eb2ecbcac14db2f1fa10fcb5365e3f421e56bacbc5cf4ab2f09bd0a765965e3ffe4597bb4b9e65e191a59978fe39a65e17ce49978e9b9c65e185e51978bd79865e143e4197848f9fa5e113e5e97b2f39ba5e3f924e97a68b8795aed2f1fff2b4bd6a5ccd2f17e7234bc28bcf52f4f17060f56a5e16e26a978fff92a5e912e72978fa294a5e198e62978bb390a5e3fae7c9785e79725e3c5e6c978e979325e155e749785049525e121264978fe49125e3f2e78978b5a9625e80ce6897946d826ba912f1fff384bdfc5ca12f5717304bc5e9c812f4f170f9b5fc5e3ffe5f1786489bc5e102e4f17aaf39dc5e922e5c16ab8bc2dc4ce2f1fff238bd545cf62f17872d8bc7d9cd62f16e7258bc305ce62f1e17298bc7c5cc62f0809218bc5824fa2f1fc92e8bc569cda2f7517268bc5ad480cd7517946d82a5aaa2f1fff328bd579c8a2f52173c8bd245cb22f162f348bc31bc822d491795829c45e2dd651178f959845ec5ce535ca08bc7ffcfc2f1e9f2f0bc767cdc2f0a27270bc255cec2f16b533f35585e125a66178f119185e3e7a7a178b9e9685e41ea6a178bb19285e29da72178ea182172a42f1fff310bd705c842f0a273e0bc58bcb02d5c1795829b05e39d64c178b759d05e2a5654178f959905e2a364417863d9e05eface535cac0bc7ffcd02f16b5240bda39ce02f1f2b280bc2c6cc02f0c7b200bd4d74ffcf7d672ff3cac14dfcf1e9f27f3c767cefcf0c6f2bf3c255ccfcf406724f351f9e3ffe7be78fa796f9e90366be78f1892f9e18e273e7851994f9e2a6663e78f2990f9e19a67de78ac59779e2b966de784e59379e677275e7baa390df2abcf15c935e15979e3ffe45e7850f9e79e2d3e59e78fe49a79e45761e56a4f3c7ffce3cf68e728f3c7cacc3cf0b1b20f3c796cfdcf0c7b2f73d4d74ddcf6cc52773d8b9cedcf7d672b73cac14cdcf09572373dfd9cf5cf0a852d73c2614d5cf1f4f2573c2e3ce5cf1fe92973c31a4422162e7860090b9e16e27ce78f089739e2a926ce78e909339e142274e798ab9539e10d664e785349139e198278e78a959639e15365166b473c775491cf1e113873c5baca1cf0a3b3073d2d1481cf2b050f5a5fd9e3ffe5f67beb39bd9e560a4f678bcf9dd9e82ce)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x446f8ae99e1be3ba6586f85e99a1be3ca6486f8aa99c1be16a6506f8fa9981be2ca6406f8e999febe18e65faf85b99bebe15e64faf84259debe2b9657af84b999ebe2e9647af8b659eebe2be65baf862c9aebe45724bafb9ea9cebe174653af8bf198ebe915e43afaa579f6be3e9e5daf84d29b6be3c464daf8fff9d6bed55e55af85c7996be835e45af84ab9e6bedffa59af8f959a6be2dd649af8f6d9c6be110e51afa6bb986beabba1762a0d7d7abcfd5f080d10dc57abe3ae26eafab5793abe13ca76af8612897e2ad5f16233357c31948d5f16133d57d3a64b55f0c030ae15aabe10024aaf8b119cabe2f8a52af84f298abea53242af84ac9f2be3c265caf8b099b2be13524caf84ce9d2be3caa0c80aa57c560cc95f16a52257c7fe4f15f15c32c57c2794d15f167905dc522be3ffe70af8ea2942be188a60af8f22902be12ae7f2f8fa797cbeae9e0b8eb797c7ffc9e5f14f73b97d2f3cb79d572f8f1199cbe3ffe472f8b0a9ecbe3b265b2f8bc99acbe2ec64b2f84439ccbea59e532f8f9598cbe181a432fb7fe8255afa5f1fff2e97d4b3cda5f0c0d2697c255cea5f5d432a97c788cca5f1d452297dbff4f25f1f2b2c97c5bacd25f08872497d35dce25f6ccf2897df8bcc25f1d932097c5e4c2ec57e2f8b11978beb79e6e2f8570938be1122762f84e9958be2ba6662f85e9918be3ca67a2f8aa9968be3ea66a2f8e99928be2b66722f8639948be16e6622f8579908be2b967c2f8615970be12e66c2f8af9930be18b2742f915c950bee7aa642f85d1910be1002782fb417960be14421de8b417c2004905f1d713817c78b4a05f15833017c5a94805f09e53fe7c3094bf9f17c537e7c5fc49f9f0bb93be7c2d34af9f080533e7c544c8f9f1e213de7c327482915bcf8fff9af3ee99e14f6a5e7c7ffce79f09dd29e7ce6e4c79f179f21e7c7eecfb9f0c7b2ee7c59ecdb9f152b26e7c7caceb9f16ab2ae7c2daccb9f0a9b22e7c5bacf39f0aab2ce7ddb3cd39f707724e7c774ce39f0b5328e7c5fccc39f737720e7c2754fd9f0c0d2f67c255cdd9f4d772767c7514d99d76cf8fff95b3e121e66cfb76491b3ea59e7acf85fa96b3e181a6acf84ab92b3e9aee72cf8ea29e092a59f09d53167c7b54859f5f7d3e67c2654b99f165521425b33e17ea6c4ca667dd51c2f8574cfac7b9533e3e0a64cf8ef29133e3ffe78cfacc79633e168a68cf86229233e3c8a70cf8ea29433e2f3e60cf8fa79033e171e7f4f84ab97d3e13926f4fbb2793d3eae9e774f855a916a2ae9f1d7133a7c274c8e9f15d33da7c774cb69f0bd335a7c794c969f155339a7c2d4ca69f1f5331a7c74cc869f0af33ea7c572cba9f0ab336a7c78cc9a9f15f33aa7c8ae4aa9f514f32a7c78c48a9f17b13ca7c3144b29f17f134a7c2a94929f09e538a7c29e42ff1514f8b119853ea0ee414fbd5b9f93e2d4a5e4f86709b93e18a24e4fbfbb82e8aec9f658f2b27c2ad4cc9f73ed2327d16a4f49f09d32d27c774cd49f0bd32527c794ce49f0b532927c7d4cc49f1d332127c56ccf89f0af32e27c572cd89f1e332627c5b2ce89f15f32a27c8ae4c89f5b8f2227d213cf09f50772c27c2a94d09f1df923895213e3ae2704f8f169413e2c46604f8f189013e2bd27f8f8bd897e3e3b5a6f8f862893e3e2bfa778f8bf895e3e2b86678f855291e3e2b067b8f9f9482792b71f1d7135c7c78b4971f089d39c7c2fa4a71f1e3131c7c31c4871f17b13ec7c2b0cbb1f0c5136c7c5fc49b1f0aa53ac7c2794ab1f0a7904025963e194a458f84f49e63e156a4876acc7c7ffcd31f720f24c7d403ce31f090f28c7d2fb4c31f1fff20c7dea3cfd1f468f2f47c3264dd1f26592747d3c3ced1f179f2b47c2724cd1f174504ab51a3e156a3768bd47c2004b51f1fff3547c23a4951f0ce93947c7da4a51f42853147c7d3c851f16453e47c2914b91f08453647c5e7c991f09573a47c2e3ca91f26593247c57f4891f16a93c47c2a64b11f0bb33447c5ecc911f1e533847c554ca11f16533047c2dcc811f14f33f87c3204be1f17b93787c59443ef14f0f8f169dc3e3ffe570f932c99c3e2f3e470f8ba29ec3e2a8a5b0f8b229ac3e12ae4b0f85c79cc3e3e9e530f865298c3ea21e430f8f8c9f43e2f665d0f9adc9b43e2aa64d0f86709d43e18a2550f8fe29943e1566450f8a799e43e2e96590fbfbb9a43e29f2490f92b29c43e2dda1ffca887c2004c21f1e2d2087c27b4fc1f0aa92f07c76b4dc1f0b1d2707c2f84ec1f0c812b07c254ccc1f1d532307c554cf41f0b532d07c75ccd41f0a732507c21643fb1720f84009483e3ffe620f865a9083ee7da7c0fb3ee9703ef3ee6c0fa2d49303e13a6740f8ae99503e3ca6640f8aa99103e2ca6780f86059603eb9ee680fa6fb9203e4cb2700f9a549cfdaa01f4b453007c7cac801f0c7b3ffbd70dcbfef09fb37fbc54ac9fef159b3bfbd2fb4afef0ab533fbd9f748fef79f73dfbd16a4b7ef09d335fbc794c97ef15e12f7b5cfde153253f785c798fde108a43f78fa79f7de15d25df78b749b7de6b920c80a6fbc7ffcebef179f2afbc5514cbef0b8f22fbcb2545d2d79f78fff967de3d9269f784e4927de77f271f784ab947de128a61f78ba2907de171e7ef798ec85e7abdef1e2d377bc24b49def1fff3b7bc594cadef5cf7337bc5da48def0b393d7bc26f4b5ef14ed357bc73b495ef1dad397bc2274a5ef16e9317bcff0485ef1f4f3e7bc2114171d5cf78fff9b3de19324cf78f8c9d3de4cb254f78bcf993de2a8a44f785c79e3de15524cb6ac7bc7ffcd1ef0c11247bc243ce1ef0b19385b543de3c5a60f78f8e903de3d3a0c98bfbbc3134beef16250ac45bdde2d924f778f649ddde11ca5777960a99dde6b5247778e999edde3ca65b778ef99adde10164b77a1a18ebe2e6ef159529bbc2f84c6ef6743158050dde3ffe7d77858c975de936e6d7786088243a9aef0b713abbc5724b2ed557785b8995de3c46457784649e5de19260864acbbc2f24191169778600925de125a71778b95945de18f66476b0bbc300482ef) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dbf8aa99d6fe176655bf8a85996fe193245bf864e822d2f37f1db92481566fe582a69bfb9f6926fe3a6671bf8599946fe2e6661bf8f99906fe11667ebf8f2997afe2aa66ebf85a993afe3ea676bf866995afe3ce666bf840591afe2de67abf8a8596afe14566abf8bb992afe2ce672bf8be594afe182262bf8f1690afe2c467cbf862c972fe12b26cbfb9ea932fe3ab274bf85d1952fe2c7a64bf849e912fe2fc678bf8ed6962fe3a3a68bf8edc922febe7e70bfab9f942fe3f2e60bf8ba2902fe5c827f3f9a028ed02be7f1fff379fc255c9e7f090f3b9fc5d1495e5573f840099cfe3c5a473f84969ecfe3c465b3f862a9acfe157a4b3f96fc9ccfe833a533f84d498cfe3e82433f8b8e9f4fe17725d3f8a899b4fe49be4d3f8ea69d4fe3a6a553f9dac994fe106a453f8bc69e4fe105a593fbc4a9a4fe1376493f8f959c4fe2a56513f863d984fe2a0e413f8b839f8fe29da5e3f99b58288adc7f0ab5271fc5f84a385763f850a940faac7f1dcf331fc7ebc5829463f86009e8fe947e0b70ad1fc20dcd47f0b37160a528fe2b22723f8ec8879c2a47f0b6b311fc7dac847f14eb3e1fc54acb87f1f2b361fc5aac987f17073a1fc76eca87f0b07321fc58b4887f73df05165e0fe2c46583f8ae59a0fe18565708a41fc75c4e07f0bf13b48540fe3c2a251cb01fc2dc4807f1dbb1f5f5ff7e143a2600afefc2044fc256fdf8489827929fbf092d3befc55b4afbf1d0f33efc7ae47fc947df8edc8ff92f7bf1f2b2defc5bac56096bdf849e92f7e19520b58b9efc788ca7bf0c2331efc288c87bf0b1330cc5f77e2f0a57b6aeefc5ffcdbbf1fff26efc267cebbf159f2aefc2e7ccbbf162722efc305cf3bf08b72cefc78bcd3bf0a6f24efc287ce3bf421f28efc7c14c3bf156520efd0a7cfdbf0ae12f6fd167cddbf1db9276fd5d7cedbf16852b6fc5e14cdbf1585236fc7d3cf5bf09572d6fc2e3cd5bf68df256fd637ce5bf0ab5296fc2244c5bf1fff216fc2044f9bf0c112e6fc243cd9bf2399266fc2694e9bf6ffd2a6fc58f4c9bf466f226fc7cacf1bf1fe5216c5637ec25e1e22b46fc5c1c91bf0887386fc54aca1bf1f2b306fc546c81bf172b3fafd9bf4bebf260137afc5e649ebf1e693bafc25a4d2ed575f8fff99d7ebc06475f8bcf9ed7ec4be5b5f855a9ad7e10024b5f8eb89cd7e3c5a535f8fff98d7ee7da435f84489f57e13a65d5f8ae99b57e3ba64d5f8f299d57e2aa6555f85a99957e2ca6455f8e999e57e1566595f84b99a57e2fe6495fb92f9c57e850a515f8e8e9857e3e3a415f84089f97e2fc25e5f86089b97e2fe24e5f86409d97e121e565f8aca9997ec7aa465f856a9e97e13de5a5f85fa9a97eeffa4a5f8f959fb72e4bf1e2d292fc24f4f185625f86089097e156a7c5f84489717edd926c5fb6a29317e13a6745f8ae99517e3ca6645f8aa99117e2ca6785f86399617e12e6685f862c9217ea0be0958b82fc56242fe1505f84009817e2fc2405fb64e83202ff3f093d2fcfc56a416b16f9f840093e7e3ffe779f8b5a95e7e1122679fb76491e7eda8a7b9f84e996e7e2ba66b9f8ee992e7e3ca6739f8aa994e7e16a6639f8b2990e7e18e67d9f84b99767e15166d9f862c9367e12b2759f84549567e1902659f8b2a8b4128b3f0c5d3ccfc7ffcb33f09dd34cfce6e4933f179f38cfc31eca33f16b530cfd947c833f16853f4fc5e14bd3f1f2b374fc22449d3f1f4f3b4fc255cad3f16eb334fc774c8d3f0cb13d4fd35dcb53f0b53354fd2e94953f17f3394fc2434a53f09d5314fc7a5413dd429f8fff9f27e29ee5c9f8adc9b27ee63e4c9f8fff9d27e121e549fac4f9927ee99e449fb85b9e27e170a47fcac4fc7ffcd13f09dd244fce6e4e13f179f284fc7eecc13f167b204fc5a14fe3f17852f8fc5614de3f152b278fc5aacee3f1f4f2b8fc255cce3f0b8f238fc546cf63f0aab2d8fc7fa4d63f0c69258fd9bf42b31731f8bec94c7ea43e631fbf0f90c7e2d6a7d1fb83b9747e3ba66d1f85a99347e2fe6751fb9bb9547e13aa651f8fff9147e13ba791f9cdc9647e2f3e691f863d9247e2f0a711f8f959447e12ae611f8b759047e9aee6ccebf0fc788cbc3f1fff370fdd33c9c3f47fd3b0fc764cac3f1793330fc5e148c3f17633d0fc255cb43f0887350fd85dc943f1f2b390fc5caccdf9521fb60f9887e2d6a73eca10fd2fb4f83f0c112a0f5707e66921e72b60fc3174983f74cf3a0fccee48ff9541f8fff9907e121e441f8f5c9e07e156a581fb7649a07eccde481faf019c07ef5de501fb7979807e3c5a401f8b119ffbe3cb25fef85709bfbe11224fef84e99dfbe2ba657ef85e999fbe3ca647ef8aa99efbe3ea65bef8b299afbe3a664bef86399cfbe121653ef842598fbe2b9643ef85599f7be12e65def8af99b7be18b24defb9ea9d7be174655efaf77997be2eca45ef84099e7be3fc659ef86099a7bea53249ef8eac9c7be12b251efa0f7987be3d3a4b6ea0f7c315413397eef8b1e831f2bddf16233777d1bbc9ddf09e53b77d4a64addf1e133377c3154aadd46efbb57875c2f5df1e2d2d77c588cd5df0c5d2577d6f3ce5df0ae12977c2244c5df09d32177c574cf9df0bd32e77c794cd9df15532677c7d4ce9df16532a77c74ccc9df0c732277c242cf1df15cb2c77c30acd1df0ab32477c25cce1df15f32877c3164c1df73d52077c2e8cfedf4e6f2fb7d0a14dedf1f1d27b7c2c74eedf171d2bb7c588ccedf6d6f23b7c5d94f6df0c132db7c7564d6df095925b7c2004e6df1d7129b7c22d4c6df081121b7c5f84fadf17d52eb7d79bc2fe16d6f8eb8935beaade756fb50e82792aadf080132b7c75c48adf16233cb7c3194b2df1ea534b7c244c92df1d5938b7c2564a2df17f130b7c22d482df17d53f37c5f84bcdf15893737c2d0456014e6f8f169d9be15da566f84f685562ccdf33b93137519bedffa7a6f8f95969be2dd66a6f8f6d929be9aee1514b937c560ca4df16a50ffc589be2c46426f8fff9f1befa5e5c6fab979b1bede5e4c6f8f2c9d1be15c2546f8448991be13a6) (ReplayFast.packedGroup 6 0xbd41844eb750612b29d4184d4bb5061772ad41926f93e339a8317ff46a0c7ffdea83e4415aa0c3235aa830c274aa0c7f9dca830c2f52a0c287d8a830b1f42a0c5a7df28391415ca0c2b25b28309c94ca0d37f5d2831e5754a0c76ed9283174544a0c7cade2830c1158a0c783da2831db937fe645063ae2e1418496a85062c46c1418448a050613a6fe418ae9af90617a6de418f29a79062aa6ee418fa9ab9062ca6ce418e99a390618e6f6418485ad9062b96d6418559a590612e6e6418af9a99061822c641862ca1906da8afa418f07ae906e7aada4184aca69063ab2ea418e8eaa90618aaca418f5ca29061746f241b2f3ac906157ad241a6fea49061022e24184dda89063b76c2418bf8a0907cc02fc418a95af1063e56dc418f82a71063f76ec418a83ab10629dacc41856ea31061446f441bf6ead1062a06d4418f77a510659721d8ef220c20054883eb816220c31750883cf817c20d20fd708308916c20c274d308315d37420c774d50831e536420c554d10830b537820c594d60830c0b6820c5fcd2083ff817020c304540836d456020c3155008340bd0b6a7fe061002bf818eb8b7e062c469f818546bbe06131aaf81a05e820d39f030ac947c0c2725ef03e7815bc0c2a7daf031eaf4bc0c30448339e7818bffa9e0613bac7818b93a1e063a2efb818f97aee0616aedb818ba2a6e06f26a40c2f5c0c5ffd5703b28165c0c2b1d1703082779c0c5c9d67031ea769c0e860527031ec971c0c272547031e6561c0c239507032c157ec0c311d7b031d336ec0c2ccd3b03173376c0c7ccd5b03174566c0c794d1b0315537ac0c2d4d6b031f536ac0c79cd2b0316f372c0c5dcd4b03167362c0c30450b032df97cc0c316573030b476cc0d0675330367f574c0c256553031eb964c0c7ca5130309a978c0c2ee5630324df68c0c7d1d2303154370c0c32c4451da1818b11b06061122818184e9bfa062ba6be818ee9b7a0617a69e818f29bba062aa6ae8185a9b3a063ea68e818b29bda063a66b6818639b5a06121696818ae5b9a061566a68184b9b1a062fe686818545bea062be6ba818608b6a0618b29a81b6a2baa07be020b46d540c9de595032c1d4540dbe7de503b80104006ca061802d28185b8a4a062ffee281c380a8a062b22c2818ec8a0a061612fc818fb3af2062fcedc818e8ba7206152eec81ea40ab2061592cc8184e4a32062b4ef4818ba2ad206b8461e70ea40c588d290308917240c274d490315d36240c774d09030bd37c40c794d710315536c40c2d4d31031f537440c594d51031d336440c31cd1103090b7840c572d61030ab36840c25cd210317f37040c2a2d410315f36040c304501030c597f80db5157e0316676f80dcf553e0309597780c75655e030c556780c7ae51e030ba37b80c7ca56e030abd6b80c20452e03e6017380c7c154e030ce56380c2994b5fd87018bffbec063ffebb01cc00b6c062f3e9b01854fbac063d5eab0184d7b2c063abe8b01b9f6bcc061822b3018eb8b4c062c4693018447b8c063d72a301fd00b0c0611228301ad4cbf406dd92bd0184e9b74062ba69d018ee9bb40617a6ad01862ab34063ca68d018aa9bd40616a6b5018fa9b54062ca695018e99b940618e6a5018485b14062b9685018559be40612e6b9018545b64062be69901862cba406e7aaa90184acb24063ab2890185d1bc4063e52b101855eb4406102291018bf8b8407cc02a1018f82b040610028101937cbf8063ffebe018acab7806c7aa9e01856abb806141aae018542b3806139e8e018ff4bd8064222b601934cb5806163696018f95940cbcc0308015300d79fd8c0317e14300c2d041901fa018f16ae8062c46da018564a68061392ea018f72aa8063ccaca01960aa2806833af201846bac8063a66d2018599a48063e66e2018459a88063ca6c2018aa9a08063ea6fc018669af0063ce6dc018515a70062ce6ec018be5ab0063a8acc01b7fea3006e4bef401862cad0063e56d4018af0a50063b5ae401b9eaa90069046c401858ea10062e3af801ba4e82e8b700327796c00cb07497fd9801a71fba006b4fea801a41fb20061122880184e9bc0062ba6b0018ee9b400617a690018f29b80062aa6a00185a9b00063ea680018b299fffe3a665fff86399bffe12164fff8ac59dffe2b9657ff855999ffe12e647ff86059effe2fe65bff85459affe2be675fea5ffc33a4e7ff089929ffc22a4c7ff0c8121ffc59547a097dff8eb8977fe2c466dff8546937fe131a0a34baffc2004abff1d7132ffc78b48bff16233cffdadfcb3ff1f0534ffc339493ff0a6538ffc3044a3ff1db930ffd3a6483ff0c593f7fc76b4bdff73d5377fc25649dff0c553b7fc7ca4adff5aff337fc2a348dff098d3d7fcd4a44df15aff84009abfe3ae24aff8b119cbfebbbe52ff85d198bfe157a42ff84089f3fe2fe25cff937c9b3fe10024cff8fff9d3fe2b2a54ff85a0993fe135244ffb1ea9e3feb18658ff856a9a3fe2b1248ff916c9c3fef07e50ff8bc6983fe3a9a40ff85069fdfe2b625f7f915d9bdfe105a4f7fa8199ddfe1376577f8f9599dfe2a56477f863d9edfe2a0e5b7f8b839c192d6ff1e2d25bfc3044e6ff4e9929bfc3164c6ff1dad21bfdcf54faff09592ebfc7564daff080126bfc75c4eaff1e2d2abfc588ccaff0c5522bfc5f84f2ff08112cbfc3204d2ff159524bfc2d04e2ff16d528bfc2c74c2ff5e7f20bfc2a34fcff098d041a579fe3ae26e7f8b11939fe1746767f8bf8959fe2b12667f8bea919fe116a7a7f86099bf7ab4ff0ac9353fc7b2494ff09c9393fc7b94a4ff1e65313fc239484ff487f3e3fc7d14b8ff463d363fc5d1498ff407f15675d1fe13a6547f8ee9991fe3ca6447f85a99e1fe2b16587f8bf99a1fe4ef26bc0a43fd66fce0ff0a2f283fc595cc0ff17453cdf501fe3d724902bfdfc2004bf7f158b37dfc5e2c9f7f1e533bdfc334caf7f080b33dfc234c8f7f6ba1041a5eefe10025bbf8f169aefe4ef24bbf8ed69cefe18aa53bf8b6a98efe2b2a43bf86409f6fe58025dbf84a99b6fe3ca6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162cfcb0c224572c309d36cb0c574d32c31dd374b0c794d52c3155364b0c2d4d12c3165378b0c74cd62c30c0b68b0c78cdc2c19161860f9777bc2c3080150b0c75c582c3fe6140b0c558514c1fe618400af9863ae2de618bffa79863ffeee618648ab9861522ce618b48a39863f0ef66185d3ad9862eced6618573a598617cee661840ba99862c2ec6618a8ba19862e2efa61864bae9863cceda618bd8a69862a8aea6184d3aa986111aca618fe4b928314c3ff817930c97e43ae1b2618600b498616e292618f11b89863baaa2618f08b09863f928261b46fbf1865c82bc618bb1b71863e569c618fd5bb1862dd6ac6185f5b318619128c6184a6bd18613a2b4618b24b518613c294618ae0b918619824d5cd230c5ad588c3f3a14230c2fd5b0c1f86184e4ae186edfa08d6ec30c7ffd30c3f0617430c5e7d50c30a9f6430c5a9d10c376fd19aa7c1863ffeb061f3d0b4187bf429061d030b81862a1a0a26d030c7ffd80c3150d4030c58bdff435ddf5fd0c27249191dfa18400a7e863ae2efa18fffabe861522cfa18b48a3e86102ef7a18446ade86134ed7a184e4a5e8662321fb0f3d0c75c54f43162363d0c7ffd0f430a8d7dd0c263577430c1f6dd0c5c353743088d75d0c5bbd5743165765d0c7a55174309c914947ce861002b3a18eb8b4e862ffe93a18fffb8e874942a3a18648b0e86152283a18b48bf6862de2bda18f78b768613e29da18fc3bb686174eada18bb3b368615ce8da185f3bd686102eb5a18b0bb56862a2e95a18b8bb96862c02a5a1c2d08325b8b433bb90496616875942f9a18448ae68613a6d9a18ae9a66863ba6e9a185e9aa6863ca6c9a18aa9a268616a6f1a18fa9ac68618e6d1a18485a46862b16e1a18425a86862b96c1a184d9a068612e6fea18f19afa862fe6dea18af9a7a87f542eea185a2aba8613bacea18edca3a861822f6a1862cada869d32d6a184aca5a863f52e6a1e350a9a86130a17b0e350c269d0d431fc926d17ea863c5abaa18b11b6a864ef29aa1b5efbaa863b5aaaa1862ab2a862daa8aa18608bca8618b2b2a1b9eab4a863ab292a184acb8a861746a2a185eab0a86157a82a1845abf2861426bca18609b728612269ca184cebb2862e3209e4d650c2b25994309c94650c269de943174572506d2863ffed4a185f9a528619162d04f250c2774f37da4a18496b12863c4684a18bffbe2863ffeb8a1d090b62862eda98a18fb6ba2862efaa8a18fbeb228629fa88a184b1bc2862ac6b0a18453b4286154e90a1844bb8286195ea0a18f8fb02862abe80a185cfbfc862ebebf21b9f6b7c86cfba9f21f390bbc861392af218fabb3c862e8a8f218608bdc872f02b7218f87b5c8618ba97218f5c9580bce431d715390c588d8e4308914390c274df64315d35d90c774db6430bd34d90c794dd64315535590c2d4d96431f534590c594de6431d335990c31cda643090b4990c572dc6430ab35190c26cd864309734190c5fcdfa430a8b5e90c57cdba430c114e90c3165da431f0f5690d3a659a436d454690dcf55ea4309595a90c7565aa431eb94a90c3155ca43aa815290c2e8d8a431f294290c2af5f2430b455c90c2775b24308114c90c208dd24356035490f9805924317f14490c541de24309855890c7cada2431fa94890c293dc2432339281968486125ac1218f11a04862ffefe218fffaf887ef82de218eb6a788616daee21841eab886187ace218eb1a388616c6f6218493ad8863a4ed621848ba58862a5ee6218f0fa988610bec62184cfa18863cbefa21c910ae8861592da2184e4a68863aaeea218ba2aa8861822ca21cbc0a28863a1ef221862eac8863d72d221ae26831f3244316237110c2245444309d36110c574d04430bd37e10c794d784315536e10c7d4d384316537610c74cd58430c736610c242d184315cb7a10c2acd684309736a10c57cd28430c117210c316548436d456210c743d084373d57c10c256570431d596c10c315530431eb97410c2e8d50431f296410c2af510430b457810c2775604308116810c31f52043e6017010c27ed40431dfb6010c54ad00431f2b7fe0c73ad7f830b1b6fe0cac153f831d9977e0cb9055f831fe967e0c755d1f830a8506677df061802b7c18eb8b5f06125a97c18bffb9f063ffea7c1fe60b1f062a5287c18e94bef062c8ebbc184a3b6f063f4e9bc1841bbaf06186eabc1859bb2f062e6e8bc1845bbcf062b6eb3c1863bb4f07938293c18448b8f0613a6a3c18ae9b0f063ca683c18aa9bf7062ca6bdc18e99b770618e69dc18485bb7061566adc184b9b370618228dc1862cbd7063daeb5c1b6a2b57063d7295c1862ab9706168aa5c184eeb17064d3285c19088be7061022b9c1858db67062fe299c18f95ba706a066a9c18bf08990393831e2d44e0c588de3830ac958e0c7b25a38309c948e0c7b95c3831e6550e0d68fd83831e9740e0c74cdfd830b335f60c7ccdbd8308b34f60c5d15dd831e535760c554d9d831f534760c334ded831e735b60c77cdad830a2b4b60c59cdcd8317cb5360c30458d8397814360cb7e5f5830c595d60c7b5db5830c5d4d60c5655d58367f55560dcf5595831eb94560d630de5830b1d5960c2e8da5831d994960c544dc58317e35160c2c6d85831d4d4160c7cacf069fcc18400af3063ae2dcc18ab0a73061802ecc18496ab3062ffeccc18fffa33079a82f4c1864aad306152ad4c18ee3a53063b9ee4c18be7a93063f5ec4c18537a130616def8c18577ae306e7dad8c1c7a0a63061122e8c184e9aa3062ba6c8c18ee9a23063ca6f0c18aa9ac30616a6d0c18b29a43063a66e0c18559a83062fe6c0c18545a03061822ff418607afd06da8adf418f5ca7d075e82ef41ac19820035e8315b167a0c8aec50ad8f418f16bdd063d92b74184e4b5d063cca97418472b9d06ac7ea741862bb1d063a6687418599bed062e66bb418f99b6d062e8a9b418f29bad062aa6ab4185a9b2d063ea68b418f39bcd062de6b3418bb9b4d062ce6934196fcb8d061822a341cbc0b0d06cfea8341862cbf50618ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2515528c561594a316854528c7a3de4a3154f5928c2745a4a31cf94928f0b85c4a3347b051668946d4baa050e128e2b8504a3f4e150287f14616e2bc518f11b714618469c518511bb1470fc2ac51dff0b3146145a8c518b16bd147cc22b4518b71b51463fe294518ba4b91464d42a4518f38b114615f284518aba820c3f0a31f395c28c22e5b0a30ae54c28c5b95d0a316655428c759590a31f654428c303de0a30b775828e4145a0a3e0110577641471f22e051efc8a81463b5ec051d7c8a014616e2ff91bd12afe466672342eefc8c7a553f2317f577c8df2f4cc8daf918f26b3e462ba20b74c7c8c7a85ef2355ed5bc8c25c5af2315714bc8c9805cf23179953c8c594d8f23095343c8c754df72308d35dc8c30c5b7231f914dc8c7ca5d7230c6955c8c5da597231fe945c8c794de723155359c8c2d4da7230cd349c8c7a3dc723154f51c8c23cd87230ccb41c8c5bcdfb230bcb5ec8c5e2dbb2314f94ec8c2815db2308c36d706b6462ffecd91f488a36469986f59185b8ad6463c46d5919720a56463e56e5918b75a96463b76c5918443a1646145af9918b16ae646677ed9918464891fb332317ff4e887a64618baa991ea88b26463a8a89919982bc6472322b191ff48b464615ce8310c8c8c5ffdc3230ab750c8c217d83234fdf40c8c7ce55221fe918400afa463c5ade918bffa7a476522ee91865caba4610c2ce91c688a3a475222f6918514ada462c52d6918f14a5a462faee691851ba9a462a6ec69184dba1a46cfbafa91fc88aea463e32da918adca6a4611caea918ab2aaa4619aeca918570a2a4612b2f291909c822436523a2916948e0c4525231dcf7148c25bd5921a291c188b0a46180282918496bf2462ffebc91864ab7246152a9c9185b7bb24790220aeed648c200599230c014648c24b5e92317ff5a48c7d0da9230a5d4a48e0c45c9230c955248c2a5589230a374248c7ebdf1230b6f5c48c23bdb1231e6d4c48ea445d12333b95448c76e59123603f4448c7ce5e1230ae55848c5995a1231d654848c7d95c123158b5048c762d81230b8b4048c5e2dfe231f2b5f88c303dbe231e534f88c554dde230b535788c334d9e231f6b4788c216dee230b5b5b88c32edae2316074b88c32cdce231df35388c30cd8e231db34388c5bcdf62317335d88c234db62355ed4d88c2045d62317e15588c2fa596230c814588d53f5e62325755988c2b0da6231daf4988c24c5c6235e255188c32c586230a050aa760c462ffefd11f488af446136edd11d488a74462e72ed118f9cab4465c82cd11a62182c3b1a230cb97a88c2d756a2308775488754462ffe95118e8ab94462c6ea5118f37b14463ade85118ea2ba443f223603f5c88c7cadb2230c7b4c88c541d2421e9118edc885fb522317ff6488f304512231d457888ccc156223f6116888c257d222315177088c5cbd42231d1f6088c7e7d0223085f7f08fcf857c2333b96f08c757d3c23d9e17708c7a855c234cc36708c5ffd1c23b2e130617d8468fbeb6118edcb4843ac2308af4b08ed38412ede61185b8a98463c46c6118eeaa18479ac2fa119b34ae847d7c2da118511a68461846ea118a95aa8462dc6ca11855da28462a9af2118fc4ac84615ea1e70e908ccc1442fd92118496b88461446a2118611b08470fc28211dff0bf046145abc118b16b7046e7be9c118b83bb0462a56ac1184fd88fd398230c014608c24b5e82317ff5a08c3255a8230a954a08c2b9dc8231dcf5208c7ebd8823096f4208c55bdf0230b6f5c08c23bdb023f3e14c08ccee5d0230aef5408c751590231db94408d48fde023603f5808c7cada0230cbb4808c541dc0230a235008c308d802387e14008eff85ffc37a256bf06ff863c46dfe184dda7f861776efe18a95abf861956cfe18b83a3f8617f6f7e18bb1adf8615c61e7cebf0c2dc52fc30a2d73f0c58b54fc30af563f0d4774fe4587e18f11bef861626bbe18e89b6f86145a9be19100859f3d7c30b7155f0c788d97c31ceb45f0c5c1c4e01f3e18bc5acf86b7da73ece9f0fb78412e193e18b4282b3bc7c377ed05b568f861802c3e18b95a0f863ed6fde18aa0af7863ba21570eef0c793419119de18f9899f13dbc30c0156f0c2dad9bc308eb46f0c54adebc30cab5af0c24adabc3171b4af0c5505cbc30a691300697861802c5e18e83a1786d0caf9e18655ae78615425802ecf0ebb8533c309b947707a7861802a9e18fddb27862cf689e18a95bc7862d56b1e185b5b4786155691e1b37eaa383c3c3092d50f0db29583c30a2340f0c240dfdc314ed5f70c59edbdc375b74f70c5aadddc30aab337e6bb862ffecee1da7085bdb1dc39b8124817db867e7e1d2adb70f6385adc30cb14b70c2dadcdc320290b8269b863c5ac6e18f6aa1b86a9fafae184eaaeb862caa35d0ed70d333c17859ae18f16bab861932aae1854cb2b862dd224c0c570c77cde5c34a3d37646cb865c82d2e1b286a4b863e56e2e18edda8b86110e4102e170c2dc505c309bb7e70c76ed79c3152b6e70c7cad39c31ceb7670c7dad59c30c896670c2cc412e18ce18aca85b53e9c317f51e3c6d38615c2e360ea70ced0529c30adb7270e03843db5a4e1af92b13862ba21e70c270c5cadf1c31f6b6c706e38615ce563eec70c300531c367c57470d9bf4f4b9a8e191d4855c391c333054470c75143d2df0e18ea28311b61c323796870c795d21c309bb7070c76ed41c31db96070c7f2501c3152b7fb0c7cad7ec32e416fb0c7eec73719f6185fabbd8716c2af61855ab3d8766c28f618b64bdd863d92b7618400b5d863ae297618ab0b9d862fc2a761fdb0b1d8796c287618e86918f3f6c31d715db0c588db6c30a8d4db0c2635d6c352fd55b0dfefc7e1dcb61b3f6a5e0316c30ab579b0f4d8566c321cf044874d86139293618e868269bc6c31d7151b0c588d86c35e0341b0e9185fac308c55eb0c5595bac30b654eb0c3095dac317c556b0c5ad5f2c1cd618f03a3586120ef5618a83ad5862a56d5618595a55863e56e5618e75a95866e72c5618edda1586560a) (ReplayFast.packedGroup 6 0xd471efc8a51c63fdee471c270a91c74f62c4718f95a11c6119a3e20fc38c78b570e31ea16c38c2e8530e355ed7438c594d50e31d536438c5d4d10e308d37838c794d60e30b536838c7d4d20e30cd37038c5f4d40e31df36038c5c2d00e30ccb7fd8c2f2d7f630b0b6fd8c5e2d3f6322b977d8c56d55f63460d67d8e9ec51f631fef7bd8c8da56f631e956bd8c5fd52f6321b973d8c2a24dcb9a7b185b8b1ec709c287b18f95beec62dd62168ddd8c3005b76309dd4dd8c208dd763686555d8db29597630b2152f062ec62ffef3b1f4c8acec7baa2d3b1f6a8a4ec70762e3b18414a8ec6146ec3b1cfa8826db076317ff7ed8eb6c57b630ba76ed8c2b9d3b639f510a8b7b6c769c20866d6d8c5ffd9b63d5b146d8c7455eb6316375ad8e7d443addd5b185b8a56c63c46e5b18bffa96c791c2c5b1e058a16c63d42f9b185d0ae6c6abdad9b18b29a66c63aa6e9b18ba9aa6c611a6c9b18f29a26c616a6f1b18fa9ac6c619a6d1b18be9a46c63be6e1b18b85a86c61996c1b185e5a06c61616feb18bc5afac7e962deb184afa7ac62e5eeeb185b7abac63a3eceb18fcfa3ac63a8af6b1f158adac68186d6b18eafa5ac64572e6b1f558a9ac63e56c6b18b75a1ac63b76fab18443aeac6145adab18b16a6ac6119a2e20f558c5ffd5563172b6558c7dad156384e17958d9f1565630bef6958c32c5256393e1352e78ac616e2a2b18fddb0ac618f682b1a5d2bf2c62a56bcb18f95b72c616d69cb184ddbb2c62dd6acb18ab8b32c6145a8cb19888858b3e9639f515a58c773da9631faf4a58c25bdc96308ef5258fc4c5896322b94258c75c5f1631e2d5c58c56d5b163ab314c58c7a55d16317f55458da97591630cd54458c5615e1630c555858c76b5a16309fd4858c31d5c16308755058c7a243ea1c0b1f718a02c62e72ff318f9cafcc615cadf318fb2a7cc6907eef31d898abcc71e62cf31ffa8a5cc31e6317ff7b98c25bd6e631f9f6b98e84c42a1d97318bffb9cc79a62a731efc8b1cc756628731cfa8becc6161ebb3185f7b6cc63a8a9b31a341bacc63e5684e0d598c300596630b714598c24b5e66308955998c3255a6630a954998c76bdc663259f5198c26ed866315bb4198c54adfa630b2b5e98c73adba631f3b4e98c74edda637a255698ebe441911cd318496a34c7d262f531f898ad4c611bad5318b6ea54c64d82e5318a76a94c618f6c5318f95a14c62dd6f9318443ae4c63a8ad931e5a8a64c68206088ef498c5ffd52630b6f6498c757d12631d4547707c4c613ba0aeed898c5ffda26308ef4898c257dc263170f5098c7515826316dd4098c2375fc636ffd5f18c9b05bc631f2b4f18c5bad45c1ee318bffab8c7ec62ce318477a38c73ea2095efb18c5ffd6c63e6316b18c25bd2c639f510fcf798c7fea2a631d5e8b18c7b7a28631f9f0be8c715c2ba31a001b68c730629a31bba7ba8c613a6aa318ae9b28c63ba68a318f29bc8c62aa6b23185a9b48c62ca692318e99b88c63a16a2318605b08c63e1682318545bf0c67a0abc318400b70c63ae29c318f16bb0c63ffeac31852ab30c63aaa8c31862abd0c61902b4318ed6b50c6141a94318adab90c611c2a43192fcb10c63c5a84318426be0c63aa2b8318b1ab60c62bda0a74cc18c2005d0631e2d5418c7ffd906316c94418c7b25e0630b655818cb055a0633bf94818c74cdc0630b335018c794d806315534018c2b4dffa31e735fe8c202dbfa3088b4fe8c5a2ddfa3094b57e8ed2859fa30a5547e8c7555efa30c555be8c3205afa32ed54be8c76b5cfa30a0d53e8dfe7d8fa3153543e8c20d5f7a351915de8ca2d4f8a1dbd18bffa6f463b9eebd1d7a885cbb57a317ff65e8ecf4517a31dcf79e8e7d442e5db3d1f9f0b4f4715c293d1a001b8f47e9c2a3d1d468b0f463ca683d18b29bf7463a66bdd18ae5b774618569dd1960abb7464572add1bba7b37462ba68dd18ee9bd74617a6b5d18aa9b574616a695d18fa9b97462da6a5d18559b1746181685d18fc5be7462d96b9d18af9b674735a299d18532ba7462d86a9d184e1b27462fc289d18400bc7463ae2b1d18f16b47462c4691d18640b874611c2a1d18acab07462daa81d1862abfb461022bed18ed6b7b462fe29ed1db68bbb461182aed18ff6b3b463d128ed18f1ebdb47f5a20834db68c2005ada31e2d4b68c588dcda30b415368c77b58da37f774368c30d5f5a30ba35d68c78d5b5a309350a8966b463ae2ead192fcaab461002cad18670a2b464df2f2d18eb8acb463c5ad2d18b11a4b462b2ae2d18b6aa8b4618aac2d18ed6a0b47e9a2fcd18460af3463d12dcd18b44a73462c6aecd184f2ab3463c7accd18af6a334653820ba2fa68c200569a31d716a68c78b529a316237268c2d0549a31ded6268c2fb509a37f777c68c58d571a315c36c68c2e8d31a309897468c584c13c9a8d18400b23463ffe88d184e9bc3461016b0d18b45b43468b5290d18b64b83463d92a0d19dfcb03462fc280d1a5c583203fea317ff5fa8c7ebdbea31d1f4fa8c7514d899ef51da7087ddb5ea31eaf67a8f58451ea317457ba8c56e596a1b7518608b5d478ea29751eda8b9d463cb2a7518570a73038ea3080143a8c3205f6a315955da8d250c2da9db518400a6d461402eb51852aaad467e923904e5a8c2dc516a31e2379a8c2b7566a31f5d69a8f168526a326c171a8c31ed46a30a2d61a8c58b506a31f2b7ea8c5bad7aa308875cc8775462ffe9d51a3ef8217bdaa317ff56a8fd5459aa31d1546a8c58dd8a21f5518ea2ad546660ae550eaa8ed3842bed9551b7bb9750bcaa30c0152a8c24b58aa317ff42a8eb645f2a308955ca8c3255b2a30a954ca8c2b9dd2a30a3754a8c773d92a31faf44a8c25bde2a30b6f58a8c23bda2a3158148a8c76e5c2a3603f50a8c7cad82a3096b40a8c7dadfca30b1b5f28c2cedbca30cbb4f28c541ddca3f8515728fcf859ca3fc514728c2bbdeca3c2515b28c7a85aca355ed4b28c55c5cca326015328c594d8ca31d534328c794df4a30b535d28c332db4a30bcb4d28c8ae5d4a3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf898b71a7e262ec6ef898aa6abe2618863104e7c4c2dc51f131e237bc4c77556f131d316bc4c2d252f136ca573c4c54554f1331c163c4c308d0f130a237dc4c778d77130c436dc4c55353713e1e175c4c740c3e49ab898eb8b2e2616e28b89e144bce262a56b38985b5b4e2615b69389855db8e261376a3898f03b0e27b5128389dd44bf6265c82bd898f95b7626110e9d89f8c4bb6263d42ad89aaf6b36262b428d8984b8bd6262ae2b5898b29b56263aa69589976ab96262e92a58985a4b16263f2285898f29be62616a6b9898416b66262a2a99898659ba6262e66a9898588b26262f1a898985e29c17be313092d58c4c788da3131dd548c4fda25c313082d50c4e3a2583130c2340c4c288dfd1316e35f44d88f5bd1317634f44c5535dd131d315744c310d9d13e9e1188263a261822088efb44c2dc56d131e236b44c33352d1308c97344c5d254d1317636344c54550d130b257d44d40f5aaa1ba8986088303bb5131e234d44c2e95d51315155544c23359513082d4544c778de51392895944c2bbda5131731311e64a26dffae2898f95a8a262bc24822e144c24ad0513086b7e44c73ad79131feb6e44c246d39131f3b7644c7eed59131cfb6644e22251913d4897a44d9bf56913755d3eae7522618029489ec84824b3c91308015244c75c5891316534244c74cdf1130c815c44cb055b11317f14c44d16a5d11315515444ced242ba5c889960a9dd3b111308cd58447c227ae12092cd844c24b5a1131e234844f1425c113cd095044f742581132e414044c7cadfe131ebb5f84c76edbe1314fb4f84c77edde13082d5784e5c259e1321274784c7e95ee1309e35b84c31f5ae130b9d0ede65c261802e7098496a9c263c46c7098eeaa1c263c22fb0998e0aec262f46db098aa6a6c270612eb098b08aac262a82cb098664a2c2617a2f3098598acc262ae2d3098e8ca4c27dbc2e30985d6a8c263d7ac309845e831f306130c017e84c74c57a1308a106647742618029d098496bb4263c22ad098fc0b54239a13092d4684c7845ea130c615a84d9bf5aa1316114a84c79b5ca1332590e8c694262b4a0cc8e284c30050a13092d7c84fa425721366fd6c84c325532130a953d127a4261802a90985b8b24263c4689098eeabc4262f32b109d504b44263a369109858db84262e36a1098595b04263e5681098655bf8262d76be098f6db78263b769e098475bb8263a0eae098416b382612e28e098e98bd8261692b6098a8ab58263bc696098aa6b982617a2a6098abab18262a828609851182bbbf4130b1b5d04cb905b41317994d04c2dddd4131ea15a706a826f43a1798e504c300514130b717904c24b5641317ff6904c20a5241315297104c74a544130b296104c2e9d041308377e04c30dd781316376e04c2cdd381317377604c5add58131eb76604c56dd181317b77a04c2605681317816a04c75152813d3f17204c7a85481355ed6204c594d08131d537c04c234d70131db96c04c794d30130b537404c334d501338156404c332d10130bcb7804c5e2d6013151b6804c2c6d2013171b7004c54ad40131f2b6004c32ad00131ceb7ff8c566d7fe317076ff8c76ed3fe308eb77f8c741d5fe3097167f8c55c51fe3fbf17bf8c31dd6fe309dd6bf8f1fc52fe31d4973f8c2d254fe31e391ef071fc616e287f1a95283223f7e30b715df8c8ae5b7e333b94df8c5cc5d7e30cb155f8c322597e30bd745f8c5745e7e3168559f8da974126dd3f1e178a4fc62e72e3f18f9ca8fc61172c3f18f6ba0fc615aefdf1ed78af7c763e2ddf185d2a77c70be2edf19088ab7c62f7acdf18fdea37c61272f5f18acdad7c6119ad5f18a95a57c6105ae5f185d5a97c61536c5f19fcc857630be30b717cf8c546d73e30b1b6cf8c54ad33e31f2b74f8c566d53e3170764f8c7b6d13e33c8978f8d824c9ef1b1f185b8b47c7ede291f19088b87c62a36a1f18e8db07c6163681f18a95bfbc61656bef18f95b7bc639d69ef18b4dbbbc69862aef19ea0b3bc619128ef184248b683ede31e115b78c5ef5ade31fbd4b78da895cde31d255378c27658de30a9b4378c54adf5e3086b5d78c566c5109daf184dda6bc62b76eaf18eddaabc62a56caf18595a2bc63e56f2f18acdacbc62d36d2f1858da4bc64222e2f18bdea8bc63f7a648ce178c788d05e3f3e17e78f7dc579e30c776e78c277539e31db97678c844559e3151b6678c746d19e30b1b7a78c5c6d69e3152b6a78c2cad29e31f2b7278c32ad49e3159b6278c5c1d09e3169b7c78c76ed71e31d076c78c288d31e30c237478f83c551e3082d6478c2c4d11e317637878c2b8d61e31ee36878c276521e3b4e1056b783c63c46a0f18b71b03c62ec680f18e89bfdc62e26bf71849c8f783bee333b959e867dc75ee20ba2f7b8c2335d7c1af718f16b3dc63dfa8f718412bddc62b86b7718671b5dc63b0697718f1e876b3cee3cb517c8869dc616e2c771f2c88788b0ee317ff7db8c5ad576e3c3716db8f45c536e3173775b8c21bd56e3151f65b8c2c7d16e30c9f79b8c751561c1b371865cb4dc610c29371f9f0b8dc64ef2a371d9e8bb5c386e317ff41b8c30ddfae317cf5eb8c2cbdbae31f2f4eb8c5abd92e1ed718430ab5c6cfbacd71c570a35c68006f571cc18ad5c72aa2d571bba7a55c62acae5718f42a95c6190ac57184e9a15c62ba6f9718f29ae5c62aa6d9718b29a65c62b66e97184d9aa5c61816b750e4b8c751512e31db96a707c5c63feeb171b85b855dba2e3080148b8c24b5c2e31e2350b8c5ffd82e38bb140b8c5db5fce31f6d5f38c25f5bce3177d4f38c7df5dce308fd5738c5c5d9ce30bb74738c32bdece31f6f5b38c7c7dace30c5f4b38c7e8dcce3155f5338c75158ce31db94338eeec5f4e3175f5d38f31c5b4e30c5d4d38ccee5d4e32e415538c562d94e3178b4538fcf85e4e31f2b5938c794da4e30cd34938c76edc4e31dfb5138c202d84e308d34138c58b5f8e31e7d5e38c5e35b8e3163d4e38c7445d8e317e15638dae842c69cc71fc38a31c767a2f4718572ad1c63eca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d155d4c27459753178945d4fcf85e753b37159d4e2b85a7531daf49d4c7a3dc753151551d4c7a5587530adb41d4c54adfb5317075ed4c5d8dbb531f634ed4c2045db53e42956d4c5fc59b531e652c2e636a616e2f5a9857aad6a63ce2d5a98bc4a56a62a2ae5a9856da96a62a56c5a98fdd96dfb0b531e237cd4c781d735315076cd4c54ad33531f2b74d4c5c1d53531edb64d4d7d742ec589a98452bc6a62bcab1a9c254a3b83a353092d48d4c788dc35386a950d4c5d8d835336fb40d4c5c1dfd531f075f54c221dbd530c234f54c288ddd53152b5754c2cad9d531f2b4754c2a6ded5309fb5b54c236dad5341994b54c550dcd53173d5354c78758d5352852abb61aa63e7afaa9d554aeaa63e56daa98a83a6aa61446eaa985019066355530cdb6554c5bed15531dfb7954c261d65530c7d6954c2f8d25531e037154c280d4553f4a96154c308d05531e077e54d19457953152b6e54d55dd3953f0897654c7e6d5953155b6654c32c519531fb905827d2a616e2b4a98f21b52a615ea94a98edeb92a6b846a4a9a618b12a617121e70c254c3005f1531d715c54c78b5b153092d4c54c788dd1531dd55454c7845915308954454c3255e1530a955854c5605a153086d4854fcf85c153b3715054f28a581531f2b4054c7eadfe5316eb5f94c2fadbe530c1b4f94c336dde531edb5794c77ed9e5308874794c261dee5317635b94c7d8dae53e1294b94c308dce533a0d5394c241d8e531d074394c2c1df6530cb15d94c2cadb6530cab4d94c5aadd653154f5594d55dd96531e1b4594c74ede653171b5994c53ada65317d94994ebe45c6531daf5194fc4a586531ea14194c59c5fa538ae15e94ee8c5ba53f6294e94c5925da53171d5694c27859a531dad4694c2045ea531f3d5a94c5bb5aa5309ed4a94c5fc5ca530be35294c74cd8a531e034294c794df2531e8f5c94c274db25308f34c94c2215d253774f5494c2d9592532df94494c5d4429f1f129aa26ac4a64c02d1298ab8a44a613a20b68f094c7a0d425315436094c553d025355777f14c5f657c53f6296f14c7a853c5315a17714c2e855c53544d6714c2ddd1c530ae12efa7d8a715c2b629d314b58a617c696298f9eb98a769c20b76d314c73f58c5316034314c780df4531daf5d14c7a3db4531e954d14c2215d453f8295514c5d445bf1ca298fb5a28a61676f2298403ac8a62a0ed229d7c8a48a61846e2298511a88a63b5ec2298f41a08a639fafc298f4aaf0a615eadc2984b8a70a63ce2ec298f50ab0a63f22cc2984e8a30a715c2f4298b41ad0a63d1ed4298fb1a50a62a86e4298aa7a90a6110ac4298408a10a61822b828fc14c204570531d716c14c78b5305316237414c5fc550531d336414c2ccd105308b37814c794d605315536814c334d205309d37014c23cd40530c336014c76cd005316f37fe4c28ad7f9317cb6fe4ddd3d3f937ca777e4c2e8d5f931ee567e4c2d951f9316d57be4c544d6f9314f96be4c2c752f9309ed0ed679f261802a7c98496b1f27769287c9844abef26192abbc9854ab6f2610da9bc98f36baf2615deabc9f9f0b2f2766e28bc9da64bcf27c592b3c98452b4f262bca93c9dee4b8f263e56a3c98a83b0f26184683c98511bf7263d06edc8dee4c788dbb931dbb4ee4c221cb949edc98eb8ab7263c5acdc98f11a37263ed6f5c9858dad72610b6d5c98f2da57261676e5c9865da9726100ec5c9d7c8a1727b592f9c98416ae7261376d9c985dda67262a56e9c98655aa72639f6c9c98b83a272617f6f1c98bb1ac72615c6d1c98f01a472618fae1c98f47a87263b7ac1c98b1ca07262fb2fec984d2afb262f32dec98aa7a7b263d42eec98442abb263deacec9c570a3b277462f6c98618adb261022d6c98bf8a5b261666e6c98aa9a9b263b66c6c98b79a1b26140afac98bf0aeb26113a0be8ed64c2dc535931f897564c253555931e716564c55c5159316837964ce705659316f96964c5a6525930c697d0478b263c46a2c9a3eeb0b27049282c98bb1bf3263e56bcc98b83b732616769cc98403bb3262a0eacc98a95b33275f228cc98511bd32615b6d0c8da64c788da99317a34a64e5d25c993e0c95264c20b5899315bb4264c76edf19317bb5c64c2cadb1931f2b4c64c5aadd1931d3b5464c7fed919315074464c576de193af915864c288da19315154864c24942d05e0c985b8a83263f12c0c98524a03262a2aff49856dafd263db6df498aeda7d262a56ef498f95abd262d56cf498b83a3d263ed6f7498a83add262f76d749a952879c32e931e2373a4c5c4d4e930c2363a4c781d0e93152b7da4c7cec2de9bb49f5a4b6d2725128e88cda4faec41801eb498600aad263c46cb49c9a4a2d279292f349d2a4acd262e26d349f5d88308b2693092d71a4c788d4693094d61a4c20b5069309bb7ea4c76ed7a930bbb6ea4c54ad3a931f2b76a4c32ad5a931fbb66a4c541d1a930bfb7aa4c308d6a930a236aa4c2b8d2a930a0372a4cd7d418f9a549dca4b1526105a854984ddbe526aefe1dbadca4c2dc5b2930a494ca4c5455d2930adb54a4d5dfc3db5c9498f11a25264b721762f8a4c2dc562930c8968a4c73ad229316eb70a4c27ad4293152b60a4c7cad029316ab7f24c59ad7c930b6b6f24c26ed3c931e077724c31ed5c930a876724fc9251c932e417b24c30056c931e236b24c56052c930aef7324c308d4c930a236324ea9250c930b137d24c5d8d74930af56d24c580d34931e037524c20c43ce1aa498f11b2926105a8a498b718a58be493f1311cdc6c92616e2d2498f24a49263fe2e249d5c4a892613bac24985779b13304931dbb7e24cc7041059bc498f11b712616d69c498fb5bb12629d6ac498a95b31263e568c498b55bd1262e0eb4498f6db5126160e9449a4ee85d8bc8932e415224c7cad88931f5b4224c7b6df0931ebb5c24c76edb09308874c24f4125d093082d5424c3335909308c94424c5d25e09317635824d20cc2a29d0498496a41263c46e0498eeaa81279f12c049a5d2a0126d0caff898611afe261446) (ReplayFast.packedGroup 6 0x1f4d5accc2b6dab3309bb4accc31adcb331d9b52ccc22ed8b33151542ccc20b5f3330a115cccc5bd5b3331e254cccc5e35d3330b3954ccc7a0d93331e8f44ccc5da5e3330a0558ccc2bcda33316f348ccc794dc333155350ccc332d83331fcb40ccc762dfd331dcb4fb86fa6616e2de99c34ca7a6767a2ee99845caba6616eece99d34ca3a67d932f6998644ada66f44ad6998466a5a661976e6998f95a09234d331e23634cc5e8d1531869985b8bea663d42ba9984b8b6a6616d69a998a95baa6639d6aa998f9db2a66f44a0c88c54cecf45e5331f39594cc22e5a5330c0f494cc2dddc5331f4d514cc7bd585330cbb414cc7cadf9330c1b5e4cdaf947a81dc998400a7266c66a0c80f64cc788d59331ceb664cc27ad1933152b7a4cc5aad69330adb6a4cc2a1cf7919499b05185babc9338499524cc2b9d89338ee1064b612661002f89985b8ae2663c46d899cd8ca62663a2ae89985d7aa2661202c8998580a226639def09984eeac2672132d099f224a0da321330b71704cc7fc541330a89604cc788d0133eb497f8cc5b357e33d3696f8cc75c53e331e23778cc57955e330c93678ccb9051e33d1a97b8cc7cad6e331d776b8cc2b852e330811738cc5fc54e332c01638cc2ccd0e331e537d8cc554d7633080b6d8cc542c90599b19c18cbac663f5eab19c77082a7b96331fa5458cc788de6331fab598cc226da6331e9b498cc221dc6331659518cc5d8d86331f3d1bc160c67ea32fd198477af4671dc20b5eee8cc23cd3a3314f3768cc794d5a331553668cc74cd1a3315d364447d4673ad2b5198f9cb546611729519865cb94662dcaa5198b32b14663aca85198fb2be4674492b9198600b6466125a9919c5b4ba466112aa919864ab2466152a89198ac0bc4663f02b1198436b446615de911985bbb8466181ea119c80cb0467483281198af2bf866174abe1984d2b78662f4a9e19f8a4bb866f06aae198f95b386616368e19842dbd8663cb6b619859db5866100e96198a83b986610f2a619d7c8b1866144686198ed7be86639faba198f4ab6867c8329a198f47ba8662d06aa1984a6b28663e7a8a198416bc8661376b2198addb4866177692198a95b88661656a2198655b086639d682198ff5bf0662d36bc1985fdb706618fa9c198b1cbb0661472ac198bccb306642228c198eecbd0663d42b4198f94b50663ec29419b19ab1ba3c83309d1291d6906616e2c419dc0ca10663fe2f819da64b8b2370331e236c0cfc5253033f019740cc5e8d50332827640cc541d10331f2b32517c066f06ab0198f95b406619767a24c80cc7535c03316cd500ce0065803308cd78a46006616e2ffe98f11affa63fe2dfe98e92a7fa71fd2efe98bd1abfa61626cfe99b7d8308b1fd30b717bf4c788d6fd395e96bf4ef1252fd385a973f4c54554fd30c2363f4c288d0fd30adb7df4c5b6d77d309db6df4c576d37d31e8375f4c73f557d3152b65f4c2cad17d30cab79f4c5aad67d3170769f4c5a6d27d30bfb71f4c5eed47d352a561f4c5d8d07d31e717ef4c7d8d7bd31f3d6ef4c780d3bd31f9176f4c2e255bd30c7d66f4c7a3d1bd30bd97af4c32f56bd31f296af4cbbc4f07d95e9cbb4b97a63ec6a5e98f9eb17a775d285e98f03be7a6120eb9e98a83b67a63a0e99e98a95ba7a61656a9e98f95b27a6195689e98e75bc7a63fd6b1e98e9db47a63d0e91e98f6db87a63bf6a1e9a618b07a62e3681e9d7c8bfba617c6bee9aa26b7ba618fa9ee98fb0bbba63b5eaee98e7eb3ba63c068ee98f50bdba62c72b6e9b19ab5ba63d2a96e98f47b9ba64222a6e98f94b1ba7f5d286e98ba892333f5d326f904006eba61002dae98611a6ba61446eae98f41aaba639facae98b01a2ba63c06f2e98ed7acba63d1ed2e9f274a4ba63e56e2e98b75a8ba61836c2e98efda0ba618fafce9865eaf3a62c72dce9851ca73a6c66aece9bc1fab3a763e2cce98f29a33a63e52f4e98479ad3a629f2d4e98bf0a53a62ea20c80f274c2dc549d31f6b6274c2c6d09d30af57c74c79c571d31f916c74c2e2531d3f7697474c54ad51d31ceb6474c7fad11d3df697874c31f561d315fb6874c2cad21d3169b7074c2f6541d31f296074c53e501d308f37fb4c794d7ed31d33277a77da6197a9f698b1cbbda6f07eaf699088b3da63ca68f698f948dbc3eed30a9b5bb4c27edaed362850eec65da6fcbae7699b7da9da63e56c7698611a1da61446fb698fb5aeda61676db698403a6da615eaeb69d7c8aada63ce2cb6984e885a0b16d38ee179b4c223d66d370b70afb74da7c6d293698589b75a3c6d3bc4951b4e16a586d38da9061160da616e2fd698644af5a64f7216eaeeb4e6d2418459d69d924bb5a7e292ad698544b35a744928d6985b8bd5a63c46b569f3e4b55a63a9a95698b66b95a7f0d2a5698577b15a65c8285698f95be5a614d6b9698b75b65a6113699698f4dba5a61736a969866db25a63db689698a7dbc5a62df6b1698efdb45a6110e9169fe34b85a62ec6a1698b92b05a6f26a81698a8abf9a714d2be698495b79a62a569e6985b5bb9a62a36ae69e334b39a63d428e69eaa8bd9a6d996b6698f9eb59a6aaee96698b2cb99a61962a669e254877638cd3092d4334c25c5f4d326015d34c5e65b4d30cb14d34d55ddd4d37c0d5534c58e594d30a1d063e629a6125af269b37eac9a6eabad269beaea49a62f32e269aabba89a7e112c2698b0ca09a65c320c7cfe34c2dc578d3092d6e34c788d38d31dd57634c5e8d58d30c936634c7c4d18d315157a34c31f568d317896a34c749528d308bd7234f554548d30a1d6234c7a8508d37a1d13007e1a6125ab8698f11b61a63baa9869cfd4ba1a62f46a8698589b21a63e2688698611bc1a6120eb0698a83b41a66df690698595b81a63e56a0698e92b01a611f680698efdbfea618fabfa9845eb7ea610da9b48cfd4c75c5df530b7157d4c788d9f5389a947d4ef125ef5385a95bd4c308daf530a234bd4c7a0dcf531cfd53d4c550d8f530af543d4e36a5f75309715dd4c79c5b7531ea14dd4c7e45d753))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x551d78dcfe2e563730a0f68dcd9bf523731e4d70dcc57454373092b60dcc20b50373152b7f5cd55dd7d730b6b138277ae6bcba0a76cf5cc2dc5dd731e23575cc292498a9ceb99310820b31d731ea17b5cc56856d730ba16b5cc2dc52d73092d735cc788d4d731dd5635ccb9050d73650d7d5cc7cad75730c1b6d5cc226d35731e9b755cc336d55731edb655cc76ed157314fb795cc77ed65730887695cf5ce525730baf715cf52e545731d25615cc2925057317897e5cc5c957973082d6e5cc55c539731763765cc23ad59731f13665cc32ad19730c7d7a5cc5c6d69737fdf045e752e62a2a94b9fc5cb92e63aeea4b98570b12e6182284b9aefa8203bf1730b715c5cd3d2db17316594c5cdaeddd173d0b9545cc312591730b89445cc20b5e173aa09585cd9edcaaedd0b985b8a42e63c46e0b98eeca82e63db2c0b98f9ea02e62ec6ff398649afce6105adf398fc4a7ce75412ef398ab8abce6c486fd38e79cc7ce51e7308b97b9cc203d6e7370b70ebb75ce6abda97398b29b9ce612a6a7398ea9b1ce63ca687398aa9bece616a6bb398405b6ce62a169b398b99bace7e4c2ab398eb8b2ce62c468b398546bcce62d1ab33984c6b4ce612229339beffb8ce6106aa3398b1eb0ce62eaa8339a84a831f3fa736bb75e9cc29a4d8eddd398600a74e63ae2ed398496ab4e63a2acd39844aa34e6152af5398fd7ad4e611ded539d76ca54e77db2e5398400a94e767a2c5398f9ca14e61172f9398572ae4e62dcad9398fb2a64e6181ee93985bbaa4e7bf22c9398e92a24e63b5ef139cf6cac4e75f22d1398658a44e62a76e1398e9da84e61676c1398b9da04e62a56fe398595af8e63e56de398b55a78e639d6ee398ff5ab8e63f36ce398b83a38e62bf6f6399ea0ad8e69862d63984ada58e610f2e6398fb1a98e63ec2c639f20ca18e6c66afa398f47ae8e7f5d2da398500a68e62b2aea39acadaa8e6fa42414ce51cc300514730b71791cc24b564730c5d691cc5ef524731fbd711cfe36544731ff1611cc2a250473c0397e1ce60e578731d156e1cc225538730a95761cc2b9d58731faf661cc23bd1873fed97a1cecf45687308b96a1cc2b9528731f65721cc2ddd4873df91621cc749508731daf7c1cc54557073af916c1cccd642db598399cdcba0e63f76a8398b3db20e62a5688398b55bc0e7ddc2b03985b8b40e616d69039856db80e62ae2a0398bc485453807315e5401ce9f65ffb30ae736266ff662ba2dfd984e8a7f6613ceefd98f33abf663bfacfd98bfaa3f67e9c2f7d98f4aadf6617e6d7d991f4831d32fb31ed173ecc5b842c91a7d9c3ecb1f663a2a6c4cc3ecfbb65f7b3fed95decc2005b7b30c014decc75c5d7b3092d55ecf7b6597b3b3d145ecc7ce5e7b308b959ecc2b95a7b31f6549ecf7e45c7b36c4d51ecc225587b30a9541ecc2dddfbb30c0f5eecc76bdbbb3af914eecc7935dbb315d156ecc54ed9bb30b3b46ecc54adebb31f2b5aecc73adabb31feb4aecc2fadcbb33d4152ecc59258bb31f6342ecc7d85f3b363355cecfeba5b3b30a014cecc5655d3b37d2154ecc204593b317f144ecc74cde3b31e5358ecc2b4da3b31df348ecc202dc3b3168b50ecc92bd83b316d540ecde164ce99fed98eb8afb6657f255ecef6cc23bcd8999ed986588553bddb31faf36266bb661802ced98f16a3b66125af6d98e8aadb66112ad6d9854aa5b663f5ee6d98477a9b6749b2c6d98ed7a1b662feafad98f4aaeb6769b2dad9aaf6a6b661742ead98b29aab663aa6cad98ba9a2b6611a6f2d98f29acb6616a6d2d98fa9a4b6619a6e2d98be9a8b663be6c2d98b85a0b661996fcd985e5af3661616dcd98bc5a736619aaecd9915cab3664372ccd9862aa33662b6af4d98ac29597369b3b3d16a6cd991d29b30ae5726cc7d94f979a4d98ae8b13675f2284d9b692879c3f1b30c015c6cc2dc5b1b3092d4c6cdb135d1b31d15546cc225591b30c95446cc2a55e1b30ae7586cc7ebda1b308ef486cc5605c1b31f81506cc79b581b38c59406cc5795feb3cb595face1a65beb3b3d14facc7ce5deb30ae557acc7d959eb30c0f47acf7e45eeb30ba55bacc76bdaeb30c894bacc73adceb30aeb53acc5bad8eb3152b43acc2cadf6b31f2b5dacc2dadb6b31d5b4dacc22edd6b30a0755acc216cbc49cb5985b8a2d662c46f3598f11acd663baad3598f08a4d661692e3598644a8d6639d6c35984f5a0d662a56fd598b55af5661756dd5985b5a75661536ed598a9dab5662d0ecd598543a35663dc2f559db2cad56767a2d5598f9ca55661172e5598572a95662dcac5598eb2a15663ecaf9598607ae56616eed959efc8a65662f4ae95984d2aa56617b2c9598ed7a25666cd2f1598bb1ac5662a9ed1598f94a456618d2e15985f1a856616eac1598fb1a05663d1efe598e7eaf9663f22de598a7ca796611e6ee598a79ab9663ca6ce598aa9a39662b96f6598565b31636cb316236b2cc788d2cb31ea1732cd57b54cb31571632cc594d0cb31d537d2cc234d74b31e536d2cc2d4d34b30cd3752cc332d54b30bcb652cc5e2d14b322b9792cc32c564b3154f692cc5a1524b36a5d712cc76bd44b317d1612cc304504b30c0f7e2cc5e9578b334696e2cc5d8d38b30be3762cc7d8d58b31cfd662cce7a417458c5985b8bd1662c46b459df4cb516618629459cdccb91663d42a459aaf6b11662b4284598b29be1663aa6b8598469b61663ca6985985a9ba16619a6a8598665b21663f9688598b99bc1661796b0598bc5b416771c29059915cb81661962a0598b98b01662a9e80598644bfe662d0abf998e75b7e66d4ba9f998a95bbe663b5eaf9985b5b3e6613768f998ab8bde662fa2b7998f47b5e66182297998607b9e66adeaa799f64cb1e662fc687998fa6bee661746bb998416b6e662f1aaf70cdccc2dc5d733162355ccc78459733b3d145ccc7ce5e73308b959ccc5b95a733166549ccc7d95c7330c0f51ccc2ddd87330cb141ccc5cc5fb33154f5eccc3225bb331ceb4eccc2baddb33ec9956ccc54ad9b330b2b46ccc5f8deb33) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9685d042b9a17e7c2a6858608b1a1616e28685c442bea162e1eba85efb8b6a1667729a858f50baa162b42aa85aaf6b2a165c828a85b286bca162ca6b2858ea9b4a163e5692858644b8a163ca6a28585a9b0a16183682858eddbf2162df6bc858efdb72163c929c858405bb2161996ac8585e5b32165daa8c85915cbd2162bc2b4858b98b5216119a9485baaeb9217520aa4858416b1216199284858bccbe2162d0ab885ed70b62162f1a98858fd2ba217e112a885846ab2216fdde1634c442c2dc5e10b2e415842c7cada10b16eb4842c306dc10b6be50644682163e72c085845ca02161972ff058572afc162ccadf058fb2a7c173372ef0585b8abc17260acf058f50a3c16abdaf7058469adc1619a6d7058bc5a5c166772e705ef5ca9c16aa3ac7059720a1c16ca1afb058f95aec161912db05baaea6c161836eb058f6daac178c0acb058b98a2c16119af3058bccacc162bcad305c184b4f83260bf1057182c2975460b33b96182c562d060b1d8b7e82c794d7a0b15536e82c77cd3a0b0c337682c76cd5a0b16f36682c2dc51a0b2e417a82c7cad6a0b16eb6a82c306d2a0b0c897282c79254a0b15e16282c5f850a0b54fd7c82c2fa5720b0ac36c82c24c5320b0a057482dd475520b0bf76482c5cc5120b08cd52847c41616e2b1058f08b4417bd7291059720b8416aa3aa1058f95b041614d681058b75bf8161836be058f6db781619129e058b98bb8178c0aae058466b38162bca8e058664bd8162c22b6058630b581706129605baae85e63cc0b0a393a66698162e626f5ce302f2c642a29860585b8be8163fe2ba058544b68172ef29a058400ba8163ae2aa058f16b28163c228a0584aebc81614bab205ee7cb4817200a92058440b88161522a2058f48b081615ce8205858bbf0163b5abc059720b701782f29c058ac5bb0163e56ac058f50b301618c28c058530bd0163ca6b4058fd5b501614d6940584e9b901611e6a4058508b1017a00a8405d17cbe01610ceb805c4bcb601615c298058ae8ba01613a2a8058448b201613ce88058f33bc01616cab00584728dcdba00b551d48bc64017000ae0058e8aa80161822c005a90e8203b000b1e2d7ffcc588d7ff31dd56ffcc78453ff3eef977fcc55f55ff30b7d67fcc7a8d1ff308ef7bfccb9056ff3c1796bfcc7cad2ff31ea173fcd9bf54ff30a6163fcc7ead0ff30beb7dfcc226d77f31e9b6dfcc336d37f31edb75fcc76ed57f3088765fcc24ad17f31d2b79fcc22ad67f3151569fcc54ad27f30b2b71fcc32ad47f30b6b61fcc22ed07f3093b7efce17e57bf309e16efce8be53bf31ef776fce2b855bf3dd1966fcf47e51bf3bdc97afcec9856bf316cd6afcc313d2bf3164972fcc56154bf317c562fcc7e442ef185f985b8be7e63c46b9f9aa8eb67e62e1e99f98b2cba7e63e72a9f9c570b27e7a3f289f98bb1bc7e610cab1f98f9eb99a3a3f31e2348fcc324dc3f3171350fcc20b583f31e4d40fcc5fbdfdf31db55f7cc7a55bdf317f54f7ccd1542de9eef98eb8abbe63c5acef98ed6a3be61716f6f985a9adbe62e66d6f9cd7ca5be74df2e6f98fd7897e34df31d71637cf6be50df31f397d7cc97e575f3551d0b0776be75f72f3e0cd7cc75c5d5f31623557cff3e595f3a2f9457cfcf85e5f30a8d597cc2635a5f31f77497cc2b85c5f317e13fdf68be63e72c2f9845ca0be687da0a76fe7cc7ebd79f3c4f905bb773e63c5a9cf985e2bb3e63a4aacf98492b33e62e4a8cf9cc7cbd3e709f2b4f98e8ab53e63f5e94f98477b93e616eea4f98ed6b13e61172f3e0c27ccb905f1f31f2b5c7cc76edb1f308874f5c663e61002e8f98eb8aa3e62c46c8f98f11a23e61102f0f98548ac3e63d22d0f984f8a43e615cee0f9858ba83e63ccec0f999dca03e65c82ff798ac2afde62b16df7985c5a7de63e56ef798f29abde616a6cf798443a3de611e6f77985e5adde62ec6d779a3ed85de32ef3080173bcc75c54ef30b7163bce85e50ef30a917dbcc264576f30ae76dbcf2de536f30a4975bcc5c9556f3cc790f1172de63c228b79f0bcbcde62a2ab3799720b4de782f293798630b8de614c2a3798f95b0de63d428379b37ebf5e63f56bd798535b75e619b69d798eddbb5e77fb2ad798495b35e611568d798508bd5e62a56b5798655b55e616d69579852db95e618b6a5798f38b15e673828579c4bcbe5e6aa3ab979f20cb65e63cce9979d7ecba5e613cea9798f26b25e720f2082cc4bcc7755e2f31e1158bcc2785a2f3462348bcc304414cde17993dc87b6b42f3dd396a3c705e616e281798496bf9e63c46be798eeab79e65c829e79b286bb9e63e56ae798535b39e611368e798f4dbd9e61736b679866db59e63db696798eddb99e629f6a6798b7db19e63bf686798443be9e62a2aba79fc5cb69e704f29a798416ba9e77b92aa7984a6b29e63f128a798449bc9e62ae2b279863eb49e611d69279845eb89e61956a279850eb09e62e362600c13cc788df8f30c935e3cc5d8db8f379354e3cdd575d8f3c669563cf8f8514d1cc799720a31e63e56f4798eddad1e6110eceb8ea3ce3ae528f30b19723ccb90548f31f2b623cc7ead08f30a6b7c3cc5bad70f30beb6c3cc226d30f31e9b743cc2e6d50f30cdb643cc7b6d10f31dbb783cc5bed60f31dfb683cc221dc0f190798658955dbc0f31d71503cc2dc580f31623403cc788dff73fdb95fdcc7a35bf73aeb94fdcc5455df73cfb957dcd54751f71cfb9fbdca3ee61822160efbdcc788d6f731dd56bdcc78452f7317a573dcc5d8d4f73bdc963dcec9850f7379357ddcc563d77738a696ddcc24ad3773152b75dcc2dad5773151b65dcf19a51773a4e179dcc318567730a6169dcc5bbd27730a1171dcc278547731dfd61dcf3f6507731f9123117f6e61002bdb98f16b76e73d729db98a8abb6e76b72adb9858ab36e62e2a8db9e79cbd6e715c216d4dadcc75c5ab73c5b94adce2b85cb73f4e152dccb61551a1c5b98f9ca16e61172f9b98572ae6e63ecad9b9d4dca66e63deee9b9aa8e85c3b5373df9164dcf7ae51373) (ReplayFast.packedGroup 6 0xdca585a9a729619a6eca58665ab2961796cca58bc5a32964572f4a599dcbaac3694b17ff6a52f8915294b17397252c2b95494b2e416252c3175094bd8e17c52f7e4417ddb8a58ea2ac293b14b08114c52c5fc5d14b1fc55452c2795914b16a54452c2e8de14b0c4d57b86c2963b72d0a58496a42963c46e0a5eb12a82963adac0a58aeea0296107aff25861eafc96147adf258b0ba7c96156eef258a97abc963cdecf258f0fa3c9614bef725e910adc9618bad725ec92a5c963e72e725845ca9c9615cac7258eb2a1c963ecafb258e87aec9615eedb2584eea6c963cbeeb25f292aac97bf22cb258ef7a2c9709c2f3258f95acc963f56d3258b75a4c961836e3258f4da8c961736c325fa92a0c963a82fd25f692af4963a4add2584eca74963d323424f692c77555a4b1e116692cde0d1a4b1ee15a927d4962fc2dc98da92c5765aa4b15e54a92c7a641271e52585d0a9496abdac5258f88a14962ca6f9258f29ae4961966478cec92fcf85324b09dd7492c797d524be2456492c2e85124b55ed7892c594d624b1d536892c794d224b0b537092c332d424b17336092c2f2d024b22b97f12c94957c4b788d6f12dd4353c4b1fe97712c7cad5c4b0ccf6712e13851c4b16857b12da9743bddb6258f2cad383ac4b08014b12c78b5cc4b9fc55312c28a58c4b1e294312c769df44b17d75d12c28ddb44b15374d12ee095d44b6c4d5512f4895944b1f394512c22e5e44b16d75912d547419add225c612a48963ae2e2258408a88961822c2258bf8a08962daefc258e99af096aa3adc258f29a709619aeec2584e9ab0963ce6cc25857098733184b1ec97a12c3385684b08916a12c574d284b15537212c25cd484b0c116212c5b5d084b551d7c12d5fb419adb8258f50b6096d89a98259720ba096ca1aa8258f95b209614d68825d812bc096182216d6d812c2dc5a04b1e114812e9815c04b0c895012f05e5804b17894012c2125ff8baa095fe2da0cc8c45dfc58f7e82de33f8b1d7177e2c588d5f8bff4567e2c2fc51f8b08c57be2c5b156f8b0b676be2c573d2f8b1dcf73e2c24bd4f8b08af63e2c7dc50f8b1cf17de2c5c8d778bfdc56de2c7a85378b6c4d75e2c2dc5578b2e4165e2d9435178b1f2b79e2c3045678b17f769e2e9815278b0c8971e2f05e5478b084961e2c5e25078b15e123117f716907ebdc58572b7716d89a9dc59720bb7163e56adc58efdb3716110e8dc5ed62bd7172b8a80c4dae2c31a5ab8b1e250f6c657161002e5c58f11a97162bc2c5c58608a17162fc2f9c58a88ae7162a6ad9c58bfba6716aa3ae9c5a411aa716887ac9c584bba27162ec6f1c5cb62ac7168202d1c584aca47162c7ae1c585eaa87171d8ac1c58547a07161352fec59600afb161902dec58f29a7b1611a6eec58ef9abb1619a6cec5965b85b531d8b0b717b62c54956d8b42d96b62c232564c196c58f39b9b1612e6a6c58f29b1b162aa686c58ac5beb165802bac585f9a6313b58b80c54d62c5785d58b0c115562c5f85958b15114562c5fdde58b551d5962d208da58b09774962c7535c58becc55162d0405858b1e734162c55cdf98b1e535e62c334db98b2c014e62c782dc689ecc58400ab3162c7accc5849ea331618faf4c5865ead317d18ad4c5845aa53161216e4c58a85a93163ca6c4c58aa9a13163be6f8c584a9ae3163b16d8c58640a631667728ce0f462c78b5518b1fff6462c3155118b1dad7862de7b5618b158b6862dfefd218b6fa17062c794d418b17f56062c5a2c149980c5c77087abbfe8b1e2d5fa2c588dbe8bbe454fa2c2ab5de8b1ddd57a2c7f759e8b15a347a2c285dee8b096f51a26dd17968ad7458f29a5d162ca6e7458e99a9d16582ac745bba7a1d162ba6fb458aa9aed161816db458400a6d162fc2eb45964aaad17c68a0c80e5a2c274d168b080b79a2d16a5668b1ec969a2cb255268b2df971a2c56541869a345e2a2b0d163d428345aaf6bf5162ca6bd458f29b75163ce69d458b88bb516d89aad45b286b3517328a8d4585b8bd5174c0ab545aa8eb5516191295458e7bb951782f2a54585e2904038a8b6c4d42a2cb905f28b1f2b5ca2c7b6db28be9454ca2c30442a1de945aa8eaa51639eec945845ca2517828af14585e2ac5162f8ad1458a8aa45162f1ee14585d2a85162f4ab260e0a2d9365028b41017f22d707c5829be458600b791616e29e458496bb917c932ae458fa1b391794728e45c302bd917d70ab6458e8ab5916192a9645854ab991615cea6458fd7b191611de86458ac0be9163f02ba458436b691618229a458607ba917448aaa458644b2916174a8a45bd12bc916119ab245865db49163e569245ab4da0923c48bf3e16fb8689163c22c2458e75a091615d6fc458f75af11613d6dc458a95a71161656ec458655ab1162d56cc4585d5a311616d6f4458b0dad1162a36d445854da511615b6e44584fda911618d6c4458ecda11161176f845864dae116150ed845cfc2a6116174ae84584d2aa1162f4ac8458508a21162a9ef045d5c2ac1162d0ad045fe7ca411616eee045cbc2a81166772c045845ca011615c2ff858f50afe162b42df85a0ce95bd33f0b1e1177c2c54555f0bc78567c2c7a851f0b97857bc2fb2656f0b65dd6bc2de89414219785fe7cb9e1616eea785845cb7dc38f0b157143c2c9805f70b1cf95dc2c2da5b70bec994dc2c56f4f0edeb85e5c2a0e13570be6053ef672e1616e28b859720bce163e56b3858b75b4e163eb693858f5db8e163b76a3858644b0e176b0a9178c1c2e1615fb0b0b715ec2cb905bb0b1f2b4ec2c5baddb0b1f5b56c2c7aed9b0b1dbb46c2c3225eb0bc5855ac2d5475ab0ba6054ac2c2e95cb0b66fd52c2e06148cddc58586088203b0b0b96857cc2e3ee5730b0b716cc2cb905330b551d74c2c7cad530b16eb64c2c7d6d130b1edb78c2c7aed630b1dbb68c2c3225230b0ba570c2e9815430b151560c2d9bf5030b092b7f42c54ad7d0b0b6b6f42c788d3d0b1dd57742c5cc55d0b08cd6742c79c51d0b082d7b42c778d6d0b1f256b42c5f442a99))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf15860882fdb9e2b2805478ac781dee2b09075b8ac741dae2b152b4b8ac2cadce2b0cab538ac7c6d8e2b169b438ac5c6d2c29fb158496aec563c46db15841ea6c56147aeb15852faac563cbecb158fc7a2c576c4af31584eeacc563b72d315857ba4c56e41ae3158634a8c563c4a3ecce18ac2005062b0c017e8ac78b57a2bba156e8ac2cb53a2b08ad768ac2d7d5a2b16cf668ac313d1a2b0ab57a8addd3d6a2b09dd6a8ac76e52a2b09d3728ac574d4a2b1dd3628aca0150a2b1e537c8ac554d722b0b536c8ac781d322b0907748ac741d522b1653648ac5b4d122b152b788ac2cad622b0cab688ac24ad222b1f1b708ac5a6d422b171b608ae5855022b1ef77f0ac2b857c2b17e16f0ac32053c2b1d41770ac56555c2b1541670acc9551c2b0a197b0ac2ec56c2b21116b0ac7ca4118196158634b985666aea6158f12b1857d82a86158fccbe8562cb22018dd0aed895b42b1db94d0addd3dd42b09d3550ac794d942b1653450af4855e42bd551590ad7a6d1d11d2158400a48562fc2e2158640a88563a82c21584eea0857882afc158608af056fc0edc1585fba70563beeec158600ab056500acc158f03a30563a0ef4158a95ad0561956d4158495a50562e36e4158aa0a9056143252e6e20ac3005082b16777c0ac79dd702b28056c0ac781d302b152b740ac550d502b092b640ac556d102b1541780ac2865602b1eb1680ac5c15202b09a5700ac304414eda0158fb2b0056168aa764c00ac5ffdffcb0ac95ff2c2725bfcb08e54ff2c2b95dfcb2c1557f2c74cd9fcb173347f2c794defcb0b535bf2c77cdafcb0b8b4bf2e1f95cfcba76553f2c757d8fcb174505ab61f963c5afbe58b11aef96156adbe5f9f2a6f963bbaebe58beeadd1357cb1f4d77b872f96194e8be5db128751be7cbbde559f2c25f5a7cb0ca749f2c7c5dc7cb17b751f2c2abd87cb089f41f2c5d5dfbcbb8a545d86f7976c4adde5c552a77963b72ede5c272ab7963a8acde58600a3796125af5e5d772ad79775cad5e58496a57963c46e5e5ccf2a97962edac5e58bbea17963efaf9e58553ae796112ed9e5ddd885d7b33cb89e574f2e079553cb1ea764f2c27758dc989e58600bc79616e2b1e58f20b4796161291e58b84b8796152ea1e5a31fb079613ba5c22c0f2fb395fdcb086f5f72c5a7dbdcb4dfd4f72c2775ddcb27b90edd6bb96125acee58f11a3b962adaf6e585b6adb963ac6d6e585b1a5b963a4ee6e5848ba9b97a14a3fe4e372c30050dcb092d7d72e2b9575cb15296d72c74a535cb0b297572c30dd55cb17376572c7edd85e18ae58608bcb97e9cab2e5e172b4b963b8e92e58f73b8b962f9ea2e58437a0b9385cbcce57e7260b97ac4a8770fe72e3d9579cbece56e72c751d39cb7fa705a37b3970ee2ace5e1b8b589399cb1e0f4672dc2dc11edf4e58496ad3962edad4e5ab0187c3b29cb0c017272c2dc549cb17616272ed7142e8d84e5846bbe3963eaeb8e58fcbb63963aae98e5862bba396188ea8e58f4bb23962b4e88e584cbbc396168ab0e584eeb4396182290e5a9c38565bc1cb0bf55072e039581cb150d7c3060397becaff659e0aafd96111a76fcefb2d8af53ecbaf6577b2cb15c4c29af658eb2b3d97ceca2614c7b2c3005eecb1e415bb2c319daecb6e370b3365d975e820aeef3b2de91440a5a7658bffb1d963ffe876584afbed962abebb658b93b6d963a2e9b658adbbad962e5eab658f97b2d963ade8b6585b7bcd963a3eb365858fb4d963f3e9365842fb8d962b3ea365db32b0d9617ea83658bffbf59792cabd65963ab759732ca9d6584e4bb5963dcaad65960ab359616ae8d658e99bd5962e66b5658459b55963e1a95658f29b959616a6a5658669b159617de85658665be5961716b9658be5b659667726a5cccb2c5ad5d2cb73ed54b2e2b85a749c9658572a25962d6af165963aac5962ffed165f5d2a459742cae1658e8682d5b42cb080160b2c75c502cb17ff7f32da6ad7ccb0c716f32c29c53ccb0a317732c24855ccb160d6732c2fbd1ccb20537b32c29444929b665fd32a7193accb17ff4b32ccee5cccbf4e15332e138417ddc665c3b8a1996196a85a4fd32c200574cb17ff6d32e299534cb0ac97532c7f2554cb0b576532c5ad5f8c98a658b5abc997a4cab2658572b8913a4cb17ff4932f8915c4cb17395132c7ce584cb08b94132e4e94161dfc658606af196d356dc65f5d28c4fb38cb17ff7632d780d58cb1d5f6632e019518cb94657a32c2d5d68cb1fc96a32c26e5d26194658bffb91961392a465e432b1196161e846584dcae193f0cb6f430f116e1962d6ad86585f09c30b30cb1e237432c288d50cb8a4906117219615728865d032bc1968186b065863db41963e5690658b75b8196560a4682d032c5ad580cbdfa531a1601962ffeffa5d770afe96117216f6efd2c5ffd3f4b0a5577d2dc10d5f4b6c4367d2d1a0d1f4b62bd7bd2c7cad6f4b20536bd2d530c17dd97a5b3e2b9e962ae2a7a58600b1e9616e287a58b98bee961162bba58644b6e962a829ba58fc4a5f63d74b0a3355d2c24cd974b1e5345d2c7d4de74b158b59d2c7fcda74b33b9537064e96156ae3a5dad2a8e96bc06c3a5d8d2a0e962e0efda58443af6962a56dda58f95a769616d6eda58b95ab6971b4acda58fd09019b1b4b17ff7ad2f4a9416adb5a58bffb56970b4a95a58fd0b969680cea5a58eafb16962fc26342c2d2c5ffdf34b0b575cd2f86950ee1d9a58bc282d5b334b1fc574d2c3145534b7ddf64d2dfddd134b16a505d17c696ed5e0958d8d2c788da34b0b9348d2c7e4c2ec5e1a58bffa86963baac1a58f08a0696136afea5861dafa961476dea58a95a7a963e56eea58495aba963f76cea58fb5a3a961636f6a5e952ada963abed6a5c352a5a97b3c2e6a58f50a9a968186c6a5a6618de030d4b17ff7d52c5ce5754b1f396d52c22e5354b0b0f7552c5bdd554b66fd6552d030cca958aa593bcbca968006b2a5cc189750ba54ba2a54952f8915c54b1f655a5268a96abdac2a58b29a0a963aa6fca58469af2963ca6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edb769ac76ed5a6b0887669ac261d1a6be0557a9aff2556a6b1d256a9ac32252a6b08cd529a794d63fea2c34d29ac30058a6b1dd5429ac5badf26b0c1b5c9ac7aedb26b1dbb4c9ac221dd26b0987549ac2e1d926bc605449ac20b5e26b15e5589ac2c95a26b154d489ae6195c26b31c1509ac3325826be055409ac781dfc6b1d075f1ac290dbc6b0a934f1ac2ac5dc6b152b571ac32ad9c6b1ebd471ac24adec6b091b5b1ac5c6dac6b15414b1ac7464bc6de6358f7ba79534c6b9fc5631ae4394132d86358f73be8d75e82ba3585a2b68d703ca0c56cd1ae48d5d46b09dd551aec8d5946bf1d5451ac2f9de46b0c2f501a6c8d63b4ed2358beba88d3246b0c8d711ac54dd1069a2358400b08d63ae282358f16bf0d7406abc35c41ab70d614529c358f14bb0d62f4eac3585a2b30d613ba8c35fc88bd0d7906ab4358ad8b50d7d06a9435866bb90d615c2a4358448b10d613a684358ae9be0d63ca6b8358aa9b60d63a66983584b9bc693d06b0c11541ad03cc2dadc835dc5285a5b106b09dd78ea7c0d63c46b0358fa6b40d62d9a90358bb1b80d6164a4432d01ac7f9d806b1d37401ac247dffab089f5fead37f5bfabb6254feae2b85dfab0b4557eac27759fab1dbb47eaf3395efab1f2b5beadc1ddafab15074beacb905cfab09d353eac574d8fab0c2343eac288df7ab1e575deac794db7ab15534deac73f5d7ab165355eac742d97ab1f0b45eacaccde7ab1e4359eadfb743dddd3d585b8a4f563c46e3d58fffa8f563e8ac3d58f62a0f56138afdd58ee2af756198eddd58b63a77562eceedd585e7ab756145ecdd58f17a37563a5ef5d58557ad7561412d5d58484a5757002ae5d58edca97576c4ac5d585a2a17562aeef9d5aa91ae7567682d9d58b6da67563db6e9d58595aa7563e56c9d594f9a27562e7a4198f8eac200563ab1e2d68eac7ffd23abead570eac2c5543ab171560eac7b1d03ab15c77f6ac339d7dab16e76f6ac573d3dab0baf776ac31bd5dab172d676ac32b51dab1db97b6ac2d156dab0ab56b6ae1b552dab0ac9736ac27254dabf911636aee29410ad86d5cd6abeb5616a6bad58ee9b6b562e662b56cd6ac5ffcb825ead58f16aab562c46cad5e16aa2b563bbaf2d58beeacb562b46d2d58ed1a4b563c4ee2d5850ba8b56156ab744e16ac300505ab0b717e6ac7ffd79ab1db96e6aebd5539ab1e61766ac758559ab0b61666ac5d8519ab1f877a6ac2b1d69ab08276a6ac589d29ab0ca7726af2f9549ab8015626aed89509ab0b457c6ae635571ab0ab56c6ae2b8551a998d58fe4ba35645760c46d46afc35591ab0c47446ac304585c9f0d5e06aac357012ad0d585e3a4356a986e0d58f95a8356ea463e8ce06ac261501ab0a857faac5d1d7eab94e56faac7d1d3eab280577aac9d642d35af5585a2b2d539eab0ce147aac3145eeab1fc50ac46dd563ae2d7558bf0a5d561022e755964aa9d57c912c7558fe285fc30eab4b457daac967d76ab1f2b6daac2eed36ab0c7b75aac32ad56ab0bfb2e1b72d57c6aa8b558f8bbcd576c4ab3558608a3d93a6ab1fc949aac8aec2b4de3558400a8d563ae2c3558ab0bb55306ab763f7c887f5563ffebd558ecfbe553baab1fff4eaac767cbbbded55855aab5572aaacd55858ba3557db62f555db12ad5561822d555b85b8299b2aab1fff72aaee5554aab1d9f62aac58bd0aab0c1f7caaed894b79db955eb2ab6557ac229955c8aaba557002aa955e8aab25563f928955915dbc557df2ab1558babad893a2abe1557c88645562e3eef50f0aaeb95542abb62560aaff95502abb0a504cb7f9562b62be55dfcab795618229e55853bbb956102279e2d72ae7e559cab15b1472aefe55ecab0c115b2ad7f7c2e1dd6558f16a59562c46e6558bffa99563ffec6558f2ca1957df2afa55fc88ae9571f2ada558f51a69561346ea558596aa956115aca558a91a29563e46f255c570ac957002ad255bba7a495613a6e2558ee9a895617a6c2558f29a095616a6fc558fa9af1562ca6dc558b25a71562be6ec558f15ab1562ebacc558ac9a31573f2af4558ad8ad1577f2ad455bb1ea51563feae4558bf7a9156a466c455aa61a11562e1ef8558f95ae1562dd6d855866da61563db6e8558eddaa156110ec85584c3a2157c0aaf0558b67ac157f92ad0558652a4156178a09e4f02ac788d40abcf15602ac550d00abf8657fcae56543c0dbf9584c2b7e56150ac314cfcaec2942eadef958564abe563b92cf95a4919d8fb1f2bf9117bcae5e556f2b463d6bcac56c5d9c99795d3cab9e57614ad0e4d3cac56c58f2b09c943caf6e55f72b0c115dcadf81c2c1ddb95bba7a6e5715c2eb9584e9aae563ca6cb958e99a2e562b96f395e64aace5618f2d39584c2a4e57bd2ae395e8caa8e561822c3958f11a0e56fc0efd95c04aaf656141edd958aa1a7656a986ed958611ab6563e56cd958f03a36562dd6f5958f6dad656110ed59584c3a56562a56e5958fcda96562ab6c5958fdca1657532af9958a8aae6562b4ad9958ed2a6657d7c2e995b21985d8b532b0b7164cac5795132b1d2578cac7415632b16b10644746563ae2919585b8b86562c46a1958f11b0657dd2a81958becbfa57012abe95cb4a8753bbd2b15f94f4ac3045dd2b1d71574ac2dc59d2b1623474ac788ded2b7e075b4ae0255ad2b0a0f4b4ad530dcd2b1f2b534ac5bad8d2b0c1b434ac336df52b1edb5d4ac76edb52b08874d4aff255d52b0bc5554ac5795952b0b25454ac7495e52b1763594ac3225a52b17e3494ac3335c52b1e49514ac2e8d852b17f1414ac31347d4dfc9585b8af2562a2adc95aabba7256105aec958f26ab2578c0a0c88e64afc255192b15f97a4ac2a15692ba4956a4ae0255292b098f724ad48cd4129a4958634b12563c4a849597cfbe2562a06b8958e81b62563c069895c04aba2568332a8958f95b2256fcba889586088283be12bc315584ae0255a12bc095484ac323dc12b2a5f504ac30443bedc095e78abbc53012b1ff57f8ac7a557e2b20536f8ad000d3e2b0c55319e7bc56f4e2) (ReplayFast.packedGroup 6 0x8bee886c24b5221b1e7f7086c29fd421b087f6086c55fd021b17bf7f06c7dfd7c1b15bf6f06c73fd3c1b16bf7706c7bfd5c1b08bf6706c57fd1c1b0b3f7b06c5f7d6c1b161d066f758361802960d85b8b98363c22a60d8f26b18366cd2860d8644be8362b7aba0d8e75b683615d69a0d84f5ba8362a56aa0d8595b28362d568a0d84fdbc83618d6b20d8ecdb483616f6920d8543b8836e96ea20d863eb08361422820d8650bf03611425616de06c2dc5b81b1e234e06c7eedd81b0c7b5606c54ad981b1f2b4606c26ede81b16eb5a06c221da81b0c894a06c5d8dc81b1e4d3a61690361002c40d8eb8a103616e2f80d8f16ae0362c46d80d8fffa60363ec6e80d8b26aa0363e7ac80df0faa2036105af00d8ea6ac037fbead00d8fdda403618f6e00d8a95a80363e56c00d84fda00362dd6fff5863eaffd61912dff5865ea7fd61512eff5ab5babfd63ca6cff58569a3fd61016f7f58b45adfd6149ad7f58408a5fd62fe2e7f58599a9fd62e66c7f58459a1fd62aa6fbf585a9aefd619a6dbf58515a6fd63aa6ebf585c5aafd62f96cbf585d1a2fd62a26f3f585c1acfd63b5ad3f584caa4fd62fc2e3f5964aa8fd709eac3f58640a0fd63bda5228fefaf77d57bebe3b5063e777d63ae29df585b8bb7d6125aadf584deb37d629da8df58e76bd7d61606b5f585f1b57d62d0e95f58a95b97d639d6a5f58644b17d6151285f592fcbe7d62ffeb9f58fffb67d63a6699f58b99ba7d63ca6a9f585a9b27d6101689f58b45bc7d61296b1f58ea9b47d6149a91f58e9ea13d3c3ebcef50496687d616e2c1f58496a07d63c92fef58ff8afbd6119adef5ed7aa7bd62c9aeef58f9eabbd6105acef584dda3bd62b76f6f585ddadbd62a56d6f58595a5bd61956e6f58fdda9bd63d0ec6f585fda1bd617c6faf5863eaebd616065596ed7ac75c535eb1e23757aec5d555eb17f1657ac74cd15eb1733797ac22cd65eb1e53697ac2d4d25eb0cd3717ac202d45eb1fcb617ac754d05eb0b8b7e7ac5f2d79eb85756e7ac20b539eb178d767af63d559eb1fbb667ac31ed19eb152b7a7ac7cad69eb09fb6a7ac221d29eb1763727ac56f549eb0c7d627ac58f509eb08017c7ac5f8571eb2c955638763d6100298f58496ba3d63c46a8f58eeab23d63c2288f5dbbabc3d613f6b0f58afdb43d62a5690f58595b83d62e0ea0f58ac3b03d62f5680f58b4dbfdd62ec6bf758adeb7dd615269f758ea1bbdd629daaf758b9eb3dd67a328f758f70bddd63a8226f8dbbac24b5aeeb1e234bbae55d5ceeb152b53bac79ed8eeb837543bac5d8df6eb1f075dbac2cadb6eb1d9b4dbac7f6dd6eb08bb55bac281d96ebce7545bac2ef5e6eb09bd59bac5d0da6eb14ed49bacc64dc6eb166951bac25d586eb1e750a8e60dd63c5afd758496af5d62c46dd758bf1a75d62b7aed7585d1ab5d618facd758b1ea35d62e7af5758671ad5d629dad57585fe95f732aeb092d72bac788d4aeb170762bac561cee4585758496be5d63c46b97584ddb65d6177699758a95ba5d61956a9758fddb25d62e0e89758ac3bc5d617f67722d8bae45d5a2eb8e750416645d63c46e17584dda85d61776c1758a95a05d61956fe758acdaf9d63f76de758b83a79d617f6ee758bb1ab9d62b7ace758af09d2db1ceb1e237b3ac5e356ceb16cd6b3acfa9d2ceb1feb733ac206d4ceb0a1b633ac57850ceb152b7d3ac2cad74eb0cab6d3ac27ed34eb087b753ac7c1d54eb179b653acccace96d8a758eb8bc9d68b52b27584e9b49d62ba692758ee9b89d63ca6a2758aa9b09d616a682758e99bf1d61566bc758f19b71d710ea9c75fa3abb1d63c92ac75efdab31d62fe28c758bc6b3d53e8eb84755a3af91d5a8eb082d4a3ac5e356ea9e4758eb8a91d616e2c475f9da826eb08eb1d717c3ac2dc570eb1e236c3ac7d3530eb1763743ac2a1d50eb16ab643ac27adff6988758eb8bc1d616e2b0758b26b41d63e7a9075efdab81d78f6aa075863db01d63e5680758b75bfed61912bfb58544897e3bf6b1d714fdac7925df6b08cd57dac5fc59f6b082d47dac3145ef6b09bb5bdac5ec5af6b15e14bdac54adcf6b0c3153dac7fac1991c7b58eb8a1ed616e2fbb58496aeed7c76adbb5863ea6ed6137aebb58a76aaed61606cbb585f1a2ed62d0ef3b58408aced62a56d3b58bf8a4ed639d64534f1dac27ed476b15fb61dac54ad076b0b2b7edac57857b6b1e876edacdf3d3b6b0b0305f17b6d61822adb5bf038223b9b6b1f0546dac3045eb6b088f5adacdbd5ab6b4b454adac7cadcb6b0c7b52dad70dd8b6b09fb42dac2fedf36b152b5cdac32adb36b17074cdac2eedd36b162d54dac28b5936bd73544dac207de36bbb3558dac7fd5a36b1d6548dad8af50129e1b5846ba86d63a8ac1b5f488a06d6196ae498ff5af2ad57d6ba2b56f5ac2b253d6b09c9775ac2b955d6bd6b5675ac2b9d1d6b0a377b5ac773d6d6b1faf400a75ad7246a96b584eeb9ad7f56aa6b585f3b1ad63a6e86b58617a0053f56bead55d5ac5e9db56b16974d5ac2d15d56be911555ac32d59069cab58feba2ad62f9ef2b585a2acad613bad2b5e9eaa4ad63e72e2b5845cbc5c3456b8cb5615ac7f25056b65e77e5ac8aed796bd3556e5ac315d396b1697765ac2775596bf1d5665ac22e5df298cb58b5abd2d70c6ab4b5cd1ab52d63e7294b5845cb92d63acaa4b58fb2b12d7de6a84b5d85abe2d77e6ab8b5c85ab62d7fe6a98b58ad8ba2d62e8aa8b5fb9ab22d62fce88b58b07bc2d7714a2abed85ac23dda16bcf350f07642d77e6ae0b5ff9aa82d7ee6ac0b58bf3a02d613ba9f34ff9af3cd42dadbf35866bb7cd63eeef734cf9ac2d157729ef358433abcd614cecf3585a2a3cd613ba6e36fb9ad20fd6e6b09dd6d9a75cd616e297358f11b9cd62c9aa7358f26b1cd62ec68735866683223f66b0b8905ec6ecd63fea3d56ed9ac2d15366b8f65759afe445566ba635659ac56c5166be635799ad03cd666b15e1699ac5f85266b0811719af94d5466b0a0f619ac2dc5066b54c37e9ac7cad7a6b16eb6e9ac336d3a6b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x862dea16be8b63c5aba2d8b11b68b62afa9a2d8ebeba8b616faaa2d8456b28b63dee8a2dd6c6bc8b6181ab22d852ab48b6188a922d8ee1b88b6e38a16ced116c20b5845bfc2d4116c7cf50ae9fc2d8416af0b7c3ea8574ee16c5edda8599c2dc616bb0b63c8aac2dd6c6b30b63dee7a86c616c313cf50df42d8b87b50b3685b08ef6a16c2005285b0c0d7216da6ad485beba56216c248418e1842d8f228b9d3f05b882d5c16c2375b05b16dd4c16ce6e5d05b26c15416c31ed905b7bdf12cf620b6dc6ef02d850aa1d53605b36f56816cac15205b3a017016c58b5405b15bd6016c26f4611d802d8f16bff362ffebfcd8b69b7f3615669fcd8605bbf362a96afcd8460b3f36feee8fcd9d9a830d3ef9b0c0d5be6c2b55af9b08014be6c7fcdcf9b5d0353e6c7d4d8f9b0933189f61f361002fbcd8f16aef36162adbcd8b8aa6f363e2aebcd8b1baaf363cdecbcd8fb7a2f361202f3cd8580acf378b9ad3cd8bc2a4f372b9ae3cd8606a8f37079ac3cd8f29bf733079b1df3056a7f7361022bdcd8e88b773658029dcd856abb7363ae2adcd85f9b37363fe68dcd8aa9bd7363ea6b5cd8605b5736126674d2cae6c30350b99e5cd8ef2a97362fca4dc2e2e6c2c65f39985cdb76482b53f39b1e2d5ce6c7ffdb39bc1cd4ce6c7455d39b15ad54e6c2f3d939b17af44e6c31bde39b1cef58e6c76e5a39b0b4548e6c2775c39bcf3950e6c5435e3a9c1cd8fffa07363b72fecded66afb363d3edecd8513a7b36102eeecd8f9babb362c5ececd8f17a3b3614def6cd860fadb36143ed6cd8bcfa5b36168ae6cd84eea9b37faaac6cd8f9ca1b361172facd8487aeb375b1a14f6ed66c3005359b0b717566e7335559b0a416566c7c25159b08897966c791d659b15276966c7a9d259b0b457166c2775459b82cd6166c543585a982cd8f9cbf3361172bccd85a3b73375b1a1d46ce66c2005d99b1d715666c5585999bd4cd4666c2fd4c595f4cd843bad336111a1696ea66ffad5299b0a977266c26bd499b169f6266c2bbd099b08777c66c2a7d719b0b5f6c66c325d319b165f7466c7abd519b80156466c2ad5119bb58d7866c7965619b9d8d6866c3175219b39b97066c7eed419b087b6066c31ed019b0a7b7fa6c59ed7e9b152b6fa6c2cad3e9b1f2b77a6c32ad5e9b16ab67a6c546d1e9b0a5b7ba6c2b6d6e9b09bb6ba6c31ad2e9b081b73a6c766d4e9b1d5b63a6c761d0e9b16eb7da6c221d769b0c5b6da6c2aad369b2b0575a6c3045569b088f65a6f4d35169b08d779a6f02c5669b1d457fa274d362b62934ddec6b8d37e36aa34d840fb0d37689a834dbba7bf5362ccabd4d8eb2b75371a9a9d4d84e7bb536188aad4de9c6b35362f7aa770c6a6c75c5ea9b0b715aa6e8535aa9b1f634aa6c5935ca9b082d52a6c23358a9b0c8942a6c2a25f29b56b75ca6c794db29b0ad34ca6c77cdd29b080b54a6c5a2d929b081144a6d000de29b17f158a6c5f85a29b2c9548a6fe7d5c29b09953866685363c46c14d8bb1a05362f4afe4d8adeaf937781ade4d8400a79361802ee4d8eb8ab9363c92ce4d8666a3936105af64d8549ad9362f1ad64d8f41a5937789ae64d8f29a99361966c64df926a19362fe2fa4d8b99ae9362fc2da4d85a9a69363aa6ea4d8640aa9362bc2ca4d8ea0a2936de3a0b38f926c3385649b6ddb6926cfa9d249b15897126c593d449b1f916126c7915049b1e257e26c31a47781bc4d8eb8b71363a669c4d85b9bb13615e6ac4d8bf8b3136dbb68c4d9f53bd13618623a18da26c788da89b09d34a26c574dc89b1dd35226c794d889b15534226c2d4df09b1d335c26c2dcdb09b0af34c26c572dd09b0ab35426c5fcd909b259f4426d000de09b17bd5826f4e35a09b09cf4826f0135c09b17635026c5e953f19c04d85b8a01362c9aff8d8416afe36119adf8da29a95adb3f1b1d7177c6c588d5f1b1e2367c6c5d8d1f1bbc0d7bc6c5f8d6f1b1f4d6bc6c79252f1b0ba373c6c20b54f1b0a9363c6c5fc50f1b178d7dc6c7a0d771b0ce16dc6dfddd371bcf5575c6c76c5571b0bb965c6c593d171b0c0579c6c7915671b1769159a74e36188a938dbccdb8e363fd2a38d84d2b0e362b32838d849cbf6362eb21514dec6c7c15bb1b1f655fca676379b1aed8dc744ab6362fb270b6e6c6c28551b1b1d457ac6e5635c369b58deaa8b5636117215f6cac6c788dcb1b1e5952c6fb6d58b1b1f0542c6c7795f31b17e55cc6c3115b31b1e454cc6f36d5d31b09cf54c6c593d931b0c1144c6c223de31bf1b558c6c207da31b8a7548c6c5b95c31b166550c6c7595831ba1f540c6e9035fd1bbc0d5f46f5835bd1bf68d4f46c54addd1b17075746c5d8d9d1b1f4d4746e15d41059f68d8400ada361802d68d8eb8a5a3616e2e68d8f16a9a36125ac68d8b11a1a363c46fa8d8a8daea361536da8d84dda6a3613f6ea8d8416aaa363e9aca8d8bb1a2a363e0ef28d8443aca36150ed28d8595a4a363e56e28d8b55a8a363b36c28d8503a0a362e56fc8d84f5af2361912dc8d8544a7236ad6eec8d8f29ab23615a6cc8d8ef9a32362bc2f48dba5bad236177ad48d84dea52362e86e48d8a76a923639dac48d8b34a12367a32f88d84ecae2363ec2d88d8b70a62361712e88d861caa2361022c88d8aa0a22361732f08d8bf0ac2362fe2d08d8f90a42361666e08d8b99a8237f3eac08d8aa9a023616a6ff0d8b79afc363aa6df0d85c5a7c361902ef0d8ed6abc362b2acf0d8b28a3c361182f70d862aadc36b186d70d8fafa5c362daae70d856fa9c363fbec70d841fa1c36113afb0d926faec3617fedb0d861fa6c3611beeb0d8f3caac363bfecb0d851fa2c362c7ef30d84ffacc363c7ed30d8b7fa4c36127ee30d847fa8c363a7ec30d8ebfa0c363e7efd0d855faf436137edd0d8edfa74363f7eed0d863fab43612fecd0d8bbfa3437a21af50d8aefad43611c6d50d85efa543615fee50d8a7fa94363efec50d8f7fa14362afef90d8affae4362cfed90d8befa643610fee90d8b0eaa4362f7ec90d866fa24362b7ef10d859fac4362d7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x981daf01ba077003aa81d84beb2076194e881d8bdbbc07614beb01d84afb40763b3e901d85afb80763b72a01d858cb00763f42feb4c00ee77b5ffdbdfed5ff6c7e85baa9dfedd3f6a7fb6154eefed8edcae7b35fdb151b67f6c5c6d1fdb152b7bf6c32ad6fdb1fbb6bf6c5c1d2fdb1d07383279fb6168a8f64d3f6c7e858fdbb62543f6c3045f7db3ac95df6e0ab5b7db8bed4df6ddd3dd7dbc3ad55f6f6b3597db836d3a3f62fb6ee9ef3ed84e9acfb63ca6d3ed8e99a4fb77bdae3ed8eb8a8fb7f62ac3ed84c2a0fb7c75afded8fe2897e37bdb1d853a3f777b61392c5eccef6c7e84dc7deded8bffab7b73ada0b56e6f6c7e85cbd98dedbba7bd7b6d0fab5edc0b69d1ababdb0b454af6c277506a9e5edc570a97b62f0ad3a4e2f6c5e150bdbf3e17cf6c7e8552c9b9edf9f0b67b63f4299edc570bb5b3d3db16b554f6fc7b593dba6ed44f6e75b4134df1ed8f16ac7b61392d1ed8bc2a47b63f62e1eddf76a87b61466c1ed8499a07b62a66feed84ca9f5f37ddb09c96f76c5e153ddb1fa17776cd2dc10e1aeed8bffb3bb610be8eed85298ff93eddbd6ed5b76c743410add6ed8400a5bb63ae2e6ed8ab0a9bb70ddac6ed8e8685a5b0ddb93617d76f9db575dbeaed79b676bb62cae9aed8f8685bbbd5db1d715576c588d95db1e954576fa3b5e5db0a8d5976c7a35a5db098d4976c5c7dc5db0b235176c595d85db088d4176c2a7df9dbdced5e76c22e58ed9dced8bffa73b749daecedfa70ab3b617e6cced8aa9a33b61816f4ed8f85ad3b62a96d4ed8feaa53b610eae4ed84fe874f349db17ff6276ccee509db095d7c76c562d71db1e536c76c202d31db094b1e9f7a3b70ec2a8ed8e86b23b62eae88edd076bc3b715c2b0edb9f6b43b7aeda90ed84eab83b64ef2daccd076c22e581db0cb94076c2b95fedb16e55fb6c7d95bedbc1cd4fb6e1db5dedb158b57b6c794d9edb1df347b6c2755eedb0ad55bb6c2974af89d76dc570a5db6e7da3f36f3b6c74342aada76d8ea2ab6338edb0ae14fb061db66772fb6dd370aedb63be6db6d8ff9a6db63ca6eb6d8fa9aadb62b96cb6d8f65a2db64372f36d8e8697feb66db1d0d04cb74db78e5a936dbc5bb8db618baa36d8622ab63386db60a33a9160db62f0afd6d8ec2b6b337adb17856eb6c761599999d6d8fe4a1dc3dadb092d56b6c788d9adb176d46b6c25f5eadb177d5ab6c7df5aadb08fd4ab6c53f5cadb096352b6c558d8adb089742b6c317df2db1fad5cb6c59b5b2dbc16d4cb6c7c15d2db178554b6c261592dbb62544b6c5d7de2db0a4f58b6c27dda2db09dd48b6c7f0dc2db1e2550b6c31a44be9c16ddf36b79b302db080d7f36ce4944f49be6d8606b4e93bcdb175f4f36c2d15dcdb09dd5736c208d9cdb1e074736c241decdb15075b36c741dacdb152b4b36c2cadccdb1f2b5336c32ad8cdb1ceb4336c5f6df4db1f3b5d36c2f6db4db1d3b4d36c7b6dd4db1dbb5536c5c6d94db2b054536ec9b5e4db0c110f876c9b616e2d26dce36a49b7175ae26d9e45a89b6178ac26df8daa09b62a2afc6d8ff7af1b6174adc6deef0875d338db0b717636c58b558db0a2d6636fc6d557598c6d8496bd1b63c46b46d8f9cb51b61172946d865cb91b62dcaa46d8b32b11b63aca846d8fb2be1b7595ab86dc156b61b7c75a986d8bbeba1b63efaa86d847eb21b612c6886d8ab1bc1b6154eb06d844bb41b63f5a906d8b36b81b62ebea06d85a2b01b613ba806d8411bfeb63c0ebfad8483b7eb62a0e9fad8e83bbeb62a56afad8595b3eb63e568fad8655bdeb639d6b7ad8bedb5eb63e7697ad85edb9eb63a76a7ad8eddb1eb62e3687ad9582beeb7175abbad8b16b6eb6145a9bad85b8baeb7766aabad8ff7b2eb63c9a2b10c5d6cf22de75bbb3559d6c7fbda75b1d7549d6c5b346325e3adeed6a8eb7f39ac3ad861ba0eb62e6efdad863baf6b6168a744ceed6c2dc53b5b092d76d6c788d5b5b083d66d6c30f51b5b0a3d7ad6c758d6b5b0b636ad6c749d2b5b091772d6c5eb54b5b0a6d62d6c797d0b5b3fe57cd6c743d735b0af76cd6c2d15335b09dd74d6dc835535b09fb64d6c57ed135b1dfb78d6c2fed635bbb3568d6c54ad235b0b2b70d6c7cad435b0cab60d6c77bd035b1ceb7f56c566d7d5b17db6f56c7ced3d5b169b7756c2f6d5d5b1d3b6756c2c6d1d5b15077b56c2eed6d5b2b056b56cf22d2d5b0c237356c288d4d5b8aad6356c20b50d5b1e4d7d56c25d5755b0c896d56c2e95355b2bb37556c74e5555b15556556c75243de98aad85b8bcab6119ab2ad8b66b4ab629ea92ad8644b8ab616eaa2ad8e92b0ab617121dd8c156c24b5f95b08ed5e56c771db95b17cf4e56c55bdd95b14ef4bb26b2b63c5accad8b11a32b7615af4ad8beead2b63c5ad4ad8b11a52b6181ae4adbd43a92b62afac4ad8ebea12b616faf8ad8456ae2b6d0fad8ad8ee1a62b618e2e8ad8665aa2b63ca6c8ad8419a22b62fc2f0ada0a491fc3615b1e2d6856c588d215b972d7056c7775415b1d236056c75c5015b0c0d7f96c5f857e5b6aeb6f96d4bad3e5bb72d7796c574d5e5b29d56796c5dc51e5b08e17b96c5654455db72db575b5cb68ee652eacb96e78b5ce5bbd2d5396c31757659c72d8606a1cb7a85afb2debe687b53765b08016d96c78b5365b16237596d019d565b157d6596c75f5165b15c37996c3035665b15956996c332d265bd7cd7196da1f5465b0c716196c794d065b1ed57e96c24846151bd2dce96b74b611de4066ce96f78b5da5bcd2d5696c25f480cdcd2ddf16a34b7a25af52dea96ad4b614be4066ea96dc2dd2a5b1e457296d019d4a5b1e2d6296c588d0a5b157d7c96c75f5725b0b7d6c96c2cb5325b0c4f7496c3035525b15956496c770d125b3cb934b07c4b7605ab12dc89699adba25b1ef72033644b613f6e12d85fda84b62a56c12d8655a04b61776fe2dd5f2828b37c5b170f2033778b62f6e4066cf16fdf35dc5bb42d5716e38b59c5b097d6a16638b76c5af62d852fb50b36c5bf42d6b16f70b52c5b862d7316c31754c5b0c0d6316f5f3413a9) (ReplayFast.packedGroup 6 0x93dd53eec265d8fbb7f0b43eee4475f7bbd38d5deec765db7bb0b974deec2045d7bb17f155eec2a2597bb1fc545eec3225e7bb09e559eec2335a7bb16a57dcc64f763ae2e3dd8f2ca157347bba55d0eb870f763f9283dd8ea2bf7779bbabdddf672b777610de9ddd8f07bb7769bfaaddd974494d739bbb0c0146eec2dc5ebbb1e115aeec7905abbb1d914aeec2e45cbbb179152eec2c258bbb0b8142eec5825f3bb16675ceed18fdb3bb0b6b4ceec7dadd3bb08eb54eec54ad93bb1f2b44eec32ade3bb086b58eec556da3bb1fbb48eec301dc3bb171b50eec284583bb4fc540eece6e5fdbb443d5f6ec5e65bdbb0c194f6ec5d0ce219eedd8496abb763c46cedd8bb6a3b763efaf6dd8a7eadb7612c6d6dd8ab1a5b76154ee6dd844ba9b763eaec6dd8f87a1b763f92fadd855aaeb763a8adaddf9f0a6b766772eaddf122aab763d42caddaaf6a2b762ca6f2dd8ea9acb763ca6d2dd85a9a4b761996e2dd85e5a8b764572c2ddda6ea0b763fdefcddb52eaf3762d0adcdd8f67a7376134aecdd8ff4ab3762a0accdd8658a33762ab6f4ddb121825c369bb84e16a6ec7cad29bb16eb726ec306cc669a4dd84a3a0e7389bb092d426ec788df1bb16b55c6ec2c65b1bba0dd4c6ec5db5d1bb1f6d546ec5df591bb1f7d446ec2a9de1bb0897586ec7d5da1bb175f486ec7f25c1bb1d455dd8683770ebac0ddffaea0376128eab1cffaefe7357ebb1ea16faed57b53ebb0ba177aec594d5ebb1d5367aec794d1ebb0b537baec5f4d6ebb0cb36baec79cd2ebb173373aec29cd4ebb2c1563aec316566b9875d8496bed763c46bb5d85b6b6d763ac69b5d85b1bad763a4eab5d848bb2d763aae8b5dd776bcd763f92b8a4d9aec75c5a6bb995d49aec569dc6bb0c5751aec795d86bb1f9741aec311dfabb08d75eaec565dbabb0b454eaec2775dabbd5ed56aed4d759abb1f2b46aec5badeabb1f5b5aaec7b6daabb1ebb4aaec76edcabb2b0552aed32cd8abba63542aec2b85f2bb08115caec5fc5b2bb0c25278e665761802e95d8eb8aa57616e2c95d8fe4a25763a8af15dcb2eac5779cbad15d8520a45763e12e15d8f53a857613bac15de172a057615c2fe5d8408af9762fe2de5d8612a797612b2ee5d8f94ab9775fda2600e72ec30051cbb0b717b2ee07956cbb1e416b2ec2c25c3c9965d8613b99763fcedd9cd32ec2fd58cbbb05d432ec2c65f4bb4fdf5d2efa975fec9da5d8faba6976111a175ef52ec5ad554bbf3e1652eccee514bbb25d792ec74343eadb25d8e86b49762b4e925d8f4bb897618aea25d8f2bb09763f2e825d8623bf1762b2ebc5df6ceb7176d1469c5daaf6bb1761742ac5d8b29b31763aa68c5d8f29bd17616a6b45d8f59b51763ce6945d8665b917614e6a45d85e5b117618b2845d915cbe177e0bab85d8f82b61762aca985dbf85ba1762b0aa85d84cbb217615c2885d9a0a90403e0bb6a5d79b66c176196ad05d8be6a4177fecae05d8f16a81763a1ac05d8faba01763aaeff9d8f4bafe7618aedf9d8acba7e770ddaef9df9f0abe766772cf9daaf6a3e762ca6f79d8ea9ade763ca6d79d85a9a5e763ce6e79d8ef9a9e761996c79d8539a1e761796fb9d862caee764572db9df9b6a6e763d2aeb9d90dcaae7619aacb9d8f82a2e762acaf39dbf85ace7618aad39d84cba4e7615c2e39d84aca8e768202c39d8ef6876b3073b1fa77ecee75b43d2dbd9d865ab2823bb3b169f4ecec223503c9ed9df122b07335b3b17ff66cec7ffd1b3b1e9f7acec267d6b3b159f6acec767d2b3b0b9f72cec289d4b3b162762cec205d0b3b0c177ccec7cdd733b08b76ccec58bd333b1e2f74cec31bd533b0a6f64cec307d133b0a1f78cec3045633b1fff68cec243d233b1fff70cec2ad5433bd29d60cec3175033bde9d7f4ec255d7d3b09c95ff677a763ffe9e9d8ad8bba763a8aae9db7feb3a7613ba8e9d8f95bda762f3eb69d8b75b5a761136969d85cdb9a77c48aa69da6bbb1a762b42869d85d0bea76abdaba9d8ea9b6a7616a69a9d85e5baa764572aa9db626b2a76adba8a9d8b42bca76b13ebd1cd94ec2c654ed9d29d8eb8a4a763ffee29dfc4ea8a763a8ac29d84aba0a761392fc9dfc8eaf2778a3adc9deeaaa7277883aec9d8b29ab276188acc9d8f22a3276168af49d8f29ad2761022d49d8fa7a5276171ee49d8bcfa92761966c49d84f9a1277ca3a17f0fc4ec7ffd713b989d6c4edc3dc29ed989de84eba276582aa89d8b99b227616a6889d8ea9bc276abdab09df122bf553a13b1fff484ef7555c13bc09d504ec7e8412adc09db7fea02763e56ff1d851dafc763bf6df1d8408a7c771e3aef1d8f39abc763ca6cf1d8b29957b31e3b1d717b8ec77556e3b1e116b8ed57b52e3b1eb5738ec754d4e3b1e7d638ec2d4d0e3b163d7d8ec5ccd763b0a736d8ec5fc5363b0c59758ec30948201ab1d8fffb2c763f4e8b1d845bbcc763d2eb31dceb6b4c763f92ca08c98ec21bdc63b1ee7518eff79418adc31d84e4a0c77703afd1d8bc2bb4737a3b0a596e8ec57853a3b56ad0fa77b4779a3aad1d84bea54739a3bf51d468ec297d2a39f51d8bffad477123ad51d84afa5476181addecf28ec588d4a3b0ce14cd2714763a66851dec8e85ccbf23b15cb5c8ec2f2db23b1e534c8ec2d4dd23b09d3548ec754d923bc41d3ba7624763b72f11dea0eac4762fb2d11d8fd0bf873223b0c69708ee10b5423b1e25608ec5665023b083904ec7f876e7dabe1dc570b78777cda9e1d8f16bb8762c46ae1d8abeb38763afa8e1d85bebd8762f6eb61d8477b5876165a961d8606b98761632a61dbba7b1877ba32861db43ebe87613a6ba1d8ae9b68763ba69a1d8538ba8763ca6aa1d8aa9b287616a68a1d8b29bc8763a66b21d8639b48761366921d84b9b88762d96a21dbb1eb087618b2821d8ee1bf07618babc1d8bb2b7077583a9c1d85bcbb076766e9c2cd60ec2005983b1d71460ec2d05e83b1fa95a0ed1dcc8d89d41df9f0a5076181ae41de6f6a90761822170ee20ec2005083b1da17c0ec26841901b81d8bffb60763ffe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c941fec2ad5fbfb1fa142e66f7f76ddaf5fceefec7e85f3999dfd85fabb7f7ebfaadfd84e4b37f63f428dfd855aa1f33ebfb08575afec7f25abfb9d6d4afec32d57149e5fd8400a97f63c5ac5fd8bffa17f7777af9fd8414ae7f61452d9fd8b14a67f63c52e9fd8494aa7f6148ec9fd8f23a27f63b4ef1fd8bd3ac7f63faed1fd851ba47f63a6ee1fd855ba87f6136ec1fd85dba07f63c02fefd8e80afbf762fadefd865aa7bf772faeefd858cabbf7adfacefd85faa3bf6181af6fd8b4badbf63f92c834eb7ec75c52dfb1623737ef33f54dfb1f05637ec75150dfb1e457d7ec311575fb16976d7ec275d35fb1dd7757ec272555fb1fa1657ed35cd15fb4ddb797ec58c565fb17f1697ec74cd25fb0b33717ec22cd45fb1e53617ec554d05fb0cd37e7ec23cd79fb16f36e7ec5f2d39fb726f767ec2e8d59fb08256fe2733f63ae28cfde2bebd3f61392b4fd8bc2b53f63f4294fde3beb93f61122a4fd84e9b13f62ba684fd8ee9be3f617a6b8fd8f29b63f62aa698fd85a9ba3f63ea6a8fd8419b23f63a6688fd8ae5bc3f612e6b0fd8f19b43f62d9690fd8af9b83f64572a0fd8538b03f618e280fd8408bfdf62fe2bf7d8b44b7df612b29f7d866bbbdf63ae2af7d8bf8b3df62a628f7d8b44bddf6fbbeb77d8652b5df617f2977d8b6bb9df6e16ea77d862e82f0b8efb0ce143bec2b85f6fb0cd75dbec75c5b6fb16234dbec3045d6fb081155bec5b5d96fb70b745bec5fc5e6fb0c5d59bec74cda6fb0b3349bec22cdc6fb1e5351bec554d86fb0cd341bec5f4dfafb0a335ebec77cdbafb0ccb4ebec30cddafb16f356bec5f2d9afb0a7146bec31c5eafbf4e15abec8ae5aafb15314abec5b45cafb17c352bedc9bcf7b5c57d8b4ba15f63f92f97d8e86b589372fb08776cbec2c6532fb0b4574bef6b3552fb1fa164bec5a5d12fbf4cd78bec7f25ac49b17dd0beb45f7bcfa917dcf3eb85f63f42836cd0bec2fd582fbbe7d40bef57b5fcfb0c0d043b6f9f73ada1696ef3eeb9f53cfb1697773ec74353ad9ae7d84e4b39f62d6a8e7d8fd0bd9f72f7ab67dfddeb59f7999a967d8af0b99f61022a67d8608b19f62dae867dfc3ebe9f618baba7d9cdcb69f62dba9a7d846eba9f610f6aa7d863db29f64d828a7d8595bc9f63e56b27d840db49f62dd6927d9582b89f7d8faa27d95abb09f63a66827d8f29bf1f63be6bc7dfa70b71f63c6e9c7d8b068967bd8fb1d71563ec2dc598fb09d3463ec774de8fb1e535a3ec2d4da8fb1d334a3ec78cdc8fb17f1523ec31c588fb0a89423ec30c4b0f9f87d8eb8ae1f66dead87d9582a61f79f7ae87d8448aa1f613a6c87d8ae9a21f63ba6f07d8f29ac1f62aa6d07d85a9a41f63a66e07d84b9a81f63c66c07d8bf8a01f614e2ffbd8b44afef69ae6dfbd84aca7ef613aeefbd866babef63c8a7fa6e7dec7d851f7b0ae17bdec335d6f7b7fa76bdef9734cd6d97bd8eb8b9ef610e6a7bd9714b1ef63ea687bd84a48d863f77b17a111746eef6ebaadbbd8400a6ef63ae2ebbd8bffaaef7297acbbd8648a2ef61522f3bd8b48acef63f0ed3bd85d3a4ef62ecee3bd8573a8ef617cec3bd8b0ba0ef62a2efdbd8b8baf6f7997addbdc35ea76f6196aedbdf35eab6f62b62cdbd84e4a36f63f42f5bdd35ead6f706dad5bd8bd8a56f6192ee5bdf6d8a96f7b59ac5bd8519a16f61266f9bd915dae6f63ca6d9bd8fa9a66f62b16e9bd8439aa6f63fe6c9bd93bca26f61822f1bdde5eac6f614ced1bdc75ea46f63feae1bd84f3a86f6a466c1bde2d0a06f63f7afebd8fddafaf618f6debd8a95a7af63e56eebd8b43abaf6110ecebdf81a9148b1d7b1e2d7b5ec7b556d7b09d56b5ed43dd2d7b69c30ed679af7e6ba09a6d35ec7e858d7b0c0d78f661af713dafabd8ad8aeaf61392dabd8fd0a6af706daeabd8bd8aaaf61466cabd8499a2af63ca6f2bd8fa9acaf62b16d2bd8439a4af7597ae2bd864ba8af7b59ac2bd915da0af64ef2fcbdf3b8af2f62c8adcbd8aa2a72f62aceecbdcd708799b597b0c0d74f6732f617ea8cbd8b5abd2f726c2b4bd8fd0b52f7e3da72caca5ee62f5c97b15b1525ec2725897bf8bd425ec5ad58639f8bd85faae2f656ead8bd8b5ab17b3317b17ff745ec3045517bef3d645ec557d117b1727785ec745d617b15b7685ec7cbd217b0b6f705ec2c7d417b085f605ec2d5d017b1fc97f9ec74357e7beded6f9ec32d53e7b1d4542d27bcf74cbaaf3de26eb3cf63e868f3de39ebdcf6128eb73d8fd3b5cf63f6e973d8f4bb9cf749baa73d8fe4af6738e7beedd439ec5ad5f67b0c015d9ec2dc5b67b875d4d9ec2c65d67ba63d559ec2905967b1d61459ec2d85e67b1761599ec7c25a67b0889499ec311dc67b0b47519efc385867b1fc9419efcf85fa7b33b95e9ef8915ba7b55ed4e9ec2e85da7b1653569ec254d9a7b1d53469ec794dea7b15535a9ec2d4daa7b0cb34a9ec7acdca7b1e73529ec27cd8a7b0ccb429ec542df27b17335c9ec29cdb27b0bcb4c9ecb055d27b0c59549ec8ae5927bb13d449eff395e27bc36d0ea36c4f63ae2d13d8f16a44f62c46e13d8570a84f6e7aac13d8408a04f61746fe3d8bf8af8f6184ade3da080a78f612b2ee3d849eab8f63f52ce3d8ed6a38f62b0af63d862aad8f61306d63d855ea58f62b86e63d8abc979fb4c7bf3e1631eccee50c7be2457d1ec7a85747b55ed6d1ec2e85347b1653751ec754d547b1e53651ec2d4d147b17d3791ec32cd647b09f3691ec332d247b1fcb711ec5ccd447b0bcb611ecb055047b22b97e1ef0f75787b15a76e1ec315d387b1e57761ec7e5d587b1597661eed0f5187b535d7a1edef7df079b43d8eb8b50f62c46943d8f82b90f6188aa43d8f22b10f6172e843dec528765bf07b1d715c1ec2dc5b07b16234c1ed4d75d07b1f2b541ec29ad907b16eb441ec7a6de07b0b9b581ec7d6da07b1edb481ec7aedc07b1dbb501ec221d807ba771401ee8f75ffbb17bd5feece6e5bfbb1fbd4feec7eeddfbb087b57eec29ed9fbb152b47eec2cadefbb0cab5beec546dafbb1d5b4beec316dcfbb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d4ce1c562dd3871d8b54e1c794d9387155344e1c77cde3870c3358e1c76cda38716f348e1c5f85c3870be950e1d53f583870ac340e1c2815fd87081104986fb0e1002dec38eb8a7b0e3c5aeec38b11abb0fbf22cec3fbc1a3b0e14aef6c3eea1adb0e2fc2d6c3d3a1a5b0f0186e6c38f29a9b0e1966c6c38405a1b0e1996fac3e461aeb0e2daadac384caa6b0e2b2aeac38640aab0e12a6cac38ea9a2b0e11a6f2c38aa9acb0e16a6d2c38669a4b0e1866e2c38ed9a8b0e2de6c2c38515a0b0e2e66fcc38bc5af30e3b5adcc38ec1a730e1022ecc38ae1ab30e5daaccc38bf8a330e1262f4c38f7ead30e140ad4c38402a530e1746e4c38af0a930e193ac4c384bca130e2a26f8c38ac4ae30e3a9ad8c38bc6a630f445ae8c38b6eaa30e2f7a53c2e461c78b5118716237861c755561870c556861d4b1d21871dad7061c57f5418715c36061c560c9f2180c38eb8bfd0e2ca6bf438e99b7d0e5b029f438470bbd0e2b2aaf438b6ab3d0e18aa8f43b3a6bdd0e1022b7438afeb5d0e3b5297438bf8b9d0e2aa248ccd3a1c75c58e87162343a1c77cdf6870bf35da1c794db68715534da1c594dd6871d3355a1c2acd96872d8145a1c2385e687159559a1c2045a68717f149a1c5545c687802d51a1dfddd86870b3541a1c74d5fa870ba35ea1c560cf07ddd438ae5a750e1796ed438f29ab50e16a6cd438ef9a350e3aa6f543da21ad50e14aad543a51385b532a87414b72a1c31754a8739b962a1c5ef50a871fbd7ca1f7e4572871fbb6ca1c21ed32870c7b74a1c29ed52870a5764a1c54ad12870b2b78a1c7cad62870cab68a1c546d22870a9b70a1c296d42870adb60a1c5a1d02870c6b7f21c766d7c871d5b6f21c761d3c8708877721c316d5c87d38d6721c2e5d1c8708797b21f190d6c8709996b21e190d2c871e257321c7be54c871f033f2e7190f223a86438ecbbe90fb486ba438bf0bc90bb4871df34d21c7fcdd4871e535521c7d4d948715cb4521c7b2dc085f2438eb8ac90f6886d243f021a490e1996e2438565a890e3ca6c2438aa9a090e2ca6fc438e99af10e5b02dc438470a710e2b2aec438408ab10e2daacc438bf8a310e2a6af4438aa8a00b3688715cb6a21c772d28870bcb7221c794d488715536221c2d4d08870ad37c21c202d7087094b6c21c30cd30871db37421c5bcd50871d536421cb605108715957821c2045608716d56821df29d2087158321c87810e2c46a0438f11b010f1b0680438af2bfe0e164abf83de06b7e0e2ec69f838466bbe0e2fc6af838549b3e0e17468f838f418a7a3ef0740035bc1c77cdaf071ff34bc1c794dcf071f5353c1c562d8f0715cb43c1c7b2db5c1fb838ea2aee0f5706db838600a6e0e16e2eb838620a160b5707ab1d65c1f0f751707b38379c1c5f3d2639b383d94eb4e0e737293838fddb8e0e2cf6a3838a95b0e0e2d56838385b5bf60e1556bd83a31f99bf3bb070bf54ec1fc975db0723c556c1c74359b071e9743766360e2c46f583bf2ead60e3ec6d5838b26a560e1746e58385f1a960e2b06c5838e7e8570b0b070a417cc1c758573070b616cc1c5d8533071f0974c1c22255307c36d41667260e3c5a89838b11bc60e17eab183f0c1b460e2afa91838ebe8770bc30733b93b6e6860e191ac1838413a060e2fcefe83859bafa0e145ede838f8fa7a0fdffa1656f741c75c55d0716236741c5ffd1d071db97b41e120d6d070c8d6b41c2a352d071e8d7341c26354d0717c76341c209d0d071de77d41c5f9d750715376d41c2cdd35070a2f7541c2ebd5507161f6541c787d15071f1f7941c23c565070af16941c2c8d250716577141c7f254507d5fd6141c2fd50507daed7e41c223579071e956e41c2a7d390716b57641fabb5590715a16641c2e8519072c017a41c794d6907080b6a41c5c2d2907094b7241c20d549071fd56241e420c511d8483c501be20e3e8ab8838463b620e158e98838fb3ba20e106ea8838617b220e195e8883f7fe85e5be10715b15841c2725a1071fa150416420e3b2ae08384fe821d3410717ff6041c7ffd0107c7037f81c2c9d7e0715176f81c26dd3e07172f7781c747d5e07159f6781f5c0d1e0716157b81d780d6e07178553b275c0f14069703860ab9c0f4ecaa7038bc29b8fb8e0708014381c75c5f6071fff5d81f4c0db60717014d81c57c5d6071df15581c289d96071e274581c7c9de6070a535981c76e5cbf9d3038b11a4c0e3ffee303de81a8c0e2b46c3038ed1a0c0e3d3efd038529b140b7a071fff6e81fd40d3a071d9f7681c205d5a071f376681c58bd1a070c6f48b07d40e14a6b503c281b540e3ae29503d281b940e3de2c502d281d18f58a071db945016140e3ae2f9038b11ae40e151ad9038b46a640e131ae9038413aa40e3bcec9038a9ba240e166ef10385d7ac40e3c3ed1038b8fa440e3e3ee1038478a840e15e2c1038591a040e3b72fe03deb6af80f1c06de038b5aa780e51aeee039b7fab80ff39ace038bf091bf31c071e2d7b01c5ad56c070c0d6b01f33352c07747f7301ca35d4c0737576301c794d0c0717e17d01c2ecd7407080b6d01cbcfd34077bbf7501c9de55407152d6501cbf2415318a038f16bc80e2c46b2038bffb480f480692038556b880e2d5aa2038eeeb080e2fba82038f13bf00e2a4ebc03850bb700e3c2e9c038b5bbb00e3a5eac03848fb300e3f3e8c03862fbd00f2806b403855ab500e3f42b744ca01c555dc8073c2957fe6900e3c5ac4038b11a100e2ffef803f3feae00e3d5ad80384d6a600e12fae8038abeaa00e3afac8038f93a200e194ef003858bac00e3e2ed0038bdba400e155ee003844fa800e12bec003effea000e17eafffdc25eafff76bfa1756effef3ff53ffb175777fec7f255ffb1d0d6afe73ff613928ffdc25ebdff6542ab7fd8bc2b5ff63f4297fd8b5aa37b3cffb080153fec78b58ffb17ff43fef97f5f7fb0b155dfec5c55b7fb15ad4dfec7b1dd7fb15c755fec339d97fb16e745fec58dde7fb0bcf59fec5ebda7fb1d6f49fec7dbdc7fb9dfd51feef7f587fb) (ReplayFast.packedGroup 6 0xb6e39088b5b8e163696e38f95b9b8e968aa6e3865ab1b8ee89a86e38fd0b8393f5c7aae35d71c28ddb5c70ab74d71c335dd5c7ff35043b6ab8e125acae3eefea2b8e3adaf2e38aeeacb8e3cded2e3a7efa4b8e196ae2e38fd0a8b8fc1cae3ace171e338d05c71f877e71c791d79c70ac76e71c571d39c708277671c549d59c716b56671c7e8569598ce38400bd38e3c5ab4e3d0b1b538e105294e38514b938e2c52a4e38494b138e3b4e84e38bebbe38e3faeb8e3851bb638e2a6e98e38e9bba38e196ea8e3855bb238e3b6e88e38b6bbc38e19aeb0e3e531b438f6ec690e3bfd3b838e3c8aa0e38622b038e13ae80e38eebbfd8f0ac6bf638eb8b7d8e3f429f638606bbd8e9ae6af638bf8b3d8e2c628f638638bdd8e767217f8dbb1c75c5aec70c5d4bb1ce6e5cec71fbb53b1c21ed8ec70c7b43b1c29edf6c716b55db1c7e85b6c70c0d4db1c54add6c70b2b55b1c7cad96c70cab45b1c546de6c70a9b59b1c296da6c70adb49b1c26edc6c70c6b51b1c766d86c71d5b41b1c5badfac708875eb1c316dbac7d2634eb1c275ddac74d7356b1fc58d9ac71e3746b1c5835eac7259f5ab1c5ef5aac7d38d4ab1c775dcac74ddb52b1c58c58ac717f142b1c74cdf2c70b335cb1c22cdb2c71e534cb1c554dd2c70cd354b1c23cd92c716f344b1c5f2cae75f163fa70ac58ec3ba2f36e8b1c5ad522c71fa163967858e2d6ac162d0b1c5ad502c5c1638fd0ab2b302c71fa17f31f598d7cc708016f31c75c53cc708817731c2a455cc716916731c7bc51cc709f17b31c285d6cc70b17535e7598e3ae296638b11b998e8c7aa663d931b198e151a866384c6be98e175eba638b0fb698e2e3e9a638478ba98e15e2aa638591b380b94c70a154531d2b5de4c7949915826c98f0f9aacace931c2dc524c71e457131ccd5d44c7842d6131c31a504c71e257e31c21e578c70ba56e31df97538c716f97631c322558c71f3d7d9a7318e3ffe8c638aabbd18e2caeb4638b4bb518e2f2e946384d3b918e108ea4638babb118e12ae8463842bbe18e14a6b863cc5eb618e3e729863845cba18e1972a8638572b218e2dca88638b32bc18e3acab0638fb2b418f8e46dca2c831c56c5c0c70b195031c7ffd80c7e7a34031f6e8dff4717875fd1c305dbf470a534fd1fba0ddf471f3957d1c22e59f470ae547d1c5b95ef4716655bd1c7595af471f654bd1f1c8d9145e7a38fffa9e8e114ec7a385cfa1e8e14a6fba3f741aee8e3e72d2a2edd1c788d37471fff75d1e768d5747161565d1c294d17471d9379d1c5e4d6747099f69d1c589d274708b771d1c78bd47470a6f61d1c287d074717637ed1c221d7b471f2b6ed1dbff4daed9da3ead1bb68e3e72ada3c6d1b368eebaab2a2c6d1c7ffdeb470a275ad1c589d2b45d5a3f741ab6732b471fff72d1eca8d4b471e9f62d1c267d0b471d9f7cd1c7cdd734708b76cd1c58bd33471e2f74d1c31bd53470a6f64d1c307d13470a1f78d1eb6756347090f68d1c7515234708b970d1c5b9543471f6560d1dbff5034714f77f51eb6357d471f2b6f51c31753d4709dd7751ce6e55d4716eb6751c5e7d1d47087b7b51c29ed6d474d776b51c5ad52d470b2b7351c32ad4d476ccf6351c756d0d470c5b7d51de4d5754769476d51c243535471f4f7551c27bd55478aa36551ede0de9c18aa38ad0bca8e174276dcd951fba0da54708b94951c2b95c54716e55151c599585471d654151c7d95f947c7235e51c5ad58945dca38ad3a728e3eaeeca38eabab28e3d2ecca3862ba328e188ef4a3846bad28e132ed4a38acba528e168ae4a384eea928e95ae6846e251c7f250947c8a37c51e028d71471d276c51c2a9d31471d477451c2d1d5147f0e16dc17228e180288a38b20bc28e3c82b0a3848bb428e112e90a3854bb828e18cea0a38b33b028e13bab29cc051c24b5fe471e235f91fdc8dbe47176d4f91c7db5de47177d5791c7df59e47175f4791f6975c1b9f7238ea2adc8fce46d723863ba5c8e111aab1cf391efd954e47875d40f271c8e3e868723c591bec8e1052bb238f23b6c8e2f4e9b238febbac8e3a6eab2385dbb2c8fdffa1696c591f0c8de64715c75991c5b9da64716374991c2f3dc64717af5191c7dbd7bf9c323d0c1a0c8fba46fd23c891af48e3e8ad882ee91c78b53a4716237691c57755a471ddd6691c5f751a4715277a91c285d6a471e176a91c5add2a471d2f7291c247d4a470c5f6291c555d0a473c297c91c5ad57247d5fd6c91c2fd532471f0d7491fdbb5524715ef6491d57b512471f117891c7a55624716536891dfba418699123cf11b848e3feea1238b33b048e168e81238f07bf88e3e1ebe238f6bb788fdffa1596cf11c5ad5dc47e6235711c32459c471f874711c2e9dec4717675b11c2f9dac4717174b11fbff4134de623e511a988e18cec62384fba188e15aefa23847bae88e2aeeda238ea3a688e132eea238fe4aa88f66dad5fce511c2dc51447cc237911c285564471fc96911c7725244717c97111c569d44471f576111c755d04471e977e11c315d78471e576e11c7e5d38470c477611c32255847949956c67308e125a8c238f11bd08e2e22b423eec1b508f678694238bb6b908e3edaa42384beb108e3efa84238a7ebe08e12c6b8238ab1b608e154e9823844bba08e3eaea8238ea2b208f80468823862ebc08e6772b0239720b408e171690238f95b808e16a6a0238b999d4338047df914011c7fbdff8784e15fe1c7cadbf8716eb4fe1c306ddf87ebc357e1c7b3d9f8717e147e1e6f0def87dc995be1c2385af8715954be1c5b55cf870c5553e1d46758f871e2d43e1c2b4df787080b5de1c252db7870ccb346366f0ea33a1df2f5e1c7fa5578709a565e1c32c51787261979e1fdb856dc1b3c3c3aeb4f0ff70693c38ad3b8f0e3d2ea3c3862bb0f0e3cae83c38fcbbf70e188ebdc38babb770f6b869dc3fc16bb70fe25aadc3852bb370e18ba8dc38f4abd70e2feab4d8dae1e550dab871de54ae1c5f95cb871e4552e1c31158b871d9742e1c2e5df387bec35ce1ccee5b387))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xaa938acfb2a4e16ae8a938fe4bca4fa526b2938ea2a9d93a5271d454949e8a4dc5270b116c4968a4e2d26c293af01a0a4f634afc938443af24e3e56dc938ad0a724e1742ec93aaf6ab24e2ca6cc938ea9a324e11a6f4938f29ad24e16a6d4938669a524e1996e49385e5a924e2f16c493e4c1bd293092784137c49c294d7127173977417624e2ffe9893d449ba24e3f3ec892d449c76e50825c8938bffa224e12bef0938aafac24e3e5ed093858fa424e10bee0938bffa824eabdac0938469a024e19a6ff138bc5afc4fae26df138b7ba7c4e1372ef13ca5eabc4e3e72cf138587a3c4f9226f713f689adc4e67728e12eb89c5ffd2e2708b97389d330d7779a7138bffb1c4e3ffe871384e4bec4fe106bb138b9cb6c4e3e729b13845cbac4f0826ab138587b2c4e2dee8b1384afbcc4e2abeb3138b93b4c4e3a2e93138adbb8c4e3e5ea31385b7b0c4e163e83138fcfbf44e10bebd138acfb744f92269d13c689bb44e2ffead13af01b344f2a261d5ec689c5c45ea2717e15a89c5ad5aa270c0d34d56544e168ae513d00aa944e3d42c513b9cba144e3e56f9138b75ae44e560ad9138bffa644e3f42e91385abaa44e111a9990e489c5ffd12270c5d7889e984d6227a4036889c2b9522271f657089e384d42271d5f6089c2d15022740c37f09e80557c270c7b6f09c7e853c271f2b7709c2d5d5c271fc96709c22348d058e138bffbd84fa2c6b61385abb584e3f9296138ea2b984e3a1a93a4d309c5ffd8c2708154309c5855f42709155d09d780db427b1a54d09c5c1dd42708875509c2a1d9427152b4509c7cade42716ab5909c2dada42715eb4909c546dc427172b5109c27ad8427dc134109c7a85f82766fd5e09f66954ec9dc138bffa704fa826ec138b42ab04e2b0acc138567a304e109ef4138ff4ad04e18d21598ea09c5ffd2827a7657209c7e8548270b576209c74352f4984138fffbe04f20c6b813e631b604e13929813f841ba04e3e72a813845cb204e197288138b72bc04e2ccab0138eb2b404e3eca9013cdf1b804e3d3ea01384cfb004e3b3e801385cfbff8e144ebfe3840bb7f8e3e6e9fe3845bbbf8e2c5eafe38637b3f8e14de8fe3860fbdf8e121eb7e38a7bb5f8f8fc697e3af01b9f8e2d6aa7e38fd0b4db38fc71fff43f1f3cd5f7c7179f5df1d0dddb7c70c5d68b166f8e14a6ebe3baeaaaf8ffbc6cbe38b8ba2f8e176ef3e38657acf8e3eded3e38f8fa4f8e18bee3e3f0b1a8f8e156ac3e38fd0a0f8fc1ca8c6cfef1c30057bc7e5e36ef1c59053bc70c9176f1c5e9d5bc71f6766f1c5b9d1bc717e77af1c245d6bc795e36af1f858c152d95e384eeb9fb3cbc7c2e352f1ea78d8bc7b9e342f1c20ddf3c70b3758f16e78fbbfad9e3855ba678e2a5ee9e38f0faab8b53c70ba764f1c2b9d13c7161778f1fbcd4192db1e38600b478e125a91e3fd71b878e1052a1e38a94b078e3a5281e3861bbfb8e2c6ebee38b9bb7b8e2d6e9ee38f5bbbb8e18eeaee3856bb3b8e3dae8ee384eebdb8e168a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x959379c9c7a856727f59369c9d780d2727b1a571c9c5a154727158561c9c5c1d072708877ec9c2b3d7b27084f6ec9c54ad3b271f2b76c9c2dad5b27172b66c9c74351b279de151f07d64fbd26b593c4c9b564e3a1ac664cac9c5ffdcb274cc352c9f7a4d8b2794bd42c9d780df327b1a55cc9c221db3271f2b4cc9c5ad5d327f3e154c9e2b8593271d0d6b326264e2ffef193ef49ac64fe106d1938b9ca464e3ecae193c209a864e164ec1938a8ba064e136efe938eb7afa4e3a3ea712ef49c5ffd3d271fff7749c58bd5d27172f6749e104d1d2784937b49c5ce5e105b6938bffb5a4e3ffe9693d449b9a4e12bea6938aafb1a4e3a2e86938adbbea4e3e5eba9385b7b6a4e163e9a938fcfbaa4e10be) (ReplayFast.packedGroup 2 0x140a7a8936029c5ffd00a71fff7fc9f7a4d7f2789936fc9c257d3f27155f77c9c2c9d5f27172767c9c545d1f271d177bc9c26dd6f2715b76bc9c7cbd2f271d6f73c9c2dbd4f271d1f63c9c2c7d0f271f9f7dc9c217d7727159f6dc9c2d5d3727b69375c9c7f2557271f0565c9c7d951727)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scStep1C 3 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩, ⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 1 (by decide))⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩, ⟨(sz.scIncC 15 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scPropC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 21 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107)) (b7 : f 7 = true) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [15, 17, 65, 73, 77, 79, 86, 169, 193, 200, 206, 215] := by
    by_contra hno
    have : (neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 15 : Nat) ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 206 ||| 2 ^ 215).testBit k = false
      have h15 : (2 ^ 15 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h15, h17, h65, h73, h77, h79, h86, h169, h193, h200, h206, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 15/2=7 by decide, show 15%2=1 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b7 : CertH5.Sinz.extAssign p w 7 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b32 b36 b38 b39 b43 b84 b96 b100 b103 b107
