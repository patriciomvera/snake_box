import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61b43584b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b235c6a8d3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1021e43b839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcdd94242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf4de2258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdc5b124a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10d613424)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43284d) (leaf 0x139842))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb5d64234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0xe214427811) (leaf 0xed5d3254)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfbdf03de)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12781e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee35c5b897)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13625449883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe95cb252)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd1d9c244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x15a29416825)) (.fork (leaf 0x1422744681d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x103e003fe)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdf5b724c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844f891) (leaf 0x2b5))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x110619268)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf0dda256)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd8daa248)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc5b8b3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11562326a)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x122814)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1422741081d)) (.fork (leaf 0x17a2744d81d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6d05a)) (.fork (leaf 0x13225c4a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12d8aa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4e821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10e615428)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb7d68236)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc214426811) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220430841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x124818)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d432835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12f82e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1da394568a5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11462126a)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a804)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16626c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeb5cf252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca12422843) (leaf 0x123816)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x620bc1682b)) (.fork (leaf 0x13a2544681d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x105e04406)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc4581300)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfadee25c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xe05b924c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e891) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x11161b268)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbcd722e2)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x87)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12c828)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x12589a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10c611266)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10613f) (leaf 0xcbd9031e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf83ee)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1288a0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3946a8c5)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x116e2626c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61bc35863) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6b8d3)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe75c7250)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xced96242)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1025fd3f8)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf5de4258)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdcdb224a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f89d) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10de14426)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb6d66234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b264)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758723e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x1762744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe25bd24e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f636c5d89b)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x113e2026a)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb2d5e2ba)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a625449883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea5cd252)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239462865)) (.fork (leaf 0x102a03) (leaf 0x140850))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd259d338)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xde19c17827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x105603262)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f2fc)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e82c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c48821) (leaf 0x2b9))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x110e1a268)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbbd702de)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x18628c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd9dac248)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x133836)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcad8e240)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f73ec)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba354668c5)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13683c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x129822)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd0d9a244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10615f) (leaf 0x1035ff3fc)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844f899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1348b8)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x102139) (leaf 0xb8d6a236)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149862))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12b8a6)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d239464869)) (.fork (leaf 0x14622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd7da8248)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xda19426845)) (.fork (leaf 0x14227c4d897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d264)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x10c159) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1622bc568ab)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x114e2226a)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb4d62234)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3ec758db)) (.fork (leaf 0x13a2644a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12a8a4)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0x106e06262)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfb5ef3dc)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0x10314b) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822844e821) (leaf 0x63e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c268)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f636c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbdd742e6)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf3de0258)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd219c32863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ce12422)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121892)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x130830)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12223c46889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1a233c668cb)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11762744c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b43582b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe6dc638a)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1161e3)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xce595242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1025fd260)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x10616f) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbf57723a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf55e3258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b1360)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10de14266)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43282d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb6565234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeddd4254)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619431843) (leaf 0x108e0a264)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc6d8623e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d81b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x12789e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x14227c4e89b)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43584d) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb255d2b8)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16625449883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe9dcc252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c336)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x131832)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc357f23c)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x143856))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b736c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x110619430)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x5)) (.fork (leaf 0x10e195) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63b47586b)) (.fork (leaf 0x18624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd95ab248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xca58d240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f725e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e27c4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a2334648c5)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x115623444)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc758e3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x122894)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x150870))) (.fork (.fork (leaf 0x10415f) (leaf 0x1035ff260)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc157b2f4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x72064)) (.fork (leaf 0x1422644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf75e725a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844f899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x134838)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b859)) (.fork (leaf 0x1da1b42682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xb8569236)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b826)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124898)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x109e0c416)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1942a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc8589310)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x12f8ae)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x15e27c4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x17e2dc578a7)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x114621440)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4561234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12a824)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x106605262)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4d82302)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfb5ef25c)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3946686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0x10114b) (leaf 0xe05b9370)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227448821) (leaf 0x2bf))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f636c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x10c153) (leaf 0x12c8a8)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x107147) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x20238440861)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ce12266)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x121812)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xea1541a815)) (.fork (leaf 0x1422744d81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1005f93f0)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10d18f) (leaf 0x14585a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe5dc4250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c678c7)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224446889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcf597242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc05792f0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d82a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb2362)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f89d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10e615266)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43284d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11b806)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2744c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee5d53a8)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e23a472869)) (.fork (leaf 0x20220438861) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x820fc1e83b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x153876))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfcdf23e2)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x17a2d4568a5)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x113e2043e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb355f2bc)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13625c49883) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427849) (leaf 0xeadce252)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea39462865)) (.fork (leaf 0x104a07) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd2d9e33a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04262)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb836e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744c821) (leaf 0x2bb))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x110e1a432)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbc5712e0)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10ea1b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12581a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1338b6)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcb58f240)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x10d19b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf825e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x128820)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668c5)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1368bc)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb155b2b4)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1298a2)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd159b244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xda19416825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x103e00260)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11e88c)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x79072)) (.fork (leaf 0x1422644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf85e925a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdedb624c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4c821) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10fe18268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb956b236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1aa2744a815) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf05d9256)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239454869)) (.fork (leaf 0x18622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd85a9248)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xea1942a845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x154878))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10a60d418)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x120890)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfedf625e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1722dc5a8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x114e22442)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43284d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb5563234)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xecdd2254)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744681d) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x107607262)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc32835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f88e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfbdf025c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744680d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be35c4f897)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c436)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11d80a)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5702e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf45e1258)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d638c5586b)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdbdb035e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc32863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10d613266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43b859) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1308b0)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14224447889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63ac6d8cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a027cccf5514fd3d5e7ab8a729e973d5c5384f6194c63d847a58a549f2f3d845284f9592721cf27c9c9350a613e4649c84f89f1f24dc15c4f8d926e055a7c5c937014d3e2649b80a49f0f24cc04c4f85909225227c1c2ab0e62252a7c0c93f0cde27543364f7f8ce217e43244f7d8ba2174c4ad4f7b80ce018c03285b30df624fa717ce2f1e393de6083893a9eef30847958c229eeb1b0436186c50d8e3c8c7b9c7bf0f86256a7b8c1b1127d3dbe04480829edb24f432586490ef613741744f6b927a19244e686469ed32a245458f478a5e025c4a34f41961a3ca45874f4396562cb47a8cf510c1a25040aa894c9ea324fc0a9894c9e9b2c6c4c88b1c9e932d1c5a48f4582ee060c49e862d127d3d4e59c8f3116753d9657c8af713122b327afcae101d62b8a7b3cf6715e62b845718f591ece3d747a78af31ebe2a8c5598ac51ece3d3c7ad8af31ebe2bd456c8adb159a2b045588f6515413d6655b898715713d7e5718ae1153225fc54d4f679ece3d7c7a78ab51eba2a9c7ac8a971eaa2a1c7a98f451e923d347a88f431e82376c6ec8a169e833d045124f439e8628ca7a8cf5114793d367a68a4a9e933d2452d4f459e8a29aa7a9cf5314f13d7e7a78f5d1eb63d547ab8ac915962adc55c8ab315462a9454c8a9b15262a045398f5f1e963d1c5298a55149e290c7498a409ebf298c52e8a5f01ee3d7a7b3cf4f1eba3d6c56e8adf159a3d8c5628ab3154a3d965488a8912f22a2a7b1cacd156e260c55c4f619ec228fc7928a409ec33d1c5214f5f8b5e24ea7a7caa91e5e2aaa7aecf5b1eb22a527adcf5b1eba3d3c7a58f4714ca299c52f8a5314aa293c5218e9114813d767ab8a749eb73d545414f599eb23d5c7a98a769eb33d545424f5794da3cb45374f5594f63c9c53e4f539e8a3d3c5344f459e923d1452c4f499e9a3d245244f4d9ea23d3451d4f519ea23d4c6ec8dd714293d4e7a08a229ea33d0c5184f4f9e8a3d2c52b4f459e923d145234f499e9a3d2451c4f4d9e9a3d3c6eb8dd514253d3e7a08a209e9b3d0c5174f4b9e8a3d1c5224f459e923d1451b4f499e923d2c6ea8dd314213d2e7a08a1e9e933d0c5164f479e8a28d47a38f491ba2373c5064f499e82286a7a3cf4314513d167a28f471ba637445074f479e8228727a2ca2b1e8724dc5134f419266286279fc0091396002a79ec0091392002a79dc009138e002a79cc009138a002a79bc0091376002a79ac0091352002a799c00512d6001a798c00512d2001a797c00512ce001a796c00512ca001a795c00112c6000a794c00112c2000a793c00112be000a792c00112ba000a791c939126a255a790c9371266255278fc9351272254a78ec933126e254278dc93100153c66497800a9e2f24b40054f15922e002a789c91500153c46489800a9e1f24440054f0d91de002a785c87300153c26438800a9e0f21bc0054f058ea2001a781c74f000d3c063a680069dff1d2c0034efd8e92001a77dc747000d3be63a280069def1d0c0034ef58e82001a779c71700053bc638a80029ddf1c4c0014eed8e22000a775c70f00053ba638680029dcf1c2c0014ee58e0e002a771c70500153b8631080069dbf187c0034edd8c3a001a76dc61b000d3b6630c80069daf185c0034ed58c2a001a769c613000d3b4630880069d9f183c0034ecd8bda000a765c5eb00053b262f480029d8f179c0014ec58bca000a761c559000d3b062ab80069d7f15540034ebd8aa6001a75dc551000d3ae62a780069d6f15340034eb58a96001a759c549000d3ac628c80029d5f145c0014ead8a2a000a755c51300053aa628880029d4f143c0014ea58a1a001a751c50b000d3a8628480069d3f141c0034e9d8a0a001a74dc503000d3a6628080069d2f13fc0034e9589fa001a749c4c700053a4626280029d1f001c26180049d1b001c26080049d17001c25f80049d13001c25e80049d0f001c25d80049d0b001c25c80049d07000c25a80009d03000c25980009cff000c25880009cfb000c25780009cf7000c25680009cf3000c25580009cef0024254800a9ceb0024253800a9ce7128c0044e7189420022737c49f001139b624e80089cd7126c0044e69890a0022733c4830011399624080089cc711fc0044e61872a002272fc393001139761c880089cb70b1c0024e59858a001272bc2c30009395616080049ca70afc0024e51857a0012727c2930001393614880009c970a3c0004e49851a0002723c28b0001391614480009c870a140044e418506002271fc281001138f613f80089c7705940024e3982c6001271bc161000938d60af80049c6705740024e3182b60012717c12d000138b609580009c5704a40004e29824e0002713c0bf0009389605e80049c4702ec0024e218172001270fc0b70009387605a80049c3702cc0024e198162001270bc0810001385603f80009c2701f40004e1180f20012707c0770009383603a80049c1701cc0024e0980e20012703c03b0001381601c80009c0700dc0004e01806a00026ffc033000137f601880009bf700bc0004df9805a00026fbc02b000137d60028029000d37ce0028027000d37c60028025000d37be0028023000d37b60028021000d37ae002801f000d37a600080170005379e00080150005379600080130005378e000801100053786000800f0005377e000800d0005) (ReplayFast.packedGroup 6 0xe344358feb20d239bc1c34ff390d624fc2a28f251fe621ac49f854520ba098413690411ea206d4219894c9fe725148399069086a253415b81b51ea208044a0870112163fcc40587e1209141064a090410d523fca83bc94508620c1283ad07520ee248c83a50778922253a83ad06b008224f40218943007e01146fd8df9206541ce4a28435060940ce82190331f1e40aa835cdfb1bf224ec07d906b129e1244836d06d046141c6231844ca043250c8108f030ef941be2b587550b4a1e0475c8fe8a0db24a44a45015929e11dc80a506b92422522810cebd204141a649f84351fd5419e50588c4a0cb19cc33b895aa0c7356c1f68d5ca0c3367c2368da0a0bf1e9c4ea87a4a0bb24fc7f584331299416e4a1877f13fa1df2827c82912b53cee6d78f3b1b6140de4a0890b206e204477c904ea08b00fc7a390451276010449e8043128601146fd8df9206a40cc7c7902aa0ab415482d892320a9416e248894e9f1307ec13b5051a0a224ea820c9412082242c7c450599d9e3b4432050579276195c32a9050a0ab411449d803f1e8e010449e8043128601146fd8df91292212c7fe902b0dd608ca820c7e32081414e49d85870b2616e2828c5b313c616d2827d0491fe61aec7698ec31e45412635586a91e3d3e2635a880b0d561aa439b8f1ea0671b8c2af85a2a08b41144958948a08b41147078dfd1bee40cc020893d0086250c01f8f47008a37ec6fc80fb12923ff41185033a0222532825c5670b454116822904b2066010c4a18757008224f4469803f1e8e382c0228dfb1bee37e479290351f121dfc134893f0c5623a44628eeb20923e3c2d1902d1d923c7c2b38948a09b3b1c76286bea097411482580fb2066010c4a18757008224f4469803f1e8e01146fd8df91e4a18ac47488c520861dfc77590490461412e07d8e0d1bf637dc49f8feb207e26544a6504592562522824c93d0dc6401c2d18ec90aca3c7a819d033091e253c4938948a067383c6fe8df72066412401f8f47008224f40218943008a37ec6fc80fb12923ff41185049a0222532819d033201600fc7a38041127a010c4a18e0b008a3cb46fd8df71bf23c944699043209237e401f804312863d1c02080451bf603ec8228230a0933e244be894112923ff43aa8f8f0efe09a42d185a1127e159c30586091e3e409c7748ee7208f21744095045927a3ff44a4504390962522801d0351f133e243719002a0831f8478f503f837224fa80ec9430f024074816503d92821afc4f886b69f1f1bac1194f079d7e3b647914ee58cca27b43334f87928616848168ebf1db23fa47c3503b8f5a1ebc4ad4f879e461c943be5001a002250a7c4c2351ef23e36375902b8b46278c2d05033a06625048158f8d201600fc7a38041127a010c4a18e0f008a37ac6fd8dfd1bee37e46ef8f890152006404d8f8712f640ec819902b1f1a124c4a0890b1bd600fc6ef8f4720163e24056801d0576010449e80431286382c70780451e5a37bc6fd8dfd1bee37e47928de3046203f407d86fd1fe61adc35586a91e3e08cc3f086eb206a168c2d08ebf1dca40dc78385e10bc612dc2bb857510ba403c80887391f1d40ee4a7848f046208cc07d86fd04d21bac81a89490b4616842b3903b129e2504020893d1c1e3cb46fe8df71e4a253480883a7089e112448783370d6e3be481b8ebf1e463c7c33886251f0140ee42e9039a022253281bc80b129a1cdc808503590962522819c49312fa40ac6fd8df9046140c67608f22a05f24f44a1902d0be617e478f8f230eb21c6c3bf502d927a190c4f68640a05700fc02280431286010449e8f471ffa2522814cec91e3d409e4a18ec11fd23c8c77f877ca04b0f044d783c2a0473b044095015a02a253a810ceff1e45407e4098a0710193e3601f8f47008224f402189431c1a01146f68deb1bf637dc6fc8de11bbe24fc4a48ffd1f1a24fc139849304613e3613481b91fd610cc7c68159003a02b47fd4ffd8dc63ff280eced91fd1406e49e89430c821e0476e8fe8a03327a480b4fdf9fbe251a80bc9430bea3c7c3a987210efd405622f844ea0271f9c35585670a3540464a2900f13620c0a807c307128940360a186031295402e051854712814026134823aa00f24f437186311ff14016225894ea0073ff44a450018ea63ffe38f877e9ffb212c2b585a29ff725042a38f889ff324f426d88d30c853fde16782cb1e393fd64a583bd078a38d41f48f209fb70b4c7ed4ef990163be44084ff39282242c35a4ff182a20f727f7c68b0d223f727f6c245046d3fae0d9893e9fd31ec43d58f229fcf0e9c7f2c477088d3f8e42c885f12b53f8623d890f12813f7640c8fdc9fbf3f343fd8fdd903a3c8a7edc2d11e393f664a084770142080a7ebc47708f21aea7eac10f02223c827e9c90711f6113a7e8c7cb0f9e3c7a7e7c7a312893f364a387f71dfe1fea7e5c33506663c727e4c30d06263c827e3cdcd1bb93dde7bb8c2c9f8b3ddc6154fc39eee30a27e0cf77184d3efe7bb8c249ea73d4c5a24fbd9ea62d0a7ddcf5316813ee67a98b3e9f6f3d4c59e4f439e862cda7dacf4316693ece7a18b329f633d0c5984faf9e862cba7a0cf4116313eb67a08b169f573d0458a4fa99e822c4a7d3cf4116213e967b38b089f473d3c5594fa19e9e2ac27cfcf4f155d3e767a78aac9f373d6c5484f559eaa)) (q (ReplayFast.packedGroup 6 0x416c4a185291ff93e36837908d046225f449d84f110ce099c8284ffd8a4640043928f1f0be23c8a817c943206a149c8178948a0df250c81a893d0dc6189c737906f129141ae81c80431286010449e88d320aa37e46fb8dfb007e011470580431286010449e906b200640d47fe8f8d12821bf484880411bf637e47fe893d1f1e37e46fb8dfb007e011470580431286010449e906b2006402c81a905b20aa3ff47c68f2d1e4a168c8168ed91f0e37e46fb8dfb007e011470580431286010449e906b2006415481690350b42402c82d8ffd1f1a250437e8f2d1e4a377c4a4875520261e043d58f07207a182c3048f1f204e3ba477390469f0f25243aa85671f0e18ac47488c51d92406a848c93b0a8a13c44339050a11f18ac4625039a0d6383c6fe8df72071423680585451275422e65c8ccea0cf18ac474875720cd406e7758f1e9f0f168c2b389410dfa168482d8f870c16182478f90271dd23b9c8234f87927a40b42d18567202e252c1cf8f87128e11742d089430eaa1e043d58f0712821adc487844e9f1b25f449d8f8d04653e266908f371a453b664a7892112913fce6d58ff29ffb00fc02280430082250c49e8ffd12913e1e4a0902d1f0e400478f860b1d8e1afa82ad0551256252282ad0551db141f649d8269020d41566fc803f0086250c8359035008224f449f8e0b008a37ec6fb8f2d1e4a4154844907d1f1e3e24134826d1276151443389490ac2169475c8941127a250c469905b0eae421c82c906920361afc7558f1f1dd220fa7c4cf2d1bf200fc0228043008241ac6fb8dfb1c1624fc82a8f892113250c49e88d3206a1d5c3c087ab0dc6401c7918eb9129215ac2d2508792863fa43c0875512913e266fc8dfb046139ce4dc844ea0531afc4a05057873e112280dc9430f021eac783901a9ddb11e42275055928624f4819900304d224ea83ec93f04c208c276cd06b1c1e37f46fb9038a08325242b08755141220fa81bd03720eb1f6c4a44f8ba0f614747914f3b9e7636d27f9cf3b1b6541ae835886b1fe63e2c248894e9f1741ac43589231fe7010449e80431286234c7f9906b1bf637e47c586f70e0608c27c5cf8b008a010c01f906b0a8a03fc83a8ff320823cb4020893d1db218ac8248e6f20fa3ae4791907b0b8e3c946fc8dfb20aa3bb44a7864520ae19dc3399021205a250c4a6880d10263ab477988c50eb6246c48f8f1f12b617d4484894b203e25027c5cf251e5a37e46fd803f008a010c020905520d641d47f98ed91dda253c07f854520a224f431590490c8a196482b90411cde408481689431bd6377c7c580ab003609e4814907b1e46149c2948947201a08c42318e73046607c44d38f88a053204c7568ef3118a1d744a450858eba1dfa80fc39b20293bb62a280ff208224f431590491cde4084776901e9db33fcc83a906b01fe1514020893d008a37ec6fc908320923b643158e6e9db33cb40228043007e41ac2a280ff20ea3fcc82090491db241ec7918eb90b4a15844a44ed99db201140208ff3007e41ac2a280ff20ea41248288f251e5a37e46fd80432082408482a9085129e24f46f58ddf129a3e2c406862b102602ac7f086450036196413c82311ce608cc81489a704ed420e37b870304613b660228043007e41ac2a280ff20ea3fcc8208f2d008224f483e8eb91e4641ec82486270c8a19dc2e385c51e4a37e46fd902120aa42144a7880d10263f844a6902912822434484891b12b540a64a783a71fce113c4dc87d1128d3bce7799028a10b421476c86f721053b662a280ff208224f44a19049210240b47378ed90be217e42fe85fb0c4e40f44a5823103f607c423589470a463c7c38f877f0eb22522842c54501fe41048108eed203d420e3818230a0f341e42dc5081a0a2412449e864f0cb61912817c521205d3bb62a29041127a250c83d8f231d723aec29385290a3a251c83e82310e064124816907f1e3e3b9c776877ea0ff403476285f5207a252c0fd846b03e141f6371855f0b4941ee4a18ef51dee1df2820c5810b1a410483cc9d10b75401e49e86e3200d4176156905ca09315fc2c585b8a00f18c4737505d8e5e252a737c93d0c8a3b5c3214ff3a0ea41ac07f8545008224f40218943007e38340228dfb1bee37e47968deb1e4a377c7c5886b0156006c1c684431fe6234c8218e6f20ba401c7c789490ac21d742d2877f0f0220fc75c8ee91dfa3ab478f90691e4541766fb8dfb008a3834021804120d6151407f8ddf1bd63e2c055801b071a110c7f98943208639bc4a2893f1fd610ec4a65069927a18bc2f88642a0433af48104f0d9dba3b643205007927a250c46986e30abe1be431890070b4a414432285c51f223b5c27d84b70d3a1a6c78687810eba252273ac7df129139be49e894311a621ac49f87570f0239bc739826d20a21e4c1c34e6f927e40fc7f58e6f05fa23ac4ca83891cea1102820c5810b1a16e27f9d06b10d624fc02189431c1e38346fd8dfd1bee3fcc4a790432082010c4a18041127a41ac07f854511a6410c435893f008a41a4136905120ba41ac07f854510d641a46ef8deb1f1602ac00d838d1ce60e1a820c94520e610d44a681b5074e0f6c82089490ac21d743ef883ea083111c4a75021a0423c8a82ec7970f261e0282cd059127941a66fd8df71c1a41ac07f8ddf1bd615147c580ab0036) (ReplayFast.packedGroup 6 0x41ee4a5841907420ef275fc3e907d63c82836c0cb019a3c72840c3b307623c72849c945060a0c244b9886b1275399e3de87c71e4539a67998e691cce0b227c9c9470ff627e43fe5083927616dc75a85b2a0871fdc4a34ee9913a252a810c20f041138c610182071c6240de1088f209d4f20c441a8f229ddb251c791851f1fba1ff2800c94913ca20fa755c68112b541a60f8897703e93c3621388d51285409609d9024a0b3199449f508992960fac09d83c2a06b09a40b4823a9de301b427b8944a06717742ef895aa07b1a54348895a9c17382c4958948a12b1d6478f506b8ace3c7a830cd9f1b42418447e89469bef1b3c365895a9bfb19b44e8866a9c1f20b44138f229c17010449e8043128600fc7058e0f008a37ec6fe8df71bf241ac84a901711a63e3c81e9033127a3bc43158e6ea06740444a6503d9bf237f46fd803f008a010c4a18041127a37dc705906b212a405c81e90331f1e234c81a8e0f1c1a3cb4792893f129a404481f8ef104da422482c8f0d20d242444a08eab1282416c4a7894320021c844a3894b0a860e6c22e8eed0d6d3aae78f8eab1d4e1afa778c943206a3bc44a450498eb61dfa801cfe90f0140761818944a07b40f46fb90951bfa383c80e9011129941565c18b969ffb2f2c10a8bcca03b00fc0228df91bee382c8359095202e010c4a190351bf6010449e901d11a62524778862b1cdd40f6020893d0086250c46990951c1e37f46fb903d1c1a01046fd8e0b1bf237dc022906b212a3ff482a8941202e400c2a19048a00701140218df9007e250c84a8e0d008237ec7058df720d641544a09017127a400c3809036a07b40444a65049928224fc49e904920b23c344a6903d04da40fa824c6e30dd608d413487012091415682a894c9ffb37e46fb8e0b20d6425480b8dfd007e010c020893d1c1e38340228f2d1bf63ff44a090210dc61bac11a8701206d41262c5857f209241d64e985bca06f25046fc8df71c1641ac84a90171c1e3cb46fe8f250a8640dc4308948a043250c81a902b204241d42a1890b129a204443390109ffb41544a65017821624ea84ad06b008224f40218943007e382c0228f2d1bf637dc6fc8f25212a234c7c790171ffa18ac7374ffd9ffa3ba44a1893d129e234c82190332042420c43589411f1e40b42a18f9321262534840810120d9420684086bf0d6a3afc4878f2320f6204c7568f1f0bea252c22f839b1cea1142774cffd128624f47c79043127604344a086fd128624f4469902d1dd2413484c8945070a3e4a826c9490eba1e043bf89f31e463afc759851d20993ba64a086fd1286253c46985a30b423ba44a485671e3e3b1c2fa8ec51296117c4a6839b0eba113c3c0877f08f23bf478350179bf237ec01f8041212a37f4021906b1c1e382c70680451e5a37dc7929017213a250c49e894f11a63e3c7869059128224fc8219007128624f44a788d31f1e39bc7869059128224fc821905b1f0e40cc2a1894d207e1c0435f86b71d963aac23c8f1f20021c844a3894b073611742275007928a401c8348f872066150c7c8890f129a40fc21d8701036a0c1435f83d7088e3aac2278f1f13721d6c7ff8946a09b413478f5099a042250c82d88690e3642647598f229e0f3c1c35e504da09a2502774c9431dd240bc4a2838512921d643bf871b1dce425c79189e1204540be4a1905b204e21a48174ffd9ffa21ac4a1893d11a6410c81990211f1e40b44a68f93213e3c7c29f8ead1f16204a84fc94f0bea407c4a54f93a042250c774875b0efe1c6c7738f231d66204a823c7ff128d424e7558ec71e3d40be38d902f21313e464a086b704da08c284ec93d1f1e250c821909d2066250c49e894f11a640847a3886b128224fc2a18f911282250c49e88d310d6253481f90930e020404823856112913e464a2894d207e10ec3808101036a0c1482882b707ae0f6c7c8881309f63ab425b85331dd23c7c31786430be63e4c4a78529128e0cdc2234f939f261f44223509d9f0e24fa778c9430eaa15843c085a50b823fa2774c9431dd23bc43bf509b902a278440950998e6e3ba44095027a042409c2d050978e363ba4791853b1015425649089489d7724f433886250be2191a809c51d20253afe75f8ebb0b4140fe49f903f132a3faa849c9431fd21d5c3c04f0d9e1a24f27c3c93b04d2043276cc5f50bdd421e49e86570cba1912823ceb31d7216e283fcd8b1e72363280ec6e30dd608ca820c949109641027fec93b04c60432817ceb51e45405e7068dfb1bee24fc130893f207e05444a6509184c208c27c6c337129241be3aa883ea0ab24fc0a88261207d40e6086893aa0d741ac81c4f8f8dc63e3a822cf230e4a1ffa835d06b008237ec6fc803f008a411482a893d0086250c7968f2520de41546fc8dfb0086250c020893d007e011483588d31f1941be4698941211a250c81a893d20b641bc11886fd2122251c4a48755202e24f4837902f0dd608ca817d08d128241bc11886fd128624f481a905b205a40bc7fe894712921d543c0901d207a41fc30490211fd2147478f87e51dce411a80bc94f1f1e40b480e8463129a405c30586092042421c28e8f1f1dd23b9c8235017929e250435f86b71d5611e480b844f20170e6c4a55091a0b624f44a185290a4640043928ffd1e463c7c33886250c8d407675d901c9ffb))) (q (q (ReplayFast.packedGroup 6 0x5d47b051e99e520e7409a812ea17b24f433a90bca3cf3c9c06180a10105479649e88cf0c0619228f1cf2521693b667948ed8a04b252c1f59024a04325040a39020a3c33ca40bd814d025d3dfe7bf893ca3bf439c13b51dd848a08ea7f3cfe7129d476e119899d046d417e82f8944a3b33cbc06051d78cd224fa8eac66f127d474e227894ea3a3111c4a751cf87ba25328e6c6bd1281472e35c8940a3931aec4a051c78d6e250279acf350e114716335893ea38719b449f51c18c9624f28dfc355128d46f67958718a3773ce447851b98f3e251279ecf3d093146de797855aa36b1ff44a351b38ff2251a8d8cf2b052946be3fd8946a35b1e1c4a151ab8f0a250a8d4c7a71289469e3d08944a34b0ef44a551a39e5204ba8d0c353128d467e1ab8946a33b0d644a3519b9e6e0e5a8cccf310c45465e7938082a32b0bac4a151939e4a00f28c8c1b5127d463e1748942a31b20fc4a4518b9e660b228c4c3c51295461e1dd894aa30b0f044a55183877e252a8c0c3c3129545fe1ef894ca2fb0f8c4a6517b87c225328bccf39088945de0d2893ca2eb3cb403d5173833e24f28b8c1a3127945be79485eea2db08144a0516b9e6a0a1a8b4c2091281459e1808944a2cb0bcc4a1516385e2250a8b0c2ed1285457e44f894aa2bb22844a5515b8c8e24f28acc6491279455e321893ca2ab228c4a551538efe250a8a8c7831285453e1848944a29b0bfc4a2514b9136252a8a4c1051275451e081893aa28b11244a751438b7224ea8a0cf270a3544fe2de893aa27b16cc49d513b8b7624ea89cc5b5127544de2db893a9e7f3cfc2524f59927a18ac4698646a1cb182c4a0512580ae01544a184e112793eae7d5912516023d9457b8af91606172449d8ae315ce2b448728ab701a62ae27aacab7157215cc4a45125a24a3d545718ae11eb23d545709125226e43945698abb1f3a433c7b48f991e96438c7cb8a4d12de293a7accacd15a23d648725137956e032455c513584c608f2899cce71c1e33a2898c1a1127944be16a82d71e3944b65be867916fd44ae084893aa25320bc419895aa1c7438c5304f559eaa2baa830d0611b49449e8308da2a24b3d545764f699ed22a32867d0cf1539448e0e08689127d44863c08942a23f36046c1843d129944760f9899303ed446e21b842d12b138ee09e8e3b03e9446664a8315192d445e5e586c917994456673881f19d1444e5e586cd17994446430893aa21f1a1c0ec8f23221b3ccc790510b980e439c602510997b22f6c5e58bcd177e26945db5107992a1ecc64b51058d6a2502881c2ef128544064a182f312da0bba87fcef109ea24ea85dcfe921763c8a87ec1b7127d43ee4a582a708d60ef287cc81b102e256a87bc7cd0fa23f967f2894ea1eb252c15183e9078143ce4a582a708ba0ef2878c175048608e2877c43502d61042876c76121d7134c3bf50e98c5e18cc78f50e784ce09c44a0870112753d8612482329f4b09241194f5f8a8616ca7b1c447129d3d3e0ba82329ebb0d9440f89469eb70c144a24f678c7a18fc78f4fa192960e7c20b83bc9f473c942644f418c7218d478f500d8282403449e4f4392861d5c46687869ea71f543e98f1e9e9b32541928c96a1c343847a68f531e863eb45948f411f463e847b38f5b1eba3d3c5848af716162adc7b18f5f15722be42bc8a8a9ebf2a445528f5f15722adc57c8af715322a6c07285ad12753d7e5598aa115622b1c56c8f5f15dd3e867d08ac11f4a3d9456a4fa39f4a3d947d18ad915e23d9c5854f4d9e922d4a870cb6716ca43845aa8f4d16ad43867d68b251f6a3ef47abcf4916a13eb67d68f571eaa2bc48708fa315b53d5e5838f5515d62b845718b0515f2262c57b4f55a1c22b5c56a8f6321cb3e7c55e50e19f3e3e845614f9f9f3e43848728f551eae438c7b050e59ed22a3a870d0cf153d438e87190e11276297427a8a5ea1c7251487190e11276297c2798a5ca1c724fc52f806f14b9438652e8ef114bd437e6098f35182943766268f33189d436e4a48c5b0ee23172762c9491a2e218c68a5023a0463b144a58d7911b635da811c94320463b144a58d7711ba35e2811c93d1aee10ac6bc4ec59aee3c346bc5061a0c236847628d9ea0c3252c8308da12046367a830d061129d3e6e6de8f3d1b7d43666e28f3f1b8d3e8e7d08ac71f46433c7ae8aa29f433e8486c8f691f3543668678aa0a1af435c6208c3f056e253286bc945187e1cec62050d584062502869c149037606da868cbcb04522f32867ca99211a2a6a866caf715f2432e2ed85d71e4543266478ca3194a325464b8c89136e31fa863c9430ebe212c268877ea18b250c26d884b20b5430e7918f2f1e4143064a1884b1286136c3ac877ea17f1ca43ff50bd89aa192a85dc7250f0d42e646f88c9118942de46788c4a16b157426784c8a16721b439f50b18eae233446250af865e1ecc4a150ad9ab60fbc6ae50ab927e19a48528ea51e4542a649d8eb71d8216d2853c7f5128d429649f90591da219a2851c331064e3c82850c941029640827c5c20b1281408e230902f9d8a252a7c8c44d129d3b2e4a28fc91e42017c808500790ee21e478f509d8c8a24f2783c7d712913b1647c8465129d3b1e49d85b7210642662e18f22a09b104c20d89589ceb3f54790804f01c53ab63b2876b1e3d3bc6778806b127d) (ReplayFast.packedGroup 6 0x14ec95751518e4e454296fd1571d3a456296ec8c911a2256a95dd2bb12894b6e26c88d30cea4b667ac92d793ce427296acd4325a7354c6b152d19eba3c82967cd81087e360a966d23d1d8a3cec9058fbd1fe63f1a965c3e512b14b261249034a58f1cdc390887723794b163628f22a5871b148db52c184c624ea95fc6250c523c7a95ecba9177d4aee95a89fb25754ae64a184d925714aee4a284e911d23f3a95cc8d3256f44844fa9150a56b251427488e9234d4ace29291409e0b3c1440952b18a7647c44a050319276150c4088ef92062450a956c93b10ce4ab2957cfdd1e461cd440a52ad9276150c278913ca55714848a051559dd23b6c8aa52a98462266c11b52a789b24484752909ca54b13347d152a3a27e277c89b52a19286233494fc72b1d3f454c74f91aca08b251c7ef8fdd0a56411294ecfdd1e461c948da529b9276170429c9142a533253c94bc46322894a564a3872b120a410a949c94309b623648a9529190a2136c947c52d0dce168a946c62b0c763d8449e528b928e3c8c7ee852b236940be237902ea5133e0c1548946a50f14dc2e085bea50b13447d1528382e23c72940c93f11c619dc8eb527fa372469c77b90aaa4fb3b047618f34a4f7134c7d1527990fe253c1d7894ca4ef439c846913ca4eb04cc0a691a2a4e745844d69162a4e3251c292890524df251c3959250a4db14a42e085a69e0345747808ee8a17742ec4a1526b929604fc21282a721f626f48c35269853646c2933c94f08c63e42932c94708c6022c8df5071a0e2253a92ec94300964972931c3ad07563c728b9c93d084a04fc8b98999226149860dd81bf1e41497e04991bea4bb250c15384252329496e49e8251026644c292cc37d10a6251a92bc87b10fa3c7a92ac7372379494e929884906f2251a929c84d12853e0e7c1872d128549464a388452085493e3de83151285493669e8d4e9ed334c46868f68a49733ac67e524999863372923ccc319ad491664d8cb0a487436c642524198de321286ecc6f1915437e86f90dca3ef2f445f251ff97a22faa7e0d1f517753efe5d28bba9f772e945e04fa79f4e2e5a7a4cf4916e947f65ad8b74a4073d245b7520796b62dba902d205240e33b2902d201240a3362900d20124063312900d10b240232ca885d0d72216327286bd0db21ae321a86dd0db23fa3eec7df8c36a1b7436c63851fda3fa3f048ff8bfca3fb47ec8fe8be6a3f747e48fd8bd2a3f347d48fc8bbca3eb47d48fb8ba6a3eb3e9c8fa8b989f4f3ebc7d38b849f5f3d247d78b709edf3c9c6f28fcb1edd3d267db8f4916b948fe6f08ddf1e4a018c7fb803ca1870cc43da87b7064e430a887c67f03a2443a809cf270a6a404a830c27d015d3e6e1c780d6a047125c1c54f9f892a08b27dacfb51f3d433e7da8ae7219e408c57f4fb79f6a3edc7cd8ae8a0ff41fc8305209a4124182906d07f241948f6904920ca47735646b452399aae35a291bcd591acd48d66ab8d66a46734dc6a452319a6e351a917cd051e9548b66728cf8a457338c67c522999ca33da913cce319ed489665c8cd0a44732ec66752219922329a90fcc93194d48766498ca8a4373ea463d4f7797e23dda90ccbf31eed485e5e48bdca42b2f1c5ee521397922f7a7d6cb9f176143868708b909f5743845c74f9f95ce3eda7dacfb51f3e2afa7dacabb15a53f1e6db8fc69f7b36dc6dd5211a4222de27abd21116ed438690890e116f53ee67dc8b5ea42348447ab8fbd1f6a3eac7d68b26a4233ee45b1520f9f722d827e3cdb91f8d3cee6d68f3aa0c33674830520d9b364182893cd99224d482e6cb9126a0ff35d483f52099ae641fa871cd7121c53b166b790e29f2f35b47cb4f4b9a263d2a7cccd111f313e266878f891d8a346a7c4cf891a4d481e66a92059982480e65792019932442e64190d7a1b631b27d4cc3d1f513ec661d8fb09f6730e47d950dd986a3eea86dcfbf21b6437461990d71885437686e8c50a1b7436c62f4f7798063dda7e2cc011f893f0e5ff8fc2a1bf2fec7e04fbfa3fe3efc86f8bf92216302286fd0df182d47fe5f191fd979e47ee5dc91f9974647de5ca91f597023e9e5b68faf9e922d627dbcafd219d3d268118f491f6e3ebc58f8afb1f4d3d267a48b4aa0472b947cdcabb159d3e765278f9ca1b329347ce4fc79f8e43647cd8dc2a1b343646e54fc79f8e408c7cd8dc0a04743646e4507fa0fe36248118d7ea0ff41fc6c950e3a1c6361c8118d7ca1c741fc6c84f979f2e36148118d7a9f2f41fc6c74f4b9e963b1468f4f4b9f1234aa7cccf991d8a34727cccf891a513da67b48ec51a313da67c48d249f533ea47b490d718953da686e8c589f53436c6334fb19f623ea486b8c489f53437462b4fb1a1b631927d9cfb31f62435c6234fb1a1ba31527d9d0db18c53eee7dd8fb321ae31127d9d0dd18a53eee86d8c609eef3ddc7dd910b18213eee86f8c1e9f8b3f147dd910b181d3eee86f8c1c9f873f0c7dd910b18193eee86f8c1a9f833f047dd910b18153eee86f8c189f733ee47dd8fab16463eca7dccf49169d433e8678fb91f623ea459050cf9e922d327cecf9d219e3da47cc8f4b1f2e438a8f9c86b12760e144348944a16b43a47568f1f09da42d2755c81b102e3aac7ee50979dce425a8f8c477129938c67188940a3df3c9c0508082a3db090c09f81f4a3d7)) (q (ReplayFast.packedGroup 6 0x1cec15b8944a45f250c8c789b522c54dde23191bea32324fc0a481bb23214b367988f22a7734b0c791537f928e4dfc8d9511fa23e355491d93b925994d8e88f936326ee323c90e908b244e48bc918930f1a8634d47cc8d0119e6337c6658cb7194a43249c953ffa23e4c3a9fed11f2599482688f9208a7f74d8c9174f69a6ee4d8c7b44f97a23e3e5a7c4d3631f11483e967920ea1bf4c2c86f50dba59e4c2c97690db19153ece9858fb2a3f74b3c97691fb17d53ec69858fb0a4374c2c90d4f57a59e3d5a7dcd2cf1f713d2697692cf1e9148469679210a4034bb498592cf2402335a86bd2cf26164bb486b5243a5da4b3c98592429f834b3c9768fc0a3f34b3c97691f8a2174bb4967930b221632c2901d2ed259e480a9fcd2ed259e47ec5f24fa7a59e4bb47d34fafa59e4bb47d74fb7a59e4bb47db4fb5a59e4bb47da51f5a59e4bb48fa8bc09f5b3eac7d6523da23e48f283fd11f20fd483688f920ca1c7447c8714ec5a23e3b12919d37724654fde9bb9230a7eb4d8c7cc4f4ba6c6341c7a553f3a6ee34ca82ed3771a693e0e7c1905d128d4fc60a791a2a7df098c8ee4e0da26238348b853ed82f605fc78e53eb92963c8475f82a323054fa60a89168a7cf061c0c48f1ca7cb3ff45ec53e3918e232c4ad53e192763a242728ec6a7a724f485e84d50cea4f4a9efc6d90dae3c8a9eed3ab233625629edc93d049205d489853d9a36627d48d753d7886605347b853d5927a47049e9c9e921394f4649e805304a245ca9e7cc952186325a9c0c84727014f364a1804924e54f2e5e5822717994f264a3809308d646829e3c53b101d4f1612291daa78705bc7b053c195f2172457b53bf83024ef61308238a777207475a8810a77335946a68d50a76f1b9c8ab53b59ab64e446ae53b384c6031c11b53b19ab6357445388ab1fc54ebe97692cf1f5e41547d3912d16d54eb6929918ca7570c3c1888958a753024c04a9042a1fb24fc130815121f94d36235934ca74f32044a28ca3194a4e9688c8c89274731a463953a196fa4cec349893ca61b327c650911918d24902834c45f20d144168e389ef220943863ab88c4a73f0fd44a650d98e463ba27d5d2cf1f5643645b48f9d273e438286ccf5721c13e7699d8b54a6ef34b493c8d2ea59f2c6c8068b1ca23f447c4a2894d1b064b3c9bb52eda5da3e7426e90d8a5db24f49768f9d09be4362976c94321b201647ce530ba616251c976930d12854d8e68593631a114e7e7dc9210a53b4a744a34efd8ada14f48a05313818e09a498950ed9286134c8768efd22414e760ba939b8862104293dc56f09d649ea9ccd12d16ad4e5e49e8047083204fc89853959dee3c0c4095393990232229c8c8af115a3c8a9c7c37106f62562964c0c725914e3678f8f410ade13ac7d14ea99d523a4c78f538b8ada15bc78f4ef59e063bdc40652d9927a19d431592d89dff3bfc77a8814a7133c0c77b8814a70f24f478f90e90be64b7a748ce931d2244f2782d1431d2e44f277dcefb1e094e164eb85a4a70717142e3895aa70314b4821537f93b2411a9bec945127e23a42788f4124fd4dee49d85c10a6e450a9bcc43308214cc64669330a0571b9c26d902aa6ef23a449f537583024dce1348230a6e3236c9b6536f927a2364300902ca6db3c344a5536b928a23a427891b8a6d3448477e9152a6cf24fc032893f087605440bf8f70a6cb0ad48d85363a6c6215c1bc8942a6c721544a353618096464a9afc93b0a864142772cee5127d42a62e685cb12b544e689c90a8a6bb24fc338860923a945464a18fe922a23c8a71cce391e414d6e49f86710c123e02983c9431fd24c1a9acc9431fd23c8c39391aca60b4c148d6535786363c829aac93d0ce217e47bf89cf23814bae13092eaa6a719c47914eb790164ba440a8eb71e454d4633991d6a69f358c6b290631a9635429a6c093264944e675c8eb322714d2e6a88d5ea6932df40e68b7ea68f2f2c3688bcca19f44b45b592069ecb10842338f3c9f6b3ed47b290cea68b327c9a1cc7319114d065be868f16fd4cfe6ad88af1ab94cf689280e2a6772df40e08b7ea5bb4b7484e4ec39d86250299cc9450f624aea99bc81d0a72204299acd3f1aa14cce3698f22a663252c4698f0d263e24f2997c08d043a447296bd2d722b54cb67de8fc6a6572df43438b7ea6532e845d44edd927e250430491c31dba40a2993c93f128218248e68edd23854c9609f81eea5731ec495c532384d208d2984d0e926114c865e586d317993a9e6738ea719d14c7e09f91809da747247699104a63b411c75e9042a63710fc49f531984be09bc9655317849e092449e88d31efd4c564a291a713f63f3a989c24902d208d2833c8d320cd4c465be867f16fd4c3e4a68d4d20c648d46a98d6325994c36617905d18614c2e6178f8318613b0e29d88111d864722965c3e725954c262f8916ea5f31b0497c53079e4642ec3929305939e46aa78cc4f1127542a685491ae9e87250c3958f429dc73b8c78c895aa6072be457b93018246049479052ffa2de3c7a97ec1cb22f14bee80390b0a5f31b1c4ad52f799be33ca97acea51d364752979c085232d4bc66798d00a5df3a247428e9b21554bb6617928918614bae0c08230a5d3251439a88151e0646a2973d2e11fba2042972c26304614b8e4a28fe91e461cd48d452e193c2) (q (ReplayFast.packedGroup 6 0x9149095421a8423f7aa6cc9471032536292bce7b1cfe18942fa860b24ad540e12194569c63027c718506f929221748375501842608344ac54ff813e44aaa7ec63b0c56484c121893ca82f2504107814b282d53ee4a2914f12e63d6aa7cd0e7046d399e64a8e67192d53de2fc86c30ce246628a6c945087601a48a654f5a1ce1bcc7f654f3a5de4aeaa78c37f28593d9e8748f671e8224f449f824323b54b0696092a89fe3253421d8ff09e1b3c34215894b119e24f2908cbf728ea2fd2919d23324224bfc5b95211a4222e2a97fcb7d16fe2dac4d18b68a6374c6c4a65257a4ae4bfaa77c5cf0baa3c8a721c1ef1c8607c2a76c5431e0946c615891b09fe3253423b8ff0a52f253c7e59296a9d7332c6b18cdf1aa633cca579426a9d32d5c8fe893d170e2e2499d94e796d2481aa72c93f21ce098c78c91d6a9c7090c11954e18e3e3d4c8de54df927e3d0482c51c9a1ce09848e454dd848a41b4119504f9046413a778c93d0ce217ec8ac50ffa1fe3bc449d54db812607baa6cc72926fd478e73e91e2a9473ae4a5154d79abe438a9afc93b10ce4d7aa6ac97b03ed478e87491e2a9a72f2c1118bcca42708cc4c28238a42f485c9098bcb179a2f0c5db89a517693ae62d28eb90b455346122823ca2bf12444a74f0f9dd23c3c8af54cf826e47827d9c93b15c23d547da505d992a325c88c87c51285525ea4b894aa7f74fec82e4f4b9e9641729fbcf4b27ed3f0e7e18fb29eaf3d5c5c55233a4222e3282ed05d24653ea682e8d449f633ec49858fa918f953367d88c78a9973ec463b53f59a064fd2a64d31b1299531e069856312755316487847d12814c6e21e894511da4c6aa61c0d30ae624eaa3ac2550dd624f2a53d007294d3a067409474a983091411b525f928e11ac92f527b8c5249ea9f0ce8727c14f5e0be93d6a58f1d6c963528d8c6e4a3293ac16724e93dbe6ef8f6ea6cb0eac9b2543589d650d2966c7b521461edc96654379ab635748569436a7b34f644a352b7a56e250a7b2c3751ec949ce9398942a7434e845bf51fda41e47f28a0c6a1228152fe8738263220b44144a054bd84c625028a4c76f0eda3c7a80bc93b202e26148a454bb91a64da2a5cc421083e2562a5bd35327a952d64a79081228952ce4a7848f228946ae26b91aaa9631cac4a154af9a024fd2a56c4f120b1464e0329192a95710a479e54a9848e08fc4ac54a79e3e3d04305869f293d52964a188d309b6454aa51d3691e45528649e84cf2801527e2fb916ea6fb24fc4a2936b0e6e4df2a4ec6752389526e4a58f6512b24b2c20f9188a933439c9545497a30646248068f0d22ad525612281f2a9270e8c1d28f1ca28314948a05491819e034478e52938e564a4aa47d3fb27ed523634491baa15f31ac6395473a8e642bc4ac50399f5e3e9c82a933b16d151eea3d9115128d43fe87f84f3127d44ae49d912b12e640e270cce191c3a07ca7c4ccef27e74fcc67f8f88a917229c6ae548996fa073c5bf5487927601a483e4e239c46389c0f94e1f9c3e38940f94e319be637ac4a082631c6152162d389cd0b514d4e33a9352a907494c423884b128e46841538942a9031a9c3528f1ea8ff1fc43f98ee8a8fb3b7c791547b99ce0da4674547995f22bdc08c93c112754bc666f92f127e951de831894ca15f32548578c96a8eb401c39191bca8e7325c64a831f065651c64a29107128551be64a89b7192d51b618f832312b142be85783231289492e9258f68a12b1d7c84a546b928a21948d3c4f1234d51a649d8865227945de49e917712e245c29b9d3ed01a64dcaa33c9410a761b4ca32d1c913d6472aa31c6a10a824aaaa30c93b04c644aaa2fc5670a421a848a0545d82de05cc78e545b927a136c3759156a8b33964790545783de38840fa545592822ed488b9453977e2f529dbc93d09b64edaa28c46b012607e296ad05d25a9513e6b18ec4a19343249d350d3a1a624faa26c8651275512e0df81a6a7034e044a35037841e40da8e1c93f0ce218248e14ed392823c147699030a8931f643ee8f1ea2831f742a09140a88f2f2c5e691130daa256a9b2c33305360b2c9b254458312377c1698049287d510e0249194a2132f6c8848bb5177d510611c8981046141e683c893aa87f3c748369192a87b13bc314943b899e3e8aa1cd34726423c8aa1bc3f112b150d631491e2a7bf2f2c9ef8bcca46348c44a654339286440c4d59160a863074c0eb8958a85f030c0628f1ca85b0dcc4ac542b99e650a66b18d011aa64fd4a13d05d1a85509607080dd03dd508e4d5919ca84314a4791541f87e6253282fd38920bd3e0e0498f4724a14a269448f831285507679b895aa8374e447968f20a83304dc0f75417928245a44be916ca82b01a449d54138266504612881eea81f04dc8d2540d8e72473aa05c32112b145ae089916aa28f09cc7b84e1b921625349f889409ef33de470d91469e0731fc4a28c9f1942441c63592409d3f46b474f8f031e454d4649f86f126a150265be8b7f03a2076479050998b82426289bc93b226e277489d540783de38cc0f95405822604544ac5403826205148d15401927a18044679156a0af253c22e9056a1ff01bc87f8944a30f0a8c8c34f99927a04fc025817322614e4e4a7939307663e629c9c94f08c6474a7cccfcb24cd4c3e1bb837d129240043aa8942a463) (ReplayFast.packedGroup 6 0x45be305916eabc324f426d88d31cdd577e49e862b119e3bc28c2d18512954cde4339336abb357644a455dd927a19c42fc91c0abb7097411f8238a78f20749e352cf929e252c22f92cf23a55766aec8847129a10c47b48944abb31d9c4a2840b080e101420483ff27362532aebc93d0cea135484e55d3aba6252420389291e9d5756972893aaba7101cad395d3130a43c2ae9c949207224eaae3cb692b8e24faae8c9490ece4ee6432918ca68b32044a2894318d644649a252ef927e4bbc95a52e1aa464b847ee93b8a93f18d4305949eab8f480cae355cf9fba57362948f92ab971f2497352558e4621dc92a55c98e46495294ac52d25293ab67568944a65b41fc893932cab8f41549cc8f54a61b32044a28c7519124c32adfcd3f2b7d5716a6c9420ab871c8c82155c18cfe1a1c791513f9d1a3a2c84c913f13a64deaadfcd5129ad3a865e59583179956ee84c93e109ca277c89f4ead9d5a56ea74ec13323453a5e74b85a91d2a3a748eb4e979d2e3a848eb55bd9e5e3c8aaddc945127e13c4433908326f956e69219244ab6f1d7431c9544a40b15a426885a2a8c7159ca314fcf928a3f3c4e991a8a59f0f348c452ed8e464e02985c7b51e453da64a487c910ba4632996cf3b1fe64cb2905d20b1fe540e64ff951d908e1f2491153ffa05e24148d252238ac2562e430918caabf2e4caaf5589ab12562c911511fab163ea488f93ff2a393d565c98f5520714846ac48f55172648447b4930b25da4b3c9028cfc9eef5624ac58f76ab6b562c88f5363ab12562c9b153af97263d549d755b3ab164ffa9fed58b27f94916ac49244a1b72e4c7aa921121b547ee7aa8b9323f54896ac49224a11756248454f499eaa3d22900d5891eaa2e4c9089200a4873d545c992429f833d545c98fc0a3f33d545c991f8a4073d5490153f99eaa2e4c9fc4fa79eaa2e4c7d34faf9eaa3eba7dacf551f6941565c99054a3eb2e4c7aa91f49f5b2e4c7d64fab97263eac5cf8bb29e77562c79d4ff3ab163fcaad8d589196956be5c98b9cab5b2e4c5cd55abab1232da94ac851252956a609f845f078d41d683a9142a58b1b0c96255a792522522ad2c04b247d568e09f845f2349442e4948948a1af2e4cac48f5521ae4914ac6910aa2db3ff45da5177927a04e48bb8e3703e94e469cf8f2f272149de4a0814b1282083c850927722d956865eb8ba11f7d567e278908324fd567610f8958ab3724fc27888e923ad47fe8ff8fc2ab2f24f40299596ab3326cc8c75597927a04d4898c4252261549e09b9526ab2b233caa6559389b23c8aac8c72b2a9d563e4a18425231d563663f946f1901562e4a68da7298a36a2ac4ccab12921f7c6565587978a44227cad2311dde3e52ac2c6c904322502ac1c22704463c82ac0c63b02da24faabfc9470f92211c8d753e592822edc5e193e4a49f32549278c96a30b46244c99184aa7f3544677953eaafb0c4ca7d557b80a20c4ca195579a84e354aabbc7630ed23c7aa21c377288555d6469908eaae7098ca488236aae3252c1538fa0a50705e4941556f8c565532ab6c847100155ae9209569a3ee437aab1c94b054e558aab3c4dd00b224f2ab2c26329224aa2ab1c45d231150f62b4876928795586923924aaabf3d54896893d281251e481c555d9796085c5e6555b84c605d412480c7091e08f2aacc80f140a20328decf1f289246f27c5d0371f153ede7db8f55956e2ae47aa80d31275547e5d58bbf2a3d555ea658c8ca14f251c428852d214d55563ef9056a63f252c20c931eaaa71d6c3b08f1eaaa33f2410e93aaa367251c8538a0323653ede7db8fb527822b8aaa7c947108a411a93dc75f24f555364ff88c4aa97498c8f05549a01a04fc7744f4f84863d3aaa3c94b054643d44c99188aa8b13bcaa1c5692509428e64a90a3192d55067e18bd517d14b3664a92cd192d54fe9f98d3eaa7b045c8cd50f392960e6c8794fc5908e3f128c3c93d0486252c09f91ed1c1a45c4a2b8e371d7e461c79054eb826a46927e2c52d100147a60a791e89f8748447e14f77a422485c5e28f7717b2486c5f692211f8a422ca659227191a523c6519235196e53ac9fe50dfa422437aa9dd2111f89486690892189e1b48447bb50d7a422435a921d2112485442e908910aa6e34dc47868942aa73105c20855378ece2522a9ac261046154ce4a2886524fd54c61229212aa5f116479e552d891e4baaa95c4db127941064a4886520814b5642884db0b45488e6398c8f2192487465b92231996489c66f948f19e648d4a5792d527f9432664790c8aa5304fc121808b03dd527e43c949ea56f252c09e83eb23014ca65ec9109222e4ca285dc9431fd242ec26c92b6aa4f11ac0f7539fa83e4e7c790549d927e13a4a4e52eba77e2604975532792823b744f09326aa4b2df434b8b7eaa471cd440c909aaa4332543db8c96aa3f3ff45ea551d9a7234faa0dd39f283551f696f947d22b14ab695686fb1275439622d8f3ca9cb24fc87394e521ca3e02800c949108a1d54800551b903a3acc408551790c2545aa8ccc95192e3d349ab551792924e2c78f875f2319545680691a4aa273a24746929ca55f2524422906ea66f4cdc957551189d219d48eb550fa3864b9aa10d421128d543633986771fc5542e7998f22a837507ca0d5509811a038a71ace352311541e29f913caa0b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c7dc92331f562ebc90b8fbd19f6365488a89432c8a5684b09962b1f225b0422c834d08a60d2cb5d56c199f6445465e8cd32b11538e5d094e3175218ecaa6842b2d8259c402996372c723204669837706e632f488d90d11eed5b065f08b571f7248cc7d58baf242e3ef46ca91152c8a5684b09962b24ce32f46699588ad7f207c7c9562b9f9658aab5ec9052552097c79395a50c763d04119872304964e04b428fcb103e3e44229834d2d770d444ac9197070203b49ee56b989ca475a912c94104c656947ec92629f633c8c7ee91b6a27f44fc49d554b9bca552aa70c7591d06538292bce830d52495aa67c39d299d51166f18de12889486690c8fb09e1b3c347d8521ba432486a7decf0d24353cee79d8fbcab5756ac91256b7ab563332ad7d5ab19953d5e7ab95aea46748ccad7553b97de54eaad6cb892b595aceb598940a92f4624a4b5699ad32253a9c6d149271957deafb893cab931f2cae45223a4462522abdd57b1285510ea218942aa8b1d7caa255139d1e544aa0ac85d128a47cc43094152039478e73c91e29d0339f474056b5a4f22202b03d60705b13bf63ea8efca93f1a7ca4f551daa3a252294ad295128d550e3af9542a7af4f5c49f5669acd25682a8fd51f2b4156960b995a4ad672edc9f2951f2c632fb45f4953b2c614c0e04381eea54b138c95254ef95f22bdca779302ad6321442d58f9309ae3f72865c5a12a26432ab57c45f22895ab66798cd319bd5aae4948948a3df022c8f752b38a824aca86fc92912914fe69fc90dead530fe41fb8f20abfb57f46ad562b99a658aab53c1e122d1387686a8e1d22d15a965ea91feacd359a4a8f56a399a6336aa15ccd328555a8680681eeab7724ec74495ba9f872414a6c51fba3f63f0ab4fcf791f915a764a488452d372184b3d569988ba3f2c8a2569788be5a56a499144ad27159c2b48f1ead23090c11c532588be4c92969d23525a55a3ea499144ad1b524cad1568b903a46d2b44d0551f755a1ea2e8fa4ad0b24147e2568384c64aa2a31d463294d4cb64a48861271659ea7cbcec51f2e4cb2b40cfc922c557fe44895feacff13a47ee567bacf62522b3ec94922923c7c2b4918cacf727fc8c65039a0722522a74d4e92b5942ce8598882ab633284ad855b3a84e56caacbc93d049205bcacb5669acd22f52989d5812a993ece7d98fb726262b32b3cc94510ca4daab3bc3ab075a5174781567595f2047457b5139a27220dc84156738ede1db4a5356719286014c1bf84292c7159bea2e9212a313252c8c4898f2305569606895a4acdb09a411e560b95ee047cb05566b9e625462b34d117176d47de8fb90dea9df3ccca775667a19a490ab32d45d0465598e5668b57127a24ec57093c11ea9557e7d48d52a3ef49148fb5645959a2d5cb2290551e66557ab30cc6b128625146409119259d4c2e98893ceaa43325464b9521261544de2739136acbf24fc5b5933b23f159767d98fb725922b32781d06d1ec151bead8946f1e05596e644963cacb3252c09f842308d24692b2bd5a11ffa2f52898c93d00a644c2b2acb6b035e2da2b29c25f047559466798cc7295e336c7a58f89223d593e5f6953aac9b20dc89c54598922484a9cfcd5b273e3572ad4c39b1d7e56a293bd41724ed38467089458ac972e1cad65639ac724652b24c5231f25591e9959438ac8b2b345ab893d20aa3d5498890ccac870f4c1e69184ac83252c1cd95a2a7e304cc9f8563fa21e2dfa77ec5251df958f664f95b0ac7702347e4563985ee463ab1bc2f905f64402b1ad20720a958ce5d58f76ac63532c7e19588ac5f44940299152ac0f1dc44a4542d92864eaca169606ac5b586418691029dfb1a8477e53ef818e4fba8c5c30d231558ae65e9588abfb57f46ae56298d864662a15d23519be50aab13c1f1131a07cab12d0551755491682a8fbe9fe7325464b905d0f82256a89fc537227d449e7cb91271fe555aeab59244ac4731d4644562199b6587e64f95b1198d587664a831b192d4c3698695b0ac373a847999438ac332df45bf94091e5e57027cccf99292556865d595a0a85750ac9fe4f99927a090c7cc56179e664332ad0cbb528aa2efcad0561599b63e22b09cbe91f85584682a8bab177d583e4a180510626440ab06cacd12762b849e08fc0ac1704844ac5607ac0e250ab04c25321c94d169a295b0ac0f45944b89162ac0b252c22f813f084a524c8d2560392961094ad15601a46a509c969d2d327f957fe4499046abfb0fec1fe8f20abf742c44a555f9927e1bcc9ad53919ab64e446ae55f78ce217ec8ad5511aa2224faafad0e7238557ce12b837f21c957c69679246a26b031c1229134a81f252c22f940eabdf252c39588cd120a3ba2921d24321ae4914a83d11918d13ab649d893f128a3ab427888672a0d568ead1894aabdb11548e952cfa4824912af4c69f0d423c7aaf5c81d27b156165e59585179938f61188e3d0465574e8328f6aabb35764ae9856b1291574eae987c91291574e20584072bb2531c11890e72ba624f4af59375127e18ac98d95e9129e4b944a091c31f1e10141ff894d08624b3c4a293d32bda40bc8e98fe125ce21744a455eda7a6253c4a4884710ba57149738463121e474aaf5d5d9127615844a455e992422522af3c93b10ce150c8a155e5813e3c8296ec93d20ca4b72af1c1372345) (ReplayFast.packedGroup 6 0x354c291923b200e4ff49529650ab132ed47df95892d7a31a47e1567d919a25244ff884520722b8c49d8b57285a47f45f0872b26363ee49198fab127a5a0c5da92a92cfa24f481c893b2d062ed45718b57285a47f45f0931b255259541349207127e56b4b2295a12c265622b3ed0e72caa09a463490c72542481c49f95ad2c8a2ebcad08bab242e2f0cb0991091f7a31ccb2794cb191e48744668949123224744229039127624846ca8cfb0e5644546b5824328b256040b781732a9a548c6699279200e251464092970a46159c2a08cbd24a2544c7c9967b2da623fc77688052cfa3fca7e1cc752d8559469da8d62acfb182436591c6ab132f845ab8fb9246650b48fe92072b5a2ebc5e1903915c659145d591092c9e53347d59217243224ec56689491242365467d88cd222a35ac49e824328b256040b781732a9a334c93c9297197a4a545d08fbf2d7a31d4647921d2a46251464091192da5548e4a492af2b6e159c97d56bdaad24d1c9e596bd15f22bdc866811d1e663a82ae4c8772b9159b612481692cd953cea79893ea4ab3ed49035267991a4f8e65195aea993334c92356dda63625346b584912dba53249f183c91a9a356c1cd8d39129224a41d683ab20da27044ff8b57285a47f449e824917c224846358fb924663eacb3b8f0323b608dcac08b69240e56b45d792171f7a499c8738949128a2174977925517c231ac88a93b312822ed45e193292c9e532c49f8f2719f62524669952328725624b098bd5177e2ea4423967d293e2e82933d03912754f8ea6496dd09224f8c81c893aab13377c6ca95892c56499c65e53bd82d24ef29f1c93d129224a412492c9127e031c4a2885d13fe2474490931b046e4a3487392ef0492484c0b992c9127e031c94693c3046e252442e9255108e3da42c185690ace4a5c7c990072cfa205c40d8fdd2a9a539433d93e2ac1f116c1bf94aaa85b3ed4b38d03915c55b4e6468ca32b56489cb6954c9929a2524494893d2dba248424894c92bda59c481c893aace310b421b96710492250c02980c7280a3fb49e1825f285a446c7fb8373010e038ab6ec94912522f844908d9513fe33ec6359115263625346b5849116ae3ee49198fab127a2b3481c88471f6e24ec57191fd2dba2d5c5668fb723fa40e4571893b1292211c4948be1124236544ff8cfb18d6250c88a931b129a35ac2488fb924663eac49e843b2232532449f8b69240e56b4b228baf1756485c5e291092436593ca65921f2c1e59446359039128644644a48929127624f4ad282431f865604a2c4fc39292517c88b893f293e14b44828b571f7248cc5668fb723fa2da490395ad175e40e4571964517562f148848fab242e486c4948be12c9e532c90f8d4d1276211c4908d95123233ec88a893d048651640b7929719a632f49c08fc321161c8ca10922728c659f42b4885d1902323465195af19be33cca578f4b223e4fcc6778cdb198e58f46448c732c26515480a8d391eee4ec49da86ed1d2d59464a08bb708ee5a0c7f2951f23a6531cb0989b91ed231cc65e8c812192422cad78c892452334cb28560f9286446490f8d4d087624fc4a48929207224ecad2884717c224846ca89ff19f631ac88a931b1ad6595c121961328b231ccac0816f21924a5cad58cd3197a489cad78cdf19e652bc7a5911f27e633bc66d8cc72c7a322464082fb24aa3da4b0794c30ad2159c69c92a92d063c7c803958921ce2504305954d1aba4cfc82c967f2bfd5b764a28c7f24aa21747b494c30ad2159cb418f1f12822ed479496d70486481ca2c9035046e3d9cad68173127e439c5d7949f2c8a4bbc90b8bc31742595c7de93291f7e54ecb0994cb18e632348648c89243a56acb6e89c107360f246a68d391ab658ac9338cbd19a65622b6ec949125221745f089211b2a33ec88a929719a6548c65e9227287256bcab48cdf248233ccad894af198e3d2c66d8cef27e6447ab6dc463012607caaf6c4712bd95b6649d84f10df64d7ab6bcb692caa5b560b49690ada73224ad79651ac7a337cb2856d1a95e33bc9fd93f3223d40068008948ad9f34e492656cd98d25b0a800c85d20015b2e9d481eead93017c8ba565797422ea47dd9656ad8f338467956c596fa07545bf56c3a1ba58f4ad8910719024902b5dcba123f255a48b693f8aa9f2114aa7963993b646d2aa8d55104364eaab1bc94104e63f62a10ce8b1d0a5082acecbcb179a4344ace54e39f924042b07c943084a583ca7156c192960e6cb0156bd96ae24f4ab493f9264258feb1f8b7caa7f54fc6af53f182de4fc2a0dcd5b28363572a71c13f08be515cad4522596fa57045bf54c9929224846ca894d073634e41e48d5b07560eb41e983d524f235345ab8fb908762da45b9893f222a53246b58943223231ac5f092331f5624f467d8491207224ec57195a52aca52449128fb5176a4aa4903825f2b5a2ebc5e193292c9e532ca718c6b17c22d5c7dc92331f56253421d8b6916e640e45718fb5240e56b45d792171f7a250c88c893d07aa24ec91283ab1b2a12441d69565176a2f0c994964f2996487ca4892a904be56949318cfb073634e44a583c91ab60f4c93c8d4d127e10b421b9115299235acb5e954d08565b0402996372c7232041bb8c8d197a328c84595af2452523c91a93fd1ac6354ca1394af19e6334c66f56c198d6)) (q (ReplayFast.packedGroup 6 0xd6aba4d06d25515d1e78e8ff723274fb48c95423928e508c8cf570da41e24fc5b58b732e195d165d493e5178a4ca2710c52d108e169a713ce271c42467aacacf452b295a6e2b0969aacd33edc9078b732c962eac8fa966920a95d0e26d88d90c995d064a7845f07364512800d00112915af642896bca3571ec48d553f9976e4fe2b8bc08728214d262949732a4e3251c3ea9270a32f377c7e5808b232d59564309654a8132df45bf9409127a44b449f93492e2d4e5e49e8251272d5cfe0f59212a3ff2524425856b0fbe41ba8b6c94f091e4a628fdc245276541567db920f16e6592c90390552cae2e848fc91fb22da47fab9ec41d27395cee49d88611d0324ec7f084771282150ca055135a7ce44d2aa9d5531d023c7ab67d34b2d9e3582b9cc4d927a95cde97c87bb1ee95cd69ab82b322cd5cce42884db0b415cc609e83eb23054b5629192d4a82304fca08572f89b64272b96d59d062e4342b95cf4723694d5e19293569c6b38d48d250018f924002b94cef925895c4e8739712ac7704f4b1d572790c2502aaa8d08b244d52162919484abe7121caf95711861a0c4cb88540b9e0a40c2868cbcb179a4344750821f063a502ab88d7112aa1444603491109e9b48c484956ffadfe3a7ab7bc9490f922184b7b561d92522522953d2a7128543ae8758f1e9ce358f4738961d1e9a3a84ab457258f9223fc40d9590ae474cfcae793b4ae4311dc8e9571f908e5712b8ec67522b54a7e94f8942ae0f206cb835293928621449498942ae37150c4a0547da8fa4572b8cce451e39416e42884db20b55c5e0e28f20ae0f205c7ee84d92e0d5c560e18958ac434fccb108ceea1d7250c3af90eaac63486cb18534b929a3534831934aac7341147ee9638ade70614b795305a60a250ab89cf510cbe3dc2b88c22504423c82b87c3a72bd95c368678f9d2c955c2e08a919aae1355dc7b45707a07a4272a45d48b1ab55c16239847120995c06b80894aae071b448e357018bf6452c770ced51dc2471ab7fc94314061f547a9909521d55bf687f806922795bee1a7834722895be64a0847702a243529f4c94108ee4fa2b7bc845212a4632a29cba928a6584a877c41d21dd57ce20d95f2a19f47f4b2590cf2b595bd637a8f5ea9a3123c06394d0a9ff24ec08794feade705f478e54d1830209a4a6856f197aa54eaac1c6d12a16560ab46d68d12955aa657c8af7023a51e4b54960aaddf55a4b7796e8a4cf532c93356efa1a2582ab70cfb72dc15bb67118f20a14f280485356eb994656aab06cacd12762b84b0693c12dd144fea63913eadd355a488b96baadcb2b8c7e0d6bb1f825b92b73d10718d55b9688b9568adc71cacad156e1a3fa592aa58d4b122a55b7e3958788abff033c954567fa6423a5e9e5963e9eef250c395885112862334462915309a2401aafdd2792bf5518ea8c8f2f1ccd57ee1cd95fa9fe7117c8a256558a862042997d519265e51ca7e1c94519024464b2d4fb18a523ec2b28cfdd0d0a43e2952c921129151a612192129e333c64a34544d9292031ca26564592762b8cb22523b883204fc23583c6ab1355a4884d4392d633cb475052b5928a24fc95a84e92d6158ae40889fb101d4ee642393b8ad7f530c06392acac17582c57c508389e2420aaf5c52b2bd53a7e98e8e9f208d56ee74395baa7eb33bc9fa566d818e59b298ad34721995b76a668c8cabb35764b6e566bacd6399a971c9451fd24b8c2749314a0532784814552382e23a72b45c5292d1559165da894117422da45ab8acd1f6e481cb22893ea0672be48198af6ad7b14a440e8800ac8b59147df96bc9ce332044a28c752d86322463491192c795ac675291c4a89b530ca2650c78bee3ba2aa1c1751e9e2614b4853b98ac24ee2a26d44d23193f1e81788f522893cee79d8fc6adbb5b744948948a7e33b7c8a5562fa8aa584ab3ec67b0cfa256ab6ed6dd129a124449e967d1282252449089ff2c5e252442284770e56233498d968329860344067906f2cf6498c4a291f323a2474c21d902f137224fc9bf92511006148c740824327e23d04ab9954d1c9a401c2689543218e5ac43c4562fa07224eab58d0ff062a4042989c52b2daf14ec8db542d93824512b3ed6dd129a12444a4892113fe59f449e824916ae50b48fe8949108a33ec5f0872b119a4c6c6b58fb924663eacb6b92072b5a2ebc90b93131276031c9d995312d6224f4124960f119a1cac4a488452c5e4c6c96480c72a6224fc11b93c32b0205cc738825f2a9a49e4af692972a4610b488d93ab280a0e041b980e32d7e466aa91d52312895ac69e18bb52b0205cc634915325422f0caa68fbd2652353493c964f252e532c93c8d95108a1cac88a92950b0a167c2cc859117424944a8996b1175240bc4449439267e2efc8a28d3917aa584cb15531392922334b4e94c30ade15b47b0900726255afe7a396beacfb2524422931b207224ecb3e94c701a2033c8379263128a10ec49f8b6916ae3ee4919942d23fa481cad68baf20722b8cb228bab178a44247d5921717c2593c90c8949108a41bc64088cd13fe24ec56689211b2a33ec88a8d6b127a090ca2c958102de553494b8d4d19a632f494a8ba12cae584ca668c8d243a4e9c84595af244e337c67994af1e96447c9f98cef19b6331cac48d950e5611dc80a91d31a7240bca139043263a) (q (ReplayFast.packedGroup 6 0x56664948948aef75dec9b89599128538ce7198e3722e160163ed87df253138c67188940afe35fc449f5803925225228d4c949109641babe8d7d112793a6e74d91a8b00324ec37a97278a865c9abffc54310c23be2bfec92912915fee49f97f980d224fc0a697f188763dc2accd5992fe15fde4a784771ce55e56bca893cafeb0704347893cafe7418419d57c7861a5f1abf8d3712ef64652bc1c9470126118cbc157ef91c2231caa657ed928a3204a8c9220ad03339ca3d9133067e3cc4b4057eb9276171c42d9142afd343fc98d86631ee15f9e300864ca5474a8c49d4e15a4c63854b7c57e5aed233a2bf1d33b20a94f7e09f8e0c9f3324f421289bf2a523e62727ce4f1c0a3c72898c93d027e44c2aaed55d221a4f7a7ffc8511ffd52b6a56893eafc3236430093b6afbf4a9c79155559292547442589472aaa488abeed09922855f6e8068f6aafb3105c9cd57d7a8f24d04b0b9408afab071c4ac4e1ba98a386c8e957d3882e10d42085781927e06fcbc057d189b6455abe7d4c51216474abe6c7cd0fa25abaa25c05128955f2e22f94189f471dbc7d15787874e5e1aabdc943083a0b34abd57c993ee44828b7d2bf22dd5f1e1509162af8b04dc22f9456a4b7496c49e5543891e550abe1cdf31bea25141668fc9056610c4a7d536182f20b4c9b057c1a01a04fc81652cb92960e6c9659180a0b7416c4a15733a5221b9c29689e32e654dbe49e84db26dd564e49e959325ad58a62fc9628a6274b147ee93131e4559769198f571f72483c5b4965d16a9464e066804923255efe4a78475129e12348e957bd9276150c43086f50ae2450aaded3412b7a5022bddc6310c563d14a9a893e9e7b093479e508f884a4dc4847893caf733c7c39b91bcaf6f24fc4749510a5af24f4315935325ad5ed68998f2d25a151f649e894b0c02233cbd490e928f95ece87386f304695ec67ee87350f925d92bc3c41d2f0d5ebea62890b1ce55eb679192c50da25b6abc3c2cd27353b6e0498edaa04b4094bc352f991be239497c4f55883a3f6c7aa57ab9ea24412a58c943108a52c2bd4c94b0c02233c7805169a1ce1bec8b453fda8ba3d82848d3ed21215dcebcc93cea45b331c670922d291e48d4bb993fcae3724ec87382612e3644f29afc2312a6a439c9af8940a9934fcca648cf09d23150c74853efa3f6267c9f755c98eca5722a16c94f285a3e42bd3c0d915995e1e4a58f211d7e5e1abd2c85109b62364b6f56e3a5125b8abd1d56712854d36128934c9eab05ac9bc55c79f6e571a9d7d3af1eaa24f2bd0c94b256e26b4b9856afad5e253aa62d4c512995e7e7fe9321128147b622f91ec9f633a347428e8b1f615e7649d856110c241e27abcf5716fa48cc7dc8b5716aa26845bf54e9928e207c1b5570d928e1f4419c5669a98e0352b7fd6ff128d5c1eb83893caebf5d7c4a25639ac72251a984ce7f2611464e6f191929f4f3e9cb3452a7a54e24f2738ce7112895c8eb918946ad2f5a5c4a7577d9d065df28e6c39b12994846908893caadf23a4ab751aba356250ab4dd69b1291474635194b2ae635cc44a5570fae1e253ab7ad6f5127557ee1d395faa1df0b34877560f84ae583a959c7cf256557b6af6894ead175a2c4a355ebabd6251aa10ce8d28415646ac889469ce7253c73991d0a8cb51944a051e7866a479a979c0c325e540a64a0902923995c96b928946ab071b4cac1554b9bc2552aa70ce7d29c14b469688ce6aedb5db4b8650cfa19e53a28d3d1a712895e6e6f78deb28115e666fa8df1281147167a881ad238942de31590b6a4b7014c92d55b3929634ecad9554faa9e251a71cd1811c7245c2717ce4f1c0e38ba87dc94b027e109487d4fc7a5120a6c4a38fc720855b36b668942af2f445465f9246af2b1b8cbbb5783af06251abaec3612eb95e4e7989132af2317ec7b5578f91fe240c4ad55c7ab8e58d2bc6c945201e25d48a756a1a8ea5a82bc5d4750dc608dabc4d00d0bee07d283dc94b08d6252c14f907aa0a324ec8288539215545f64a6917d132e45eabbec93d21d2234cbbe5787854a462291dc3991e423afc152923aa5a333a4a3d92d0af0b24ec84c8f230a7244ea71cce0d1c71497e4a382a724bd5e0e14d91beaf0301847f55401927a1b9ca00577f927a5df62f993b6a613181c984577b919e233449e805312855d3e4a2843b00d25d3c8a6570dae1a53a2bbcc93d0dc6189c9e95777927a189c7784f8b9f1625028f3c08923cd5dd67e497110122589abb9cd631aa6509ca579771ad4633d2bb7c94523e6424c4ba900ea6db23749b6576dac9644b4a74563596d224fc49e8b55225a58d2a6dc24508c6536a76dc463280d3b7e76f8edb1ed55dae248892122893d364088f4d101d5da6412882b12b5484637395dcaa2f39f473c8e7b2a2e25227f0cfe11216474298acfc1262a55a2900d2012496484488a8cbea3630a5c8d8576792963c841518ff4acd359a4b09576590ba426abb1d3cb28115d8667893f2aebf53ec80e805f00c63c841578f1caebb0d9c826575b9d724d4abacd4171d955d5e4a294172eab3c847e482b329f55d4e7a39406aea30944a6d52f3813a4bcaa75d4eb129546ce89491b2a0f7252c09f907aae9f26cc8b34f7592861cac842c943119a421285dc9430eaa42eab9bd7370f723dd2ba6d27929263ba2ba5c0911c46) (ReplayFast.packedGroup 6 0x44ccb4095672bb954f61a0834919ce32fcb694f4d88e653144a28431091e19d4338973b2f86484c11f94a927560dbc1c08f4d1d96383ca9e4e9d9d3a356c4a68e03129e118c4a4885d0ece23a41d68cfb30162b34a6384911232247473997f7300a53144a0967b23524ab492988471086250c6359469129a25247018de5129e118c42e94c7075a1244c02967b108e32fc8d48c6b12865fdc4a08e73298a5dac48e89191d3a356c4748cd31bd233ecc058acd1f6e3534b2e8fab1b2a2f84a2e817b030e38ac117863b127a2d54b1a8d6b287a433c5d595a1175e561c90b9631054e4dec8c15631929634e4aca9631200e339ca2f834103dd51a6a34893d287a18acb848137054e0f1c8c19371082e5be48475709997e25344a78473298e250495684912426091c1d695ed047e51cc5f0965d1f563edca348b55219e2ebc90b8fbd176a2f0c994964f2996487c845893d0c5650f4896947528065314c02891d123221743b388e919a635346ca894b1a72577c9e997b5244e523c91a9709117a595ca3a894b2bbe24f4467862b298a40340f491e520ca3c3c9448eff23424d4c70792b0acaf47848d18b692c6a0f641ed96572c2631cc86495af19be33cca5794271aa6358c9068f3b2416438c6af8d511a7e4fcc6778cdb198e58f464490dd18fe4eac166939b2e0a104c1c0960b06163f0407c8ae2ae132d54867893d0c5625044748cd3129e0eb4b2e8d9517c235ac85b9709200e58d42a091e12c563be48f293531052419274ec94d1c0637944a78463129221744748cd3075a37a467d980b159a3edca638d4d2cba3eac6ca8be10922246448e976b1ce65fdcc0294c512822ed4b3d91a9255a211c4218c6b197e3a74a2e817b030e38ac117863b127a2d54b1a8d6b287a433c5d595a1175e561cb0992172c9e486ca668c732ba60fac1f6937b1a764d8c67397b50682182433896292a4d574e6b5893d1282252c69c9595119e401ca2f81ef0682339cb848d5d110e22acae94e9d87a253144a7849119a60eb4b2e8fab1b2a2f84a0192132bc6468c74e9475129634e4806973f03ba24f45aa95df17422f2c31588cf219e5ed45d68ba92e8a48548f28bbf20ca2f544558d5d2c6235ac45e8f0f22ba3bfc78892b126a54dee49e943d10ba23a4aca88cf2df3223c8038f6b0a8219d433986710cee58ac77c904f1e454ac695888109c0725344a4894f08c6380c06880cf1f96498cbb54e0392762184c058acd1f6e483c57093c11e925db44a78463298e253467d9039197e124448c891d13fe50b43ef8fcb2d36380c7028dff1bf2494c42596f9109631ac4a19253129e118c4a6942d19a61f7c49d88612cba2b347db920f15c24f047a4976d175e35347d58d9517c21bec95685431ebe3c149bd894519025e7482991192d0250cc4258943255a251488c893b0df621842a1905326f631ac4a78463129a50b43ef93c101224f2cb31839b29065ebcbf45663a55a320449d854310c21bec7828f5f129e2534a168cd30fbe59745668fb7241e2b847a4976d175e3eac6ca8be1129634e49da96632fee39ccbd7973b21265c0cb1395dea86750cc79894d32e763c8c7398efb073635744a58d392cc550ce49d85c9255a32044a286fb26f6150c782894319a64f045708fc922c649cca1982a1129634e49b88f21276a45d4a468943223231ac7db920f1e925db49a395df2af649846b595c72c655236791940b272a3bec484938311c25232b7cc9412fee49e41d3839b2df2252c8d3894f2cba3eac5d7921717c231ac7de93e52c9e532c5db951f2c2631cc647921d129a2504bfb839b1a72252c1d38d6b24f211dc4a18463285a334c49d88611b2a4464b598e8709ca56ec93b90e72f6a5a44b69893d1902233cab751a7928a4dac47484f10e6a42dc8d3893d04865a449de90e720a218d475656b39286446463593e52c9e532c5db951f2c2631cc647921d12763534b4096b32da6356c6ae933f190222b42789784afd30da4b2a5663959a3edc9078ae11e925db46a6894d24f20e9cb318d6b2c655a06b408942acc72b8456696632b8e198c85b56f992820e6c4a583a724f22b845669663275e571c31588cf16aa054413081692df2553484697e90cc244f2b81c93b0df63c14b819030b017253c231894d019a032c9318949301625344a784912e41602e7e5976aae430334065894f1e522524a619263018e5fdc739980512825314b9094551c56536ab81c6092e05515649d86fb298a11dca2a50939276150c849577b919a5deaa7bc60929ed424e23b94c5127621847af84eb0df64414a4f9092ae43530c4a080c71302510449d973b21ce150cbff8e871d161824bd691c6a8ab21842a18f5f220a13ac849c60928925ceab2dc94518fe441cb2d57099f562ebc5d595a1242e561cb1856f790ba4b9a8a0c94929864504b7b80c72522211cb849344adef24ec95696f7268941de4a2843120ee424ca7d90ff1ebf24ec37d8f5eae7724ec37d973aacaf2eac4a783a7091e595ca2a951f2e422edc90982391276439c2788ee50d663c62c04c94929861f2495757219756253cb2b945503da5c82a51c9431096136caf092a729455e265be8b7f0d061a244ad54d5a01a5354bc455bdaa4a56f2c03d2cd2c795f8e5b5893f127a2d5cbf15171908659eac02c7c9300a251a71bd12d1279)))) (q (q (ReplayFast.packedGroup 6 0x3f0e7e1946f2c795a068aa8e9ea483530c2b58230a2df3c7c2f9916ea26b123c89a55b1ac7a56c4ac69240a9570dfc12c94aa9e7f0e0c21b8f3eaf075e0c4a34f6daad23a56bcd95252c35497e4a3837724bd451e49f80690876451a9c2d3851d2a44ea7f8c94d056a3fc285ec93b10c23d7ab02c94b1bce0a74b02517190b245c2bfcc93f04d25fe411856fb929e14ec8279559298a24247f1909b0fbe1f247c88463128d45464a188d922a1527647b942c9f6748cc7ab8fb9241e2da47d98b54afa70b340c097d2a3d347a478e5385a70a16a2a88d51113d65272a2ad4750dc208da8f7c0cf23dd54f62498f3aabeb2be457b94790bae4b32bc3c6d1042a25028ecc93d119e3daa7a6c94310a252eab82c92912914ec61d397f6adc7454c20c96e2ada332044a2921d2442541ca65577185463c82bc1c3772f055a5eb4b894aa74f0134071546982d24022a84c10f2a114a1e37d9286a2cf50bc07152d382ea08cab77c48f23d54a1e2788865250d59e64a287672cf145e649f8b69225a58d28a0c6e70dc62e845f0911fae8a593a824c8cd0e424122badd75b213959961219664aa6b4fb4a9a50058f921f7c4a384631f22270c80256e3873e5b8a719c93d027238cc0fa55c7ab8e3efabfcc93f2ff25242ae0ce8f1d1657040e0893eaf275e4c96853d5927a133c9ea57e5afca339a8bec94d05660fa48be552f84961224214952ea4cb251c19a9264a4eb0eb493a521f88be0e6c8e9521da43a487cac68c8ca40f3edc903527f928a24fc27886fb10ca1d9c943927eae77150c43385beaf9324a44a453ffa5124ffa971c9450eae4b8a8a3c93f02a2451a8d5d1ab0f62135cbe455a1a89246a2b3cc9452cf223a477b946aa9cf3ed4a73563596e6592aa42c8470ace52128f0c25b04ca2562b69c1db20ef19e449e5329848a08daa56cf51295952ee4a184db2975528e4a1875d127a250c46994a29d23217439b880aafb30b34bec538d91d250f480390b69cfb39f449d86fb271a218474854038e661c748de576d908e3da2ab3c6fb0a86441274ecbc317b1380e45288a912b5602ea63894d129e602c4a48cfb1c060eb474e849113fe6014ab3894d129e380c1d684912fee2ed44a095ed08c62524c028e7313fe246474e8c81128a334cc058acd1f6e531cb2e8fab1b2a2f8488c976d28ea08bc121940316aa433c5d7921717864ca4b279219244241dc6b596d323460f448f095df12960a9c8c151e19d3a251488c8c81129e59747d5980b159a3edcbb6824316aa433c5d79217129a380c1d684912fee25045da8bc326522f84b27921924423654a63846319a6252448c89ff300a08bca018e732bda41dc6b596d323c258d4ad09613299a323465195ab23460f6c1ec83d116d224f4315824708e608fc9d594752ed63ca467d97b52e76489ca7d911f19e6337cb5b9141268a19e4b975141a25a2f84ad796b7197e4d14986951d22820b8c5718ba122f23efcb77511f928a4eaca7d8d5b1a9a52bc7a5911f25a64fcca138cef1a72336c15383c705be107c17194b9268a0e046639167197e039c1a193dcaacf250c425922312762b8c4c2956702de5a42ab3c943109631a44a6894f075a1244bfb8bb51282118cc028e732ed627fc6408cd3159a3edcb2e8fab1b2a2f8449e8b55225a18ac46984db219e559ca519369175e2e84a3a92172e8a51a490981ef1f7a593c8f0818706820d24a658b692c6a35ac6738cbf191a56847df921d2c264c5484593a7261a489cad78cc719be336cbb896d0ae5f234cb9756d3927a18aca3a8c8119f625246a6900d026e07740f58ff9129634e45e58ba118d6577c8f28ba929965ed43398bbf191a2f5465196132b564d1463992272d6e5b4ca478cdf197e33cc42394af231a509c9d892d2a0ef090c49e862b048e2514239823f27560eb4a019475300a0b3421884112fb241dc209970512960acc1ed95df23465cec0ee81e923ca0e047a68ecb211a045c1af91d8aedb25344a78e03075a1244bfb8941129260147398e9d128a531ca3491e12eda35ac0c39787118622e4a2c8239127a57d4b9d576d9d3a251488c894d129e380c1d684912fee2ed44a08e7308e637942318de112926014bb589ff123a24646408cd31bd23ca4c058acd1f6e483ca63965d1f5636545f091e116d22dccbb68baf242e2f0c994964f24324884a9e8945223232044a7965d1f562b347db920f16d22dccbb68baf242e2534bfb8941176a2f0c9948be12c9e48649108e7308e657b44a4980519f6118c6ca945f28aa484ca2e863b127a2d54b1a912d0dce5684b0994cd191a328cad596fb127a1b9c6738ce9067e0cf4415882520ca42f430085f92f425ed285ed0bd1ff23db44d99680adf7559c9138c6b268a31ccb5b96d319be32fc67996fb068a54744238e21295e2b8c9478f4b223e133c9f98f1f19de336c66496611f822bdc090811f0bba526c46786012bbe24143918f6b2ca23f12a9ecba103de07d4a9e816f2d22516471f91df2cd23e6c13d553d959a3edc9078b6916e65db45da894119f6252449e8b552c6a44b4ad08fbf2c265334a9e8c7318ea31acb0695691096488c57193151f823a24aee5469a01a38ac09b813328b2252c49e973b0c56233c3388f6aabbb59d4b0d5567927a1b9c4258ff909b61ab42d14f6d9ed64dc47b656819286) (ReplayFast.packedGroup 6 0x42a2b00d4af1b2a58027aac3a71ea9615e7458e852265615646688452dbd6136c268bbea8573654a155515a4f221d473951c1a3824dc4a8a580d927a2d549a0980cb0a73f0463a5689ad12609aad0d5a1129156c6ad88cc6a1272dcc849585191ae4272c27c929129160a65db9829128161368fe8f9d2c49612ec2591172de1612eb128f0eb09332fc9f158478e3e58e2c19d63d2d6d493e4a2963d261a493cc19568f929e1174b475845a6e2558ac1bd837226546fe4a38377011246fac21d6dd2b5d61069a090ccb07f31cc89e57d7ac4a5f5c8fe583da8063c8abeacce719d25e4c1b383612fa960a6b129828b0775894b445839a1ba56c2c1bc68d2fc960d67989518b06743347e055f1abe2492a89ed657227948b665f922ca18f431c49e5831a232499a863c6012c653d4e4a589050faa3d4c80390c6ae871804ba154eb874a53aa8dfc947054e11748df5397ab322f82941c93d1e3a4a0c9cb57739f7e55a46358943259e5dcc86b511d81b6037c88e518592963afc8c2551f96d224fc94a92032a3d60be4a08bb71ffa47daa46d48d1a7d60b6c0e906eab5f4f8c9d295aeb0573ff4a295829977e609e7fe9540b04b2e8493052d989b24b62987c85d261d608e239847112b1608615382f4b03f3f0cb665739927a236477893532e723c8a9bbc09326ed60763ef8948b03706fc0309174b0333ad45d09744afbf24f47a697dea11f31cc8475817927a234caeb55f98c4e57e2c0ad78b21ce4d6aafad207248a55a463f8945259e57d486b537983024de2801c9431d72400aa38cc7521b93a6e74d8944a2ff25348bf89c122f5428e929918caf8f5f1c4a15323818e4c8aa4ed02f29393e2e11d899f046d57964a095e51f1554866ad88ab1ab9399e7339521128644644a25519aa32428ca385813add65634ad558119f6e45e45ab580fa25a603692a9244a52b2da494a5721ab7a491289ed3e32b5e5636ac68c88a7bf24f412193dea0a305d4121823ca4ef250c84a8fff1e3d5ace4259222aa3f58949cc91fca34f123c1cf8410aae34034300894b08ba55c2b19c93d11b25f428c2c94b07324612bd1c4df2f453ede7db964b2b5a4bfc9035089a1125d9a74dc85d1d354986b4495412c264d1e7fe91a0a91b4fccbda8cee9df73ee49fc920f16aa2b84566825128d15c0e49d8ae12782480a849d64b1f3a3ed2b31d2451f3a3efaa19d02f2b21594640d967d2ca1444688896fcac53593cb6855599fba55629b1d77d27c9574e4a7848f2fed582e9d594faa6df1b9c9b750c9a40e49128d6c72b108a46b28d0cbb5248944864a184db1096448277fd181135a460a787c941176e3ff488fcbbf2de13ed67da964b2b5a4bfc92a5295a7f22dccad6917916ae4952853d0a7128d5b8649e8b55225a5b82a37d1fd2c4a2d5c896946f16a9429e3958905214e4a527d6cfad223d4e9e7dd977d242e3ad49d34f49a7f23d22ad7cca52b5d5ade65296b6ab573294ad5521d99465adaa66d4cd2439595ea668c8ea997532c90e508fa996323aa9dcbd72a75584e5eb9612adf32f0c5ed4f579eae2eb2b84cf57175d3eae7ab8faaa46748cc5d6577da4662eba7ddd2331f554ebe9d78fba9f7f4ebc7df51fda75e2eaa7dbcfb723f9483e7db920e9f6b3ed48fe4fc79c8a391c7e356699d1659a2a01d4031e3d49fe2b0927ea3d351748f4516fabd245ba802d005129d5ee6abb97b8a50f15849435171a2e22522a88d511127d4c2648c8948a9ab17dca6a576daeda2522748c7d91d21487e90f894e9fff3ffc4a157b19d1e5ec2b8dc2692e35464e16791929d073a0c9844e719ce24d1283ad075127546de29d91b6a09341244a156059bc65812a97c3752a5d39fe73f977ca5671a84959537b90321ccc84d563189b21de43bb96389f373f4c8225669a6a617e43264e5792422522ac2cb732b0a592aa35c94511d251aa88fd217223d4b4e12492d2acbb1abc8164fb39f662f84b2e8baf1e1a593c8fd8eb4a74f593c786511fa23e3c32858c8e92161478e3b591e2a7f33ed490751e389da478a994d3291291433e4a08bb71ffa3a72994c92926513ad64a08bb5222e3a72aaec10f011e038aac2d5852f365494aae5329a6523ee49198be11f7a597475a90cf12923ed4570892b23f54ca699489291291477684685c92f3959767d58baf242d4ca6994920f24663eac5aa824916ae2f847de8eb5242e2ebc8bc93bd12562522994d3291f6a2b84b2e892912915976b2e91dc9d673f5407151dd97c23ef40638eb504c64772994cfb515c2031c5aa816916d23d5c994892912914ca65f08fbd1d6a098c994892b12913ad65da89411f56485490b911717422eb2a80c4752a0156ce1218232add347e4b7452f19a7648a4a4792f12b653fa64a191210f623fa4813880f1d6a3acc2d051979bca465aa95d1892a56525a75bd51b23693a6e74d8eb6a827024c2319412a81f0e94a0756e9add24fe2a21c943054e510aba8d75104a204e47908fd5274d4436a3c9675221a433271cce391cae4692a7fc93b018e098ca7f51df929e3f2c94c4f358dca3cd27e2d12500a6455a9d8d3b1129d526e2a188611015514609e903728a146e606393749d373a6c8dc51b78a561b1440e91b6aacf559c4a04eb989b63ae2710cd5b1aba22b4a0f8b7d16fe5e6cade9391127a1a1ca37d33b127d)) (q (ReplayFast.packedGroup 6 0x2da449f8be12c9e124477a893d16aa33ec896920724c2596aa4ec94f0922473480a894cacff2ed45df89412a8259fc9304ef5929e11acad9952902e605bca499296b023483cc0854d5822a24eac56d8ad129e24844a45729927a1b9cb974f539f863d4ac4ccb7d16fe5224a0481c93131622e6b5988ab10744f4b0056fda1ce5bf279ec4571e7953b643094ecac43617cb105009818e4022b4ec7c92d39596eb2d894c9f3b3e747db58ab9ad63b127ebd89b281556166b190e2a6c72edc9b195851d395a5622e9694a9af3594a6b589388ba0e8cbb558ad892262b2c4dc6ef0dfe256ac56d8ad2072626ab80c7ed2e0143664a5887721b162b6c5698931fae25041308ff1315641b412291da9faf25244a38fd7303a626cc49833506664fb4a20854304d2439c430856131065a6a7ebc9471292253449084632859623e871988eb11b52bcc46553fa7225e4ca9f58af9a724cd283ad48b2a423df44ad86ef20e9535ea6b988ea573250c3ab92b8a39315848d4588fa41a623aa27cd4d2472253483f923d1a72513c79d58adb15a40e4c4d588daaf2331c6b18cdb241a3e2479d8d3f311962763e4895b21f22424b2a4e839d063c8ac4acd4d129a334cc2192f7295e3d2c6638cdb3129385624889212fed62b6c4998ad128209844a68949128e124449094412fee05fc70a824523b562b6248894d3136150c4a289490ece251cc5688673126627449e816904923d8411c94c3019a032c8e490e7315e498c4a58f052f5e24847488e732bd23f5cb9486c9258a1f743ef944929aa1cd477a9007293a20347e78f011042232c97c51c9b136150c1cd97af1d22219cc4994c3019a472479498ab21ce62bc78295e928925ca28e4c39b08ba3f2cbb5589db13a47240668949129a251c065989b0a86251493197af1d221a8434f90b4b13b251c4a698932392033406592632f5e2524490989d2986626c2a198ad128a219cc59981d1f963b4c87398aab167251c4a689491242472406680cb24c64a628e4d89327895ca6b9491c8aebb339cbae8ce8b1630e9cbd758af90ce15bc276971ab15b1244c56553988663f6ca9c58adb12609a40638fecb15705eca2058a988ba629e7e5942cb14b331ca57989f99b6627ac51d3ed288142be90e90af2b196286b759813215f441c8575895a0fe3e2469c955f20c66252c44d23d1f126222c4fcf891cf9513e831944eab7f358c66d920d1f1256fca9e589da4c65fda83fccd31a9a336c73d94af2af248e4a46907eb13725244959893127609a40638fecb1330d741b18958b12f234c96b5895a46a622ac44d55f311152366a6894d1ac635946ad8d5d267e35441fa948c9cfb34ec73e50899296109484455bfab7e482ac46d34b3119624e4948948ae2b34ec9159247291e5d8473e4f9d9f3a58d2bead7d51e5a5c52c48d2f7211652bc914957927f6509cc45507fa47a41fac47d20b1e753d267da8f9d1e916236871920a9cfb34fc73e5601a44e4bdca479600b11748f4c44cd6320ff41fc79d544fa89e482a83fcec5241539f669d894b1cfa4d3c762920b1e7641fcc43d239284e418c6a5564b9a7e39f291bcc7f128a4884b7394caae2b339c67492d106ce0d84b8a55ad96e656b2926d24d1ac13ea67d48d54a84f509c91b4e7da84e355273dcce119e948ae66f922aa42b337c67a4fbb9f7648527d5cfab2429485e7dd9216a2bf3eac90b523d9b2a48f2906cd952419482e6ca920aa0cf419c8af54519bda5142b28c8172ca159a67479668b1031d8cc4051aba356250abebcfb52fad61563ae9854ae871b9cba15377a6ee251a802c7db200939e673c8e7b1cf95f661cc97d8a3eb47f48fa587b891661eaafcd5f9127d503ea07894a9dff3bfc4a553afa3fa4ebabd8ce892f61464e6ef9192b087610cc3751fd9f6e47f2b97d72f12794276a858fa6a383470484e56d7a09e5b5a81ecce719d244cc415903c9e933d24b255885a11648a2c41c5972285601ec038cc69fe325341d58ff0b0431094c105837a2661a2cc1b4f53928631a47a9588190ba1cdc3d4587f88e609d479f541da9165484a0e9436b0fb51249638f1eac6f25040a89636a5e325349318ff11e3948b694497b8b0b715044055773a6825dcab7ac93b0ae25bd2a75d4eb12954fce27385c32e75447e4a08bb5222e447aadacd3b1b2a253c6648ce119e652bca1395b51a7e4fccc2d8ceeacb725148838c7f2aae5bac6a6894b20c634ec6ca8c732cb65634916911519a64bc2c3dc41508ce0dec79e5879a512460ac3bc56b0c62528a85dc94311a642ea854c75d0ece250cbe989449efb522ca908f7d2151499e6348943128a31fc8839266a177250c42290baae435c84ab44f5398e6596a938c943129649c44a3872b120a211446690071ea65a028fbcbb523ed542e9a095252a15563690e958d2d6d616657c85db15ed493e5da8941261a58f49278fc11d166162c3ac8cd235961cea45952112b556d624895b4b0e3252c22f98692ecd61be63f89452dba6172c36cfc930363c82861d0c322c93f0e63a8c891f8561ae22f97a0b0d3252c22f92b6b0cf5b9cadc5865979a5e1c5e558639bea37cca8c4e679d0a3a1c73358619d1a3a3c733585f9bd637b4a8c585da7c65b9cc1f51ada35a250aa85d50b2811616e6698cdab0b351e4b3550a99ab63574a4593b51156) (q (ReplayFast.packedGroup 6 0x3e8275dc94910ba57c27d0c88b26a64762a4ec949221652744a18851128a1d543e4885d231a15a42b38cfb127e3e84b6c8fcf129e252c22f9307159a4ce44a6839b2f9e4b9c75d894f12960e6c80a8be12a8635acb2d4ebb927a136c4698ebb24ed3e867e7894f1296117c4a091cd23e2474aa4ecfcf129e252c22f93072216251449f949d2db23e841cf95432f9e48b27d0d10b12921f244a2885d108e33ec49f949d2db244547e7894f1296117c69d8acd241e2e849199811260e2f847d697452c9e48dc63f8ba916d235ac81c967b15c6334cbd894c3129a5d041cd90152f9e2ed4835893d16aa5a24896862b2476481c930943925ce5b74c508fc326b6489c85790e7291e5e2cada95e118d64c2a916c93f129224f4a1e87c910ba211cb3d862b247622cc45e856725ce19c47b5900d0be248b47d0506b9296581412196651c264c92a4ec9411f9e52744a555f192921f2442390392cf624eca619682ab9b5ebcae6553f9f12523469f988f1aa254fc926985f2be157d65d08acd30222ea45da8bbf16d257d449f4eeb97422b34c088ba9177e483c91997452de254ecaee95c6b02f24ec57093c12b8d3b364a4856b2ed939f69f19600a60f24a44a4565b974260445d48bb5177e483c9199745242e31a490d8c7f128a250c883922116d224fcb27965b2cfe5504903986526424c1c5ab5347ade24d1ca9d50fb95c6498497c8af915ee51e42eb963ea19324f45aa912d21913d4e7a98cc6a47724fc474862b2a2157d6b3f92032a825776c2c95dca30b252c20b94792cea5dc48c24f41a8f259d4c38566facde250a780d6752dd13a2698a8e891e014b1e199833527cd416e4a1872b11b2416ab37c8d320b56056c0a95e0a217442c49489489f1b54fcc475019a782435a9efc175048611ac20c8e3327bd442e885893f1f9e40644a48f8d129a3f3c4a784911f9e253c4a38463285a0ccc19a966f203225244a289471f9e253c231942d123a2464c0e8cfb19a624fc88594d712861d9c4748d6b197e2b349078ba1246660445f08fad2e8a593c91b908b18fe2ea45b4893d16aa44b485b862b240e498493c951530de3854a62922b12822ed4b4495111f8660dcc4a4f8d929a251c4a2876711d2253cb6c8941301611dc248894f08c650b4a8a8333066a42dcb32893cacdf090cb375837a26660dc2fd91d8a9af253c231894f29ae2174adb884b11d260747c692c70ace3d0497d54d7892250b293ecd392c0140664a68acd128e32fc8858fcf1292253c2478463241e2e84919981117c23eb4ba2964f246e422c63f894517522da449f93b12e1e50b41d38941176a33ec1998335303a334c73997cf27ce5b6423992132a8651d411f8247127a2d54b44901928e644b49039261248a61bc7e192152456331ca578cdb1e9624fc49e912d16aa2514b6c921328ea21746698cfb17c231fc5b48acd11d21d9c31595df25d249fca888919123a4334571943922663c8cadc8f890a763534c0592472abe58ac118924b247220a441190e71a82419493e8d51283a535a985cb6926165e64afa530b98fe25145b4893f259e4c2cafa53df82ea090c09f93df28ae48ea9ccd67530b25e4ab44cb69159a2d54903893f127a44b45d09245216a3a2498a8ae30ac21bec9f9521599a632fc4a392f7242a339c6748cdb06ca331c7e196b1aad25ac485a4eada1ce3ab297cd67f25f25a249cc93aeb0cf31fc4a2986721ad567e49f89452b3e24ea801cd4d2471406649e943d1286136c46c8755109640b42fd90190ace400a809d0cd1f7d495e92b9012a81f418c4a6510ba21624a44a4510b928e252c7e7910b129224ac49f980b1de9442e5f08fcf128e25144a4910b281e35ac87d87671cf9442e4a2893f127a252c8858fcf129250f44a7894708d6250c4258755239a3b3449f8fcf129e250c49e894b128a25248e6884b128e11aca59980b091e0ccc19a981d1ce621749f38f8f302d3b3647488d32ed655d4862982d1d9a3bac8355817a98a24f44a184db128a23a431588d3302e5784971902725615c5693f8ae2a217442c49f89472e2a602c4908948a5f3609cb3f57159f9e253c2489715128e4be47e7940f128a54dc6b5894b17c23bd473e8948a1f712444a74f999f3243eab8ac929129139f65aa893d129a252c49f894511d218ac67d885d197e2b349078ba124666044ba2964f17522da4903912d24c261bc7d692372116253c4a3846b1a7631fc1cd97a12fee487c669980512822ed4a62922b25d25444b6c927f248a523ca1c8ae31e023f0c6638cdb1cf652bc73e97151f1251ecbc99519234d590ea579714a34f59d4adc540f9296253c1cf82a7082e503c24791df1ce60b4c0c491a72c8625327e7c9211291404e8098f1e9dcb182477252f9a5f2253c248894b1f9e4be44a7839f128a250c4a395d51d863d3c8ff916c9d87252c7e792f9129e0e7c4a28943128e3b0c8ff916c9d8724f44a0894b1f9e4be44a7839f128a250c4a3916d06660cd4c0e97af12924f9c42e823121ce3b0c99355d5929e415c4a491ff06660cd4c0e87552d664f9caea5327928a24fc474862b264e4b8ac59d6751d4142d6ab48f0128725ffc57152f992422522780cba12ad25774b744fcf9cae613c4a78d6b128a250c8838c7f18d22b349078ba12466485cc089745243648844a589471752) (ReplayFast.packedGroup 6 0x24ec5da8eeb2432461463494cb2116251ca4e911519a6489c4a7839f08be5f3cba08f071e62250c5d48bbf20c624fc8968d3b16d218acb71875d17c2550c7a68b5521924c54b09933718ea5b3497b8cc727ee336c9fa942719f63e2469f8fa9269e4d2cc475185959a483c5d0923330225d1490b894b2b9a253480f894115c624ec5da8eeb2432418ca4e910b127e3cc4896894f073e117c65e89471a762da416684172f4246146699115273a5f3c5aa8949245a415467d8c812da2610c845922925ee523ca57942712522f84744930d198e336c7c48d3f1f524d3c9a5988eadc7250c26d88470dc661dc3ae88d32dc53cc649e95cd129e52744a4893b1252550a9a4d3bb269157967448ba1159a4b3caf298611e62534cb334ebbac2657d4864583598e660d296ac56725a960d66408c8930693f367e6966ab0a34194c28895aa90b5e6cb3a9242ab9b24844a4549d9a76252c5d08acd30222ea490792332e8a2da449f8d6b293a253c22f95cd290a2f847d6964f1d762534831839b203e5d0466997cf176a2efcbed981d129233ec425969b12762b8ca7e8ef5127a2d54864912d09b63a24b098c75299a595cc098d4d30165a8463a893d19a64454c0a96952c015a8665f913d2c02339c6748341105a209c9a9972f2d423d62bedd7db128e40e449d57db929652744a79485129a0e6c4a397cd222a32f45d08acd30222ea480f8bb5177e117cae697cf127e334cba09063241e48ccba28be12c9e3eb46b58d3b29fa5f6cb8c8b552192584ca66908b266e353467d9600b02b24fc474885d2a226054973533797422b34c088ba9177e584c49f912d241e48ccba2964f16d2610c89e8c8118ea23a4a889336ae33252c1219213264a05bc0b981951c265c64b2057db9296253cba0901f20c6483c5d0923330225d145f0964f1f5a34ec49e967f048653349099325211605bc0b98e131e3a33ecb028c69307e3534b005695a61a563277ac94f08be3bd4a94824301a2484cb4a833328b93aeea4e894f2b9a252c22f893f12863aec49d86fb0a8625341cd901f2e825f3cbed8f99129249acc0e862b0ac2218448e979d2caa45c4b3d940b0b8a213c829858f0c124b7478a91c6afb73aec49d9039128d3aee566920f174248ccc08948517c23eb4ba2964f18d6532c4a1949d129e57344a5845f1ad634ec8858ba916d224fca7e8ebb1f3225248968cfb19a62534831839b24d6407cbe7980516aa2ed4903924524c231ccb2b93a32fb6442c566920f174248ccc08948517c23eb4ba2964f18d6532c5d4893f128652744a78ebb1f3244b45b4894d24d62d54903926118e6595c9d1894b243e11cc80f8bb512920e6cc0295ed08be5734be797a120c6334c67d94fd1ad634ecb448919123a4374c0f96b72456523c6a6980b2856339c67497b506c24d6c87386ed2ed208dabedcc81268a5634915948f2fb62e84c088ba9127e44b45b4920724c2483c91997452c9e31ac6399657268a56344a5901f176a491433a8671216a44ccada57dbafb60fa4b588d4d2cc250ac664911519b632fc90a9642afb7558c77f93712fb556d6b3095b4aed35da479c94a89d775214a4e894f12862f84ae6894b08be35ac69d8947197a44544a487c9129a418c1cd901f2e825f3c5da8d4d1d765814121906b242605bca484ebb97422b34c088ba9177e483c9198fad2e8a593c63594cb2116334c913910b12864464864961318e660fc97b93f7246a48f479d920b1d8a358cabc93f519b6331cb1e93452d1243727a1c24727553f3674590cca90b24a44a455cd929652744a0894d203f407c4a7504392960e6c22f813f0486410a99bce892ad22b8cc329336abcb2e84967986330be546475095e4a60f18ac37286732e5d4aee9f195af30c6617c7509540a1932da4864893eb02f2b34c0b5019959a24ec5709018b06b2e84566963d1ce26184ae390cd28f260d2af2d47921ad37c64a082631be237cc71889972bc9527649089489f3324f47cc894aae072b34b81526b929611ac935567f974260445d48b69127e24f45ab92072cfd4e8eb75981322324e8a744cba1159a481c9228e88a087515c844510b9f9e253c248910b208640e449d5043a0863f3c4a78945293a24fc95d894d074e4c1caa1893d22165724315923b1292211c42e87c9287a5ec4b3d85671e3e17d48ec867126a63f74ae692e6ab9f573c79152bba60e3f3c821910b293a25044a2894f2a8624f449f95c90c56252442387c90ece50f44a683a72ba611dc8e9902f29b250849a991d90bf617d4ae28f1f25763a8ca425043a93a442c4a2893f2086442c7e79307293a3f344a2893f129a23a412192130c76252442387c90ece5ec448c891d1e86442c88a8fcf260e52747e68cd318fe2b349078ba124666044ba28be12c9e251475d893f11d2090c909863b129249fc57195f52dba3eb491b98a1244e5ec43b387c910ba211c5da8d6b19f659eca6185670ad24aa480392fb21ce565463594f316ae5914a1c8fc3261642bc66492f719b652bc7c48f4b1a9a557ca274f4392863d0c7bb91ab0e56535cb9287ad1dda40ecb3e86090dda3e02821c93d119e25243b3943d2ade401c2b3976c9f9b52749838fcf129e442c4a2893f12823aec49e88cf0c56252442387c9287a55bc4a69279200e11dcbfb91d30a4640bc7e690432842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57f64a09539929e124480f56afad5e25347e7894f092238564a4856119f65fa49e0894b1f9e253c22f904107365e84831949d1a762b349078ba12466407cba097cf0ece2ed43ef8cd32ffe5db4b598d4d128e32fc635926b066a0ccc5aa95cd30063edc57096d917c25d147d68f0716d6533c9f68e152c9e5334639983f2a725464845922b1ad657f4a478f2d2f3648d4a1c901921b658f47cb56afa93a5fa47e7894d1276334c4a7894b0736418c22f8d3b159a483c5d09233129233ec3b396af125244543e4976d17c21244bb58919123a531c134901f23065c649ba82312f162ed465e8b551ad63d147f48fb72bba3eb4a66908b1a9a5804c1f986f18d6234caf0970721c21e64bb256af929252747e7894d1276253c4a58947092257364a7839b1252460ab31cacd15c25c0cb314fef9fde43e2b0bc137234561065669840a083252c4a690412fd2585c4a195cd129e0e6cb57981d23922522820c9432fd24104b0bd84f2c2d6106783947917422b345aa8fb7175224f493098411d1a542ab0bc93b129a250cbf4949d129609a4b0b8fcf2cde6024a36566f928624f495c966f0e3e24f446984db12921d544a7839b08be5db4c0487c910ba159c4958f67203e474cbc58941298a39bc973584197422b345aa8fb7175224f4783984124c1585ea4e893b129625344a38fcf129e0e6c2489182a27f05a4b6a95b321ce44fa89bc5c3226d514e9a59452b1672b8c49d8acd241e2e8491997451d3a62cc7a498652c2d5fa6bf49039129a46144a59797129e527471d813f084a090c0b4944b208538ee4a6949d230a5fa44a48cfb159a483c5d0923316aa3edcba2894512965e5c4a793df1ad64454669839b2232418c6408d3b1252124471d8be1202a32f47d6964f176a48847f4908b30863534b004e1d9282054413084771c395e5e49089489e8708fc7a14e71990231a47f48c7319122b8c5d08acd1ce25e5ca3c8fbea30b46144a197e9129a52744a593312b1a253c4a488510f923f32ac6d03912754cc6bf490392662617c6f68deb18d22b349078ba122a648cc5aa8fb72e8a486cbf68c8112925274bf4894d230a61dc5f0964f2aae5bac49d8ae32cea3c1c6398c892c7a563449d89431296533c4a49877129e0e6c22f88511a7644543e4914d1dea35ac2488cd319f6418c6a69600a30b24844a45331a6622534a4e97e9129e252c1cd845f299e250c4288945087625243e49039127601a41348fcd127a46140c1875d229a3de48f98491243e5e2ca6293492fbd46164a487c912960e6c22f94cf1286214449d8269309e453424882309f9b0e6c22f94cf309e51b48a6c949128a531ca48967b056a5dac8f98e4d22995e5e5d08acd1f6e2ea45df8c6912862514bcb963d1f7e61847e653319242252297ec3e5083e4bf2bf4c947129a252cbf4949d299e25244a7839b128a4cc48c28313054e38ec24889ff0ac221848ef9805059e382cb5990a322c55fa64908948a447251415a82cb1eb546164a4894d129646144a7839b12861d7491196b32b9a6012911c947230a38ec4a74f4d92861d744699120a30b24844a45331a662251c4a591851e9a253470ac94f012225241cd846b092238544ff91d3300a250491194c52fd2520a8c2c949129a46144a5894708d64cc44a7839b2f422514a4e843b27d604dcb71806512564a5a998c921129146164a18f4d128e25344a59185129e0e6cae69299303a2524425969aaeab5d544a24f4d92923d34490894e9ef3250c4a58f791d7e4cc4425875d294a448494497312e693d3671d8946adc7252c1cd894708d65e84153894530e23f2479082b31eb63fdc16f9264ae6b25147bc97351e413cc68068ff8b0ef24f437198769c7725344a5839b127652742488e3b230624a44a45183a99e09a48c191de9e0f2e845aa8fb7175224f49d78faf1dd53d961238f64a30b24844a44eebaa824f2c5d092612a825d86bcf950a9fff250c3ad8ffeaf2f3204b0993431ce15f7e4a1893d11a65784bef534b97962f3488994390daa3dcac0dc051303562ce9078ba124665d1474e98b31e9157765d08ae31f6a2ea45da8bbf12822b3490792332e8a24ecb78953b2bba3efa7f4cba115c63ed45d48bbf12762b3480995412c263ccc75096751f7d460e068817f046151b61219468a7bf123c9ef50139f6a2ea45668bbf2a82584cc329012abfb34ec4a595fd25a2580277ac48f26e938ee4908948aee35dc44a5813d1c763bfa9efc39f2fa55276a4e8e570922253a8a9d233242d5736248894ead87331cb2296c2abcb2b8caf2893aa93b252c885949d2b9a25341cc915327be25228a9c9432fb2061c0c491df124225229efc94d27be212c490894b2e821f7cb4d53dfa2165274ae6894d12960e644a493df12865f640c381891242477a9efc949129a252c9ef8921203d4f7e4a0910b293a57344a693df09b624ec4a58399086211ac49f884b1242253cba087df066a0ccc90f95ed2f5e4f9c23997d90c56234c3ae984f2242454c77a9213251251d411f82472f825784a3691a5230610041e794fb0f1a3fa29efc94b27be24f27cbcd4d1a76252c6648cdb1cf652bcabc8d631f2e4d2c69f8f892f2e5d8275dcba1159a60445d48bb5177e3aec4a055cd928e40e44a48cbd159a483c5d0923330225d1490b894b2b9a253480f894115c6) (ReplayFast.packedGroup 6 0x5f448429187128d5f86be89085254212444a097e1073e2524aaa845d2f9e250c425893d09b61b9c82588b31186230473f94a51cde528c95385691072425c78f5555afa225248429187128d5f86be8908512864a844a588c32fc15f46950954312862524950849112765f443ae9554afa342144a4894b129a12444a190a710965f42950d08512864a84938893d1cfe1b9c26d88d32056252442590c5209656dc8428943109624f426d86e72096431c4a59187128e1244134894d08ba212cbfd942d24820cd419993ecab6f24fcadb901b2add40ae938893d25421244842894312765ccc4a3894910961584815894d2ff6252a938d2a10922250c9388eb91292212c42e982d129a2524950885d1d7212441cd90492fee57c44a350499a9a250c4a4884b09225f445f08c69210a445c566920f176a3eec7de8eb920c6250c4a4884b24e24a843ab8d6b0922251c65e852d0f92544c927893f16d26044bbe8e9d2c9e532c8458cfb301240e466992a915c64124873962f2a3e58fc866920729fa4a42c16c9412d0657c4a6380d1019e251cc16968ea5234d6c5ab524f82d209a49208f689d7349c44a18491210a252c8538eb9210a25244a192a1129661f449f8169092249c413496909d732504b4180d1019e61dc4a65271929a49c449d894912864a84248875710961584bfd8f69128d5fee22e982d285949c64a690851292250c950875724e21244425893b0ac260b4231942ca09331a44a18947197a429c88a983f1a765802950d085128625144a4884b254224f437384db2096412449d894d210a461c4a38943109624f437384db2096431c4a5845d13fe12441cd942d1ce65fdcc0e8335066653144a097fb127e625c2938eb90a76168441c8ec110215fee49e826927da08c49209491294618acbfd504992862524425969b0ac21f6482456c384d24fb411852a1a54225327cdd3532e854a8695089491286212c24897d0a54325349508949210a27fc9388491203d4a86950893f128225247cd9085128e14b465e891d1232250c4258cfb1ad62f8424896c315c6517c88a8cd3249e2d5c37384db11a63d34948920524ee3ffcb9b95e90c1640a4a639498a49f34ec6348bb5159a483c4a091171f763ef4c08977d1d6a593ca65908b244e523c5b4893f190225144a192072c7e58bc639983f19124bdc92798a4ad8740e44a352a189224a8481c8946a54324ec13496d49f3742148538942a1ef251c1cd847721ee3e6aa32c9410a761b14a325187927a1b9c4a184db1096412c2969205230d49c64a1884b1296251c93884d11ee961f6a4f945f2b6e61f2927d63d30c22b34927963d30c658628c3c943127a39fc26d88d324ed58fe56698112a3e589457c8af728f2175cb1f5897928624f426d94bb312d412649e90e9294540ae49e894320565f829b7d36f1279431e4a1893d09b61b9c863904921d1412e290904aafc35f8449e5877a4c65fda815c94309b640ac824852121d14ccea078d38a99350e43dc9446a10b12448425249a4925322b51d6a31cf54fc6669922aa4fb226493e4ed79dae4fc2bc3d78726654216c278acd241e2e848a98c6917c23ef4842824312865274919894919f6212c3ae98771ad6461c4a697d1128e32f494992a116ae3edc5d497452c9e532c8458cd320721f2488a97231276484c0b4893f16d2481c6a690fb18e660fc97b9601311234e466d901f2d855f464a4824308c650b43ef8333066a5174909969b1275461e4908948b0ef250c4a4884b210a550c7a7893b298e61dc4a683a7230e5a744a35187929245b43ef969ab0ef24844a4529b9276218494d508589224214c3b8948a10b52744a1893d09b642144a388511eea2522842cc69159a483c5d0915324662d547db974524362f84b2794cb210a531c4a69187175252744a1893d11b2136c231942d129233ec199833510963dd42b085690ace334c8248cbf12762b8c80390e91e3e422c9b98f290bea24fc5b497d128b6456c89695f70cea481c7c7957324c244cc9f38bb5244e35ac858983519026252842d08530ee2522842d49d128624f426d9085128e21447ba8948a10b31a4566920f1742454c9198b551f6e5d1490d8be12c9e532c4a69187175252744a1893d11b2136c231942d129233ec3ef8333066a212c8428f4d0eba3dd48c68cd3305a1c9c65f8f1b10c224644a28c81211624ec571975b128625243ae893d074e230cb0194a2aeb735acbf4912d0c564c1cafb975b30164334bc58faf2fca49841319227312a2ed473857e5a2661f0cbf257e9927e4fb4bfc560392924a64c028333066a5acc9f3904112753db666d9888aec34f2cbb05889a95e48a47a5923531113efe5d08b55176a3efc4a0893d1eda5aea8c3c921129157f64908948a08351d43719212a8cf23cca33549da93a41047e7894f2bfa24f44a5842508be05a48c3894caee3252c09f845f28ae5dc4b015089acea4222afec94b1f9e2534afe894f2fd2124470a57e99f9e253c24897e9129252747e7894d129657f449d876719a654e45da98b315c6217467d96af129e0e6c831845f1a762b349078ba122a65d04be795cd0fbe251c65e95a7222a5ec4bb688bd116a22ec5f09719298e15a42b38d6b04d2593c5aa978b2432404c6a694cd21165804c1f8c6b2bc25cbc7fc92e71d323a9476498811e3d)) (q (ReplayFast.packedGroup 6 0x42e44a5839b08be4a84a4e9469227a251c97891db03d63bfc6698d3b249e211c3b38921129a0f94566920f1fbe51b45aa8fb72efa09a4118818323b608fc1238ef51ad6251c1cd97cd222a1b9c296906317c232f46a6901f243e4e9cc0c84733046593c67d951d2d522b8c8fe962f299a422cb00983f30de31ac034838109b6578486554df927e48ec474862b29ca4b9c42e8948a9cb24fc4a591c329ee439c1f6823703d63bfa89ec4911fbd42e6abf924f217248eca348fdf127e23a44a3849125e23fbc4a4967f928e211cbd887c92b9d3fbe49f862b0bf6470c33890e725524762ae7d5cf128d42e64a4946904d2251c92792f11fbe124411881832f163bd4a3695c9119e211c3b387c912322474bb685670ad25a4c80385f5217247648ab857d1fde3e4aa34c929129160f65aa894d25423f7c4a5839b08be5e84a4e8acd2fae47f49388b6a9db33b6478f57d7959a5f5ab1fc3a72e794bb64a389050fa64bb2927cfdf092224f4121894725e2493ca4e95c9159a483c5ab8fb72efa2e84ba2911519a655fc65e8d4d1f9e58fc5f0983d1e9e51a495495b31f5a593cb3f8d6b127e439cac094cd11d2422c4a48cfb20721f2442387672c8a5db463a85670ad25a4c89e92fb0c16539497b8c6b29be60e474c8cc72e463db2b1fc9291291493e7ef8491128e4bc4566920f16ae3edcbbe893d2afe32f44a48cfb1f9e40e4423892928be1d9cbd88ae3249e2f84c1e8f4f2eda24fc5b493a7176a3ad46b58569240e593cb1f962f299a422c84495c9294d42264a3911519a62d5c49e957f197a3f7c6a6894d25422b344a58d3b2d82418c1cd845f05465804844961930a644f297ec42f065a4bf2718c4171fb64de2780ccd3307e48a46a6989f1e025802a1ad06523ad627e669955727c64bdca578f4b313d55fe7ef84912afd433ea0d8e852e4555feabf8acd241e2e8491990cf22a650d45f0964f24323f7c4a6894108ee38c4a0b949d128e44541318bb7197a3534b1b894519025fb48a3908b29fa252467d90390f92211c84f901f1a7257c449e8b551fd2610cbe183ab074e0eb46b594912f164f4cb918cd32c015f0e67d957f129a250484f901f1a72251c88a8cbd1fbe11dca1a9417159a483c5d09233219e454c5f0964f243238c4b1b97ed211632045db90392be22d547f498432452523c4a29147127a44b45718949108e1f24a7e949d2542474c81794d928424d4c8ec85fb221a3c8c7d78f2d305e3c8498697c3198e35ac83f55f1a13e251c4a488470f9225047ef94352afe58dc4a2914729fa253423b9417254238c47e4949d04c64aa4aff95f12d225694a2e926323e605bc16591d31ec65d64808975f205e39147999866a13f24844a4563792823f7ca1a8263129a11dc4a392f1046208dcb1b957f293a25344a38941286a60f449e88cf04c64bc411b947504623d14ae493d32bbe3f744a48fcf0f92211c3b38f932eda15f4b49909f205958de49f963727d205fc0ef92631f9e474aabfcfdf09223f7ca1a957f128a451c4a68941128e53f44a487c9108e575c4a392a1129a3f7ca1a957f1292211c3e48945228e2504a7e8477282e38c47e4852d04c64aa4aff95f12d2256948f9816f28ba498c7fb82b52c0a3f4c8a790111f8e5364c3355d7927a1b9caeb894b1242407ac33d4212636576487f80f726a6471486a557f9fbe12444a3943525e225047ef8263129a11dcabf8237127e0544b5352f1a98e25243b3976caaff50d44a68947128260f4a7e893d0dce14b47e7901f12962414aef93d31fba55fc4a451479282098c4a6893f228e4d9cb1b817b25e160f64a4876725825db2a1ac929129149c67ef894d12960e6c95092711e81575e49e8947119e2414aeb5785854656a2a92d52526825e12bb9cc7f2ee625128a4d149253650d4c1e58219f926082bb9d77330cd5f9e37397e6ab734424adc5097997e251c5aa89412db22dac5da893b27822b849508acd1f124924673947b306e20b41b292cd28123cb484b4fdf929e24844a455d7928e14b47bf95d71fbd37c66f58df09dcb610cc1f8c81216231aaa3ed3e72fb149b649e86e721b251fc936947ca10b2e8449f8acd241e2dac7ce8ba915c25c0c84253f3927e158437d84f1250e4fccbff949b1e461e647725837b06e24f27afc4eb1ebd464649f843b23225bf486954a1927a1b9ca50560b856a582ababce312ead4226a3c9088a3d349748f45271a21a4dc47bf50979d4256e27ebc93b29164cfc7eb528f899e4a3a7a4cf4930214a9ebd1923eae7b0b34b9e57e78cea1354bf3552387520534a9154a383025f62a50c6332941412e663944eafaf481cbeb5429a8f63e2283ec4db0dce234c3159668a197432c83e589f98e63224b1e8cc7312a627aaaad49f2aa93b169058cc71d8a5a8ca145555a00e500a9f0d3e12769461e5b5893f12764f04b315085b04a4cec78358afa81e62ba76cc60b1db1513eb5193f1295e3d2c6a692492abe513aab5d391273e399c9e5956aabfb2b8c74452a1a54257f44a750c19286236439090c0ab7b60fc9f1982530c66184ade4f01b0be399c9c8579b95c624ecbcd8f00afa347f45df56b9ad723f72960d4c70ac24b0289bd13712754b0e29385c125854a86950892912914a864a4892125415f86b598948a543124495097e12fa24ec44a657d19292) (ReplayFast.packedGroup 6 0x2b34907893f16d63e74bbe82692afe4a947ef8d4d129a2e844a4846317525d143b3942d066a60741998cfb12524fb46698be12ff25b549b9823128b2576cbb691a91f5a593c63f893d16aa0344a489475048e32fc63592372aae233c903987724c6552c0a696172b7a422c5da91d32bda403469c93f1177e11cca478eeb28e631cc644963d198e5a8c66d907f295e35acabc93d7118648e4a46805d25be3e327f4c94b054e117421294eb2b4a3f2a978c94b0dce51ecbc98ebf09aa525ab29c2412ca555fe2488fdea3df0cd48f7543b8ad250ea952d2a51a9a2534abf92f11fd22524ae1894b20c633ec69d8947222a334c65e924f159a483c5aa8fb72efa24f481c8ae32fa62da4beb9587242e5ff45f0964f24325b448459227291e48d449f912d0c563f7c1cd86e721723204950845f203e5e845da962f24e2610c7e092f7261a6232be9cfe9127a493c66990b925e255fc5aa8cfb128e252481c8ae32ffa2f84ae1894b1a7625147ef894d07364a84be98d6b28422dac3159063159a483c7db977d0dce44546408cbd1a9a60f480f9587223e58bc9d396d1312150864a69063159a483c7db977d242e251c88a8c81197a3534beb95872c9e4864b68908b2c02610c80f962eab87517c4a387c9108e24f4373852d120a528446795c329b2401ca1095e91e3e4e1c7415733ae665b927f4d2a51fd13d062b486391f453fa64a392f121724a84927894522323204abf8fdf129a2b349078fe917c258fc6b58cfb20722b8c7a090b91fd209a4b6a4f41927e2da4c08977d1e82251c81c8ae31292517c3e4884719f614b488a8cbd159a241485392ed1f26527ca6c942118d6529c40d881712322474b499225251e2d5c9118af915ee616486685dd258a17fc3048e032cf93d064a584251fbe25344a5839b20c634ec566920f30225df497890b9128e445466992a1249e251488c8c81197a353480f8f411d6a4e9ca8f964f244258bcc48d843312159f6b3e9198a447334c90792171f7a4884845922723fa3e9cac3964f313d3fa64948948ab87251c48295c2a5e34bc44908948a5e32b349078ba12466527485c8cd32542493c4a29119190255fc65e8947129a252467d90391252246448e89ff15c62f84978893d16aa3edcba28fad2c9e48848458fe92f4a0c549118947127a5e9426d9725119e1f2442394fd260e44f4afb8f731fc61eecae75223927e2dac21d8069240e488cc2097f9308606046b597072542493c4a28947129227fca4e92f1127a42e481c89291fd25e9418a894d00d210ec91182692e4a44546698cbd190244645f08acd241e2e849198b551f6e3eb4910908b244e5d14b278ae3123a24643e4884719f655fc6a68f2d2cea5c8c7839843312a58049868d392f36533c5b5949129fa44f4bc5950d2e5d5c1e134893d09b6233c4a387c9222a35344a697e92ff2033c0c191db2f1639bca2d972f2e0e3a94ac8939124f93fa64a3911519a632f49278c812542251488c8be1159a483c5d0923316aa3edc7d692212116489cba2964f175224f457189490f92211c67d949d2afe35344a68c6b2aae4f8c97b94af1e963fa46b5970f24c2493c4a292a1059a25347ef83a7128e25243e4884730fe10ec77a818126f2531caed841b275650548c65261927e2da4896920724c24d146638cdb1f12557c91c96cf2496491cb3095e52f365ba45da947930b2407c8678d392d153fa665e8acd241e2e849198b551f6e5d14b27955727c6251c88a8cd31f5a4884845922715c652746a6894d1fd2627ab45cd631f194bc67ef894912522f844a3903915c627fc48e89190f92211c67d8acd241e2e84919949d2172445466992a1249e251488c8c812afe32f44a69543048635aca2c958102d205bcc0897451f5a593c910908b244e4bc463597250e565a2cb2281950326063c0c897a5062a43ec1658ff705c25594aff9609176a3aec1379895261a384c5d08f2d2cea017c8ba95c7023655a4ace8f392991384ebe68e131a723a8a87dd2a1249e251418a8191031e064c0ca8ba1159a05a4c088ba916d224fc7ef95431ad62f845718947222a55fc65e894d21f625146f58ded1bde017c8ba8ecb01e603a495450fbaf9a384c69c8ea321f657d4901968315ee039c0749010ac8b334c64092a1128a44645f08acd241e2e8491998111f5a488484592272e8a593c5d48b69127e2b8c67d8949293a35344a68b57240e43ecc219895261a59149608ffd203e45c4ab48d392f1247e4b00948b20654bc64a3911519a632f49278c812542251488c8acd241e2e8491998111f5a488484592272e8a593c5d48b69127e2b8ca4e957f1a9a2534aab989f27c64bc2751ccd319024a844a29119159a483c5d0923330223eb4910908b244e5d14b27893f293a3534c219895261a55a4b00948b276a40cc33a8f731d46571c3768f35176a1ac497a4e138486117c992974128ae384cad48e4528b95f368898f732c3544f649e88cf128e1f244239725260e136cbd295f71ee6573c7ee8ef721355b3e6a68d411aa23594b67988e9fd33fa4783913d17694bc687d95f5240644f680f94791a72433cb0050b989223f7a7d1c4cb09c63e8aa34c24328ba5162bbbc93d0dc64f4cbbb95c4a49f55fc4a38fdf129a4a8492794692172252ca4e839b08be44f497897cd2f9e537c4a48fdf129a))) (q (q (ReplayFast.packedGroup 6 0x14ec4678f7f219a19cc33b97e722665004bd1936f18d6401ca53949f28922d5467d911919025cfc29d892917c244b4566920f1f6e5df49f395951ad6239c48c904f2df64b0c7738ae32d0a32fc911573f84624b94b9f923f21ce3f2c93191a31c365eaac12c463285953f69b9893d2fd244b43158acd241e2d547db977d1fbe4a84952957f1f3a251467d894d26ca44646408d4d1742118c5d49745285a0cd4c0e8cd329fa2f84c058fad2c9e4884b618b69240e6094b6e93a31c5e484c11892e5208209bc5da95df27a65acc899921d244e4bdca578f4b312a4a94bf494fd301655fc717823104de38f4909894d1fbe118ca168f9d128a4a841a283431d1235ac1d382cd08621044b87904d1e860e04ad0919a9d1355fc95297e929fa602c7ef8e2f25ca2ed49b9893d225a2d544a692a11f3a25149b28463285a0cd4b618b6917c240e45718e8919a63204566920f1f6e5df45d097452c9e2ea490398252dba4464c0e96b3243a4104aef862b27a644cc97b92131f5a48849d188cf19f625246a6942b1a72418c1cd9889254e336c66496610e56136ca2d92d5111e2264b5e8f232fb24dcc49e862b119e25244ff954d210e4c82a15ccd325ee489ca578f4b159a50aac4accbf312a331c6b58cdb074e0b34218947d2e1e3e247398d391e86557c69f94fb247252346a883cf311e356c6af55a181e24042717cf9d128a2b349b98b551f6e2e845d494fd17c224f4bf4912d2afe4a944a68fdf25424d94231942d066a602cb618b69240e609488c8c81241e5df47d692212e8a593cb6e93a319a660743158cfb129235349f38d6b1c5e4a944a68fdf25423e744a293652afe118ca16833527ce35ac566937316aa3edc5d08ba929fa2f8449e97e9225a602cb618b69240e609488c8c81241e5df47d692212e8a593cb6e93a319a6607431588cf19f625246a6911520720d249138ae32b423ca46f08e2b30ee07bc5da94751d12577c9e9930d13fe487497b94af1e9650ac69c90633112336c66496610e56136ca2d92d5111e2264aca96bd210e4c8479155a19fbe4a84952957f1f3a251481c8ae3222a25349b28463285a0cd49f38d6b159a4dcc5aa8fb717422ea4a7e8be1127a5fa4896980b2d862da4903982522323204907977d1f5a4884ba2964f2dba4e8c669862b119e33ec4a48d4d1fee3c747928dfb00c656845da847704c65fdc80f95732a2a5e2c69c95952bbe4f4c98d957d2c0248749a2930d0eba516c96a96bb0bea500c86655a19fbe4a84952957f1f3a251481c8ae3159a4dcc5aa8fb717422ea4a7e8be1127a5fa4896894d26ca118ca16833530165b0c5b49207304a4464640920f2efa3eb491097452c9e5b749d18cd3222a489c6b58cfb1a9a3a24986921d25ee52bc7a595a1073634e4b00907f1ab6357499f8cc907ea22b41f9910d2b7156867ef92a5129a55fc231942d19a644547ce8c81159a483c9b98b551f6e5df45d0974529fa2f84b278ba9127a5fa489692a1128a4d9419a980b2d862da490398252dba4464986921d25ee0d241a383451ad63eb491093a319f625246a68e732bda11ccad08d3920c6622466d89ff19925984bd2831520220bd41c094b9076a390aad0ccd325ee489c950957f1f3a251467d94af1e9625246a6894d2c0241fc6ad8cc9079e0f34b3095a129f538be65f9843312a2ed423b82632fee407ca8a978b1a725654aef93d3263644ccb008e2f2af962567ce8945159a4dcc5aa8fb717422ea45b49207304a4a8488c8c81241e5df47d692212e8a593cb6e93a3254a610c9f8957f19f6252486496b3312a331c6738ce92732513c1b288272212490c57195692d36212cb3056b3959a3edc5d08ba9240e60944a49345261a1d74b5995fca64350eca01542b9a9a50ac83f93b5272233249909484aafb25146ad9391079655f2ad0c75d062a5e92a7ec92912915fa67ce8945129a3f7c95092a52afe25249b28463285a0cd449497e8aa6f118cb32833528594dce9508f9d128a25347ef92a52afe25249b28463048650b419a945d1252484a7ced57f254a3f7c4a68f9d11d24dcc4a084772fee4ec4a8a83ab075a5244a9b90b7127a5a0c4948948b00f31cc6448f01291e51ecc03907ea6e73e74abf92a51fbe25349b994fd2b42602cc5895a12afe3f7c9528ef9129962c649e89492a6e527ca2f938d316223a491d943d1fde401cb0b4ef988c650b419a833328d156864948948a9fb2b349b9981116d23e74474957f254a3f7c4a692a11742442c4a4846317524d943b3942d066a60744948919123a2f84c0594fd28d2217449e8b55119e44b491d943d1fde481cc1295a1074e5c3c45e82cd08624f9c73997af082241041188e3d08e641348738f37254e585c2a0880b1df258ac3cd8f23105250d2ad0cacd241e6044bbe97452c9e3eb4a668b69240e48ec467885d19f61d9c4a68d6b118a49e443b8879200e5fdcbd796930a822ed497393f32b423be49228cbf15c631aca1c90cd2ad2422c86b8c73307e60e48255617a8063c7c791853b1d214a9e49e92a11e5217d494b92a720594dce7ce82692afe4a947ef894d1292118ca168335066624a49f6980b04615fe6c0592a8a59f331cab492cf289d3e767ce9803127e55fc9528fdf129a5fe4aa5c26908c650b419993ed04625cfcaa59490aff30cd4231942c9f3b) (ReplayFast.packedGroup 6 0x480ac57d20b25f262bcc555203a6765aeaa37cba128de3c1a8cbd197129a3f7c90183a7302e5fdc4a292e9127625244328561226e4a8494c97af066a60741998543255a3a44bff93e7127e10ccb4d88c31166548c49e91e3261255c437395e9258a455c76991cb0b1e3d54b895309a54225347ef9203232e605c1d39299066a4ba449d89490ac22514956893f2a462d5449e981d235231ac63f8acd27822b847a4920f2efa5fdcc0c892917c2593caab92173142230c9849039197e45c448e8865226e5ebcbff943916d6150c4088cd3176a33ec6a68ba1293a42148c38fd7268661bcab495ab2b62336cb5194af27f648d484b98372ee655827aad0ff22755586aaf95612d9d548ea918f54a32f3f7c2479202b02f251c97490391275480e4a292e92db2480aa28d23522934bdca14d23d295e3cecabc92f9241539ee66d8e7b295e55e4801923d1e76482c97c98ab283650a499a55bbab76452449d5287928a4a1c49f5093a52a4fe484958ab9aca62aa871cd6521c548366b1920ca5f3358cc55522b9a823542b2bcc752cad449e6b59126a47b35ac91e52099ad64822b75d6eb245556aead5922aa117422c9155227add6489aac3d5ab244d48a6ad59228a3fb47f4ac35625ac4a561ac3cd02f112e61e27ebd5211fad6146c28893caaab59ccaaa546fa8de4be2c3bd877129d62a6c54894e9beb37d4a28563f891e58fab31d663302d4d8e9b18940a7734ee44a4569dad3a2522a76d4ed12754c1e983893ca8df3d24a3752039f9e480c4a458a1a43248da80ad64f1f5a48da901d2e915c224ec9e08acd16d6480c80a98a10a863f7c4a6894b0736418ca4e8d3b128a21949078f492efa51bcac38d6b18fe485c6a692a119a6465c22e97f72f5e50b488f8cfb2072607490c9237197e4724c018811211631ac5f0962f30de31cc9f896011912523c673947b246a20b4966923d2c7a3b1479d5197a5d224ec2b089450ece5db44a358a189223f7a80ad0153142517c974893b0a86251448e91970ece21942b08acd241e2b849e08f492efa2dac901946f2b0e24fc6b58c7f242e3f7c6a6894d2542118ca168cfb20724c2419a981d066632fc9f691c92146600c8b88cd32bb631ac5f090752436593c91b955721163c04566920f25d22b8449d93c11e925df45b5920328de561c90b8c6b24362f84b279237211624fc7ef8333066a4fb463f8945129a4a8493a8243227e56cc7e593bd1c0a58bc92e986f1a724fc4c034f01927a2d54780962f1f4e407c5bf9799268234e481e93cf1cf93c0649e92e9127625344a28fdf08c650b4c0e91c918d640e465f8561261233ec2a1891d10ca44dc6b58c7f254261bc9f88f011a720e6c90f8f652bda5ebc23994731d22627c8749836a02b12447ef58a1a32e4ba449d8561128a219489b8acd241e2b849e08f492efa2dac901946f2b0e24fc6b58c7f242e3f7c4a692a11742118cc5084911fbd6286a168cfb20720cd4c0e8333197e4fb48e4980318d62f84aed921b210a593cb6e986f18e65334c5093f119123c0469c839b202a487c7b295ed2f5e2ed423994732ffe461cb1e9439259d465e974893b0ac225143b3976d128d4ba67e792e8a923061c9f39491232d45de1219177280e022ca2e4f01b07e3c04c2b9806a50f1d9c42e92870df64df2974d2a125d244647ce894b2afe4a947ef894d07362524a4e97f71282552c4948be1159a483c22e942d06660cd4c0596c330225df4c0c964f274e3fa449e912d16d22d5490396252c5e53347e08c812dba5bac373862b28fa35ac67d8bb519a6418c69d8d4d2f4249c490e96012f6a53944588f7ea43b2b3490e93e3268a4c34b998cbe9f834a94abf894d1f3a252c7ef845d285a6074974839b12925274bfb89412a9624a4199833530165b0c9508fe9127a39cca6293f315c648ec474885d17c22b3490798112efa6064b2793a7225a2da45aa92072c4a58bca6686e70c5651f46b58cfb176a334c8318d3b1a9a5e8493894e51f824b9cbda8c75197e595cc099882a5d355fc7ce894b254a3f7c4a6839b12925274bfb89412a9624a422e942d06660cd4c0596c31ce65314c0e92a1128a1d9c47492e9254a25347ce926b25414ba649e943d247618ac37392e929ee3dfc1f69844a5d3251442e92e912823a6c79187372bd25192aa5cf9d254a55fc4a6894b1fbe1174a16893f066a5274c01954a9f3b55fc9528fdf129a4a847ce894526ca2524bf48941228e11dcbfb93b12a2a0eb4a4893732f764a944a68fdf25423e744a293652afe5fa44a097f7075a52444a489292d055eee49e88cf2f761804aa6940123b24c6cbd186791be2250423b833520e137c6c3b8063128a3fdc4a082631be2505cbab8fc92ebe45d4a7d80ef07ae43529b9d2a5129a3f7c9508f9d128a4d94abf97e912825fdc1d69491073634e49d88d6b08ee54541319147176e33ec4a4911919023534566920f17424dcc6f8941720e23ff49199153127a5b847e48335303a3f2c6698e9d119e5eecbc58ba91fee018caa695df27a63c3c5df901126365ed490c91f32afa5d5ca7d92211c1648c41eb974721aa432484696a510265b749d18fdd2c0232fcad757e9aafe4a944a68fdf25423e744a293652fd22524a7e892930164dcc49e86e70c0218ac8ec94a128be59ccaaa9353304a0cd4b618b691372)) (q (ReplayFast.packedGroup 6 0x252ca4e845d1c05414e49d85430df639cc49d88610ac26014b4d8e8120a6577aa51cfaf302e465c4a692a1127e528c4a592e915c22b3449d93c11f5e4a84c0b9197129a3f7c1d3893f21de2d549c295d3176a5f44a518d39059a4de40c088610a86483c7a4977d23fa24f45b5856122323534bd78e7308e6334c842911728be528449496f1304a401c5f0981d24da550467d91712d365ffca4d8cbf109e212c7eb8c6b213a60fca47947b246a52bcabc920d2a7a482cac28d5f266a576ca3893432c1a549464055dbac3e336c7c495db2eb942164a68fdf1f5e0e9c9c2981719a639cc23997af2542465c49f90ef127a233ca518d39059a4de40c095d325d224ec430854316aa2dac2b0911927822b846a68acd300a33ec81c91712d3632fc427884b1fae31ac842893d12761584bde86310dc660042c78e6ea10b2f84aed90851f7e4274bae96bb28e2523ca57961f246a55e4adf50e39abe438a9c2d2e9127640e44a34faf92923ebc9509197129a3f7c9c29365302e4ba449d856110c262648c888cf1276150cbce85c50ac21becbf5891d0c5621844a68463285a6074b4d8929109e414c2c7980b2a6e3bc496e8909281546464a5949d08ba0e6cbfb8e02b1333ebc974893b313252744948be1222e2b8456693c123222d54c0b894d270a3f7c4a5839b2fee2ed4be89541241e3d24bbe91fd2c9e334c831845d1a762dac49f92a1232e4d946a6942d066a607467d903927da5a6c65f884b18d64274c1f947b2851380e49d86fb0a8650b4bd7981d2ace1824a0555bb9276150cbce85c50ac21becbf5891d1cf2517ca4f90072b76246470194f6b1334ba449d8929127e25347ef9385302e626422e942d303a5a6c425925325d224ec4a69385302e3f7c22e942d303a0e6cbd7949b24624a848cb9365066a4fb4739847108e610ec43085610a863d94a6791df2bb64eac7fb8f7b24e63d6c6fc879b26bd62669c298171fbe2534c12894d1fbe4ba4c0b93851f5e4644c4c8cd31a7224ec81c8cbf19f62b3490793c115c23d24bbe8b5523fa24a45f0964f222e2dac49f88610ac2150c950919726ca353419a981d27da5a6c8b8884f1096522c635909d291e48d491e8f3b24164be4abc94af28f660fcaa097d1176a09849b39876ab57334cad555258f365492a3dc94d127e10ec5b592e9127621842b092a122324f045708acd25ee5a8c6738ce928f6587c416950b1f4e51c49a1960d19022ed489b90fd04c20544bc98e092fe162668c88b5516d624fc974893b10c215847d785432542465c4a68fdf270a4d94c0b911927822b846a68acd08c650b467d9039066a607465f93ed2d3645c4669884f1096494ca458c6b12522f84aed9085213a5aeca578f4b246a48f479d920b25f255e4aaf8d3907363d9490f94cf23be57b4bd784731fee526c9d598990f3649cc6fc935ead77483c7a4977d23fa593cc1f92f72d46339c674947b2c3e20b4a8596bb28e146464a69385254249ac974893b207232fc67d8b6b2e062b349e08ae11e92483cbbe893f2676589490b8faf232e605c9c28543129a21842b0816923225dd44948be12c9e486488b92a108764b447ef952f1a9a118c12192752daa50b49de826b066a60747e58bb522763fdcb4d8cd32c22212c929954118d64974a66983f1a725142bbad2a11fbe54bc974893b10c215844a68463048649d4a168335303a3f2c7fb969b0096566442592532f8e5b54873826b22865dd42e4916130da0674a2b4faf929224f49509197129a3f7c9c29365302e3ebc494980b125254daa45c93b1ab63574a459521267e22b4c4d97dc9f5f2b3490792e912764f045708f492efa2d5c8fe92171f5e45dc49e893f26762dac8fa984b2432445c81c8cbf19f615849c298172542465c88c8fdf1a9a2534231926b048649d4a168fcb303a012cb4d8cd322e64e5cacc884b1a725504b6a93bd18d660fca6690e7176a422c94d960d1fd545de974893b207232fc67d8561159a483c9e08ae11e925df45ab91fd1f5e24f42a192a1232e25347ef938526ca605c88c92171a9a2e84a4e8463048650b48bb8335303a5174b4d8cd31c66212c69c8c6b24364ebc37d96d92536320474b92212aae4f8c845948f1cf6587c9a1946f12522f829d7cacd241e4ba449d93c115c23d24bbe8b5723fa485c90d92a1129a3f7c49e824328ba38cc69c8ba1275e527443085612232353449f97e32cbe10eca9d92d1272e5664a65983f211e489c90196d5291e51c4873961f253639ea706c94725d240e449d4ed9b0764d1aa40d4811db138ce49e842508be04fc7198e0d28ae5e14790541daaa262baa28d55128a150a6a479428a8a3523ca285429a46a50a29c2c94725d240e449d4feba8e2587ca478e7aaf0348e4c4558afacae4f8c97b94af1e96588cb0f8cdb1f12557c91c923d315e3cea74bcfaf275e4d1c74b96f0a13b483c7a4977d242e47f490d964f299655448458ce719d251ecc1f882d213962665aa8c6b19022dac49f8f072686587c9248cdb2cc23e24b5d8ce728f6626289dc94d127e10ec974893b0ac2356c6ae933f115a42648a1913b21ce1bfc37790ff2f023fac9c881bd270a213ca0e52d1927e24ecbda92d11d0e5e04c0d90e70b92450a936c93d119e158477e89050c0249b2c0dd47b2f263f24c0d581789223f7a901c93f16d6) (q (ReplayFast.packedGroup 6 0x2504a3293c70d3e3bbc7ca90b32d695ece4a4894330a22114249875d12525ecc3e4958b23d54c5eb8a9294af67252449488c312861d74249894130a22114c56893d2f661f24ac5931726b6439c7f65317929225044a188450eba24f47b490bb0af646dabd9d8ad127e250c4a08949125224f446188b90eba124cc2888450f92562cbd993172386439c11b57b3b0a2124c4a48921118622cc4a598ad127e5ecc82b894f073e100c3e4894325b221148229639205e4a248d2900d276d5ece4a4894330a221143ae98ad127e24f44a084931172230c3e4958b2f6625244a19851315a24fc4908929127a25044a28493116622f43e492d9129e3f748769593262614ac9ec89410a763cbc7ee87c9129a10c44a5839f315a24fcc3d845d2ab2252c1cf97aeaab35194b2a95592776474449d923123e651041a28343297e3d448bd8ebf260a4c629ecd3d91def59744a15305863a5c2a876c7c912861d74422872521da4c1477b94e1213645bc41c92b2a5b34b6449e57b9a8be50f4b49871f2f7161464a4894712562484c28894b129e4a8c4a658519296251c4a498511242253c48e8919125224ac65f8d3b315a24fc4a68d4d241e0e6c831977d04924196490894f08ba24a4495942d312608cc19a945caefb334c6348be1315a2da44a09117176a3eac7de894319f6252449f893d16aa18ac8968fb92c6a5df4c0c964f29966014832894312921d74bf0506595c6571caa0983f2116523c91a923d1e76482c97c9579295e419497b5851928e252c4a4985130e7124c490894f073e5fdc4a652c7a58e08cac28c94b30a2253c1cf89471282124c4a489292f5e251c4a59057315a54c44a0893f128625243ae893b1cf2559c30594492fc13d26bf08ae2af674c5cbd991c2b12f250c3ae884b312d3cd6a988189030e4a5a82bc94f0312061c7e59056b0a324844a45065927a33a4673882b104a419426d86e72422614489986c10bb21bb479a55c7a52a2da449f893d16aa44b492a9610acbb24fc49e84db0dce5972ac5c949018e530cac5893aa773424c9dc8ae2af6b0fac1f694f72f6943c6acc90f0aa9b55a4aa65721848605d4909585fb0c66184c2f9720a21755a4ad84e95aa823a548d055358f3a1e5c8c6507184c25664878515f9eae457a9e0d70922bd40768499708b14f118c93a98a6ad3f5a7c80e57a9908e1f24b3d5459924251644a751a1b076609ec1391a12c25617ec31985f1d415e06a57955f2f0150765db89411ffa3eeab73cc7f128a561c91396e726853d7e7af893ab11752bc66d8f4b1f1248d4aaf988a9f3718ac7cd5383a46a52bc9c14e619cc252e2c50c94518fe6284883941ca70755e491e92f924163b1e4958f3aa5470e6cbfb58938666624a6fecdfd127d3ebea38985cab6351c4ad85229a22a48a2a4ec1910332484a8f8d1f11fa53f7e4a3852d11a641f4a899592a3b318048ec4f5398fe3d4ac43d64b310e48f479d920b25f262ac8318d4b2669402e482900b1fa54ba64a492e9129a3f7ca4e83a71f5e250449095d2a5d34ba449d9039128d5c0e7ee86812ca1483eacc980aaa9b51c4ad88cdaac4352bcabc9239247a3cec90592f931564e44b109334a29320d473d5429aaae4d0cc1996eb2852523c65f9235222a4522a4ec94d1fbe3ebc4a0847725d224ec81c8947293a5534a4e8faf12823f7c90792e912765c0c4a49039128e253424897f72a2a24a41d5980b2a6d55364a5839b092239caa14d61f2b565a8ca145515927a180431586e7119e456433b89192bbe24ec430856108ee5454bfb954d0736239c32b865525463b1c9c189012f5152764908948a41f483c4948948a41f3f7c2488be1241e3f7c7d78941293a2e84b81894d08ee2edc974893b27822b849508acd129233ec81c856110c2251cc0595152fee41c4c3b83ab0fbe0cd4a9b91712cf654d449e884f1096494c5b4910b2b8e233c31582cf2ade55347a488e730e5483e49089489e9335347d78bb7159a4ba449d93c115c23d245d092bd241e5df49f289411ffa5bc46408c6b2aae4a844a29119197e4f8c90b92192da2251cb5293432b56587cb5194af1e9648d44a68fdf26ca5c0cab496612492557c91592f9302e357c99a8d39054e499466991e9127a2d548969200b0e724ec43085611efa61ccbce86f10a724f82b81d70312915e067a59780b0bb595cc2e95ab291e48d491e8f3b24164be4abc94af2d46587cb7395b0ad4f0acc73457039fbe1244494894d1f9e3ebc974893b2072251c49f97031fbe2504130815108ee5a9cc3b817f04715c0e7ef84911f5e25044908acd241e4ba449d93c115c23d24bbe93e5242e24fc5db8b6b2e0661347fe96f124322e84b3196a5299a3f7c4a08ffd129a24fc23b8d4d04c23874810951926ce31fc4948be12ad24824b6e9623306624fc130815108ee5fdc838987707560cd46698cfb207205fc84896eb197e08e46ff98af048e3dc481f842f08725f52904d039128d4d9e49f8941129a09849b398772072251ac3bc47720e20cd4c3b4faf929224847d7584d9e926132915d22b3156482479d91271abe4ccc926529b92761bec2b094ed253624f49a997911e45605e90491271e753ebe4a4894d1fbe3ebc1d3981725d224ec2b094a310c23834ae98e032542465c4a68fdf1c1a528c97498171f5e0e9cb9e90529c07) (ReplayFast.packedGroup 6 0x22e446188b330e61dcc3ba87af26a2553c89492d6a67362b44a2894f091e0e7cb7f89490f922114a2692d3127e24f449d92e528aa06240c39699267247c2b7fc9490f926144b7f82cd1282105c4a48845129e62b449f96ef1dfa1becac59517129a45b482b88b9118622cc45e893d25b2470cc23916eaddf6144b7f82cd082e24ec45996ef20ae2532b77d8ad018e253c49f96ef1292211473f965d2bd63f7a73fc0c7091e47aab7fc9490f9225144a48845289a253cb7f893d129e25044a48845128a513495798ad127e22f4b7f8e7f2f71415e4a7839f091e415c9cd56efadde24f2b6fc4d92dbd4c7e92a91a09c73252c20c813f1c724c7a812c111021e4092b7fc48f23d55c76b8e893cae8715ec989516d891e47aaa9bc94f2a9a0ccca9b52c7929e123c12292c722d962ae4a783a72ba5529642594a49d3f4f9c1195083927621948415851b0a2250c8538e9f129224844a7893d1cae62ac0b781731f962534aa6c94f08c650b2c55d8ad129224a4490893f1d3e24f472b980b2b6548e697b94af2af248e491e8f3b24164be4c558e212a9a4cd2942cae1252955367c492452a993a7ec56893f1d3e41f44a14f4da8d624ea74fc94912861d74c2888d91d3e252472b985112423d3449498ad127e18ac4a188d90c02483c942894330a223644a489211e9a5d0cc56893f241e18acbf389431292395cc288601315a24fc315892911b25bfc57093b32d06516ab7fd13319a6250c4a48e5730a22484b7f8601129e62b449f894d254657bc65f8d392fee0eac31590b1190235344948be1225a31a467d8b6927f24a5480e93c11f7a4acc9b1964f29965544a478ee530524954a9b8b54a50b24ec9d9968328b53a7e4a38905108a1cac3e48e9eae87252472b892127622532b7fc9430eba49e443c894d2fee5bfa7a6d8ad127e18ac4a1985111b25f9c4a18f4d30a25d0cc56893f12921d7494289211282527cb7f89291cae33ecaf4985121822522af4d5e92c4231a45f098ad16d2250488b8bb51f563ef4571901d252a6064b2794cb127644cc4a186012bde32fc69c893f0c5642c4640920f1a9a25344a78f25048a334caa8948f1dca550487595c7075654dab10d45f22dd3b969a18ee52c4157a64a08949315a24fc93d8543271651248b795e92555588697b9620ae876144c56893f129224844a1875d1282527cb7f920f129262b44a09851127e25344a1875d293e5bfc122906526de24fa942d851129224a4c5692851276395cba181752a095d0e4a1936f127d4a16c2889412567250c4a4875d315a24fca4f927b28925f82b7fc94311b2251c48288450e565bfa7a6c949315a250449f9851293e250c46c88771e9a251c482872b0f924aca7a6c9491282517c4a1985110ee62b449f8941294e49e4a4f89490c56247448c875d1cae212c7a694bb2d264a14ba197371f36193c329853b2f5e471a875cbe12a82484cae3816f252d4ace95990eaaacf250430497af2acd5c7626c971ca567250c422929f107a4acc84a50eb928621147ee90eb108a1494400530f8fbe4c3ac28ce5730a14d5649f86fb26b5515613192e528aa3d149aa4e578922395c4a758519292252c4909851203e2532bd9c9490f922114bd9892912915ece969875d2b1547c68f89044b0a325244a19851108a34ec4a58c6919f662b45b4893f12822ed488b8fab2f661d74495892912422f847de8e67220e23a495c931128ee1f2488a958b30c23d24b8498192c22593caa094cb211e25346a68cd3244e523c91a923d1e76482c97c9579295e4bdcc1f8cbd048a3fb4946906521ce470c49e52b99cce31a4c568b691282445c5da8fab12925ecc4948be11f7a24844a7892b12861d74c288d3b129633ec49f87c9222a21747a497093032593ca65894d1a9a0e6c8318cd32572250473398511292250c3ae87c9108a562c4a690bb049241944a552b9997a5544a479235247a3cec90592f92af252bc97b983f2a82117cbe792e725724cac5ab928b2c2142ee4a189490eba21147b4893d217615ec8db4e6792925ecc490892917c224ac4a1875d1282445c5da98511a76252c6348cfb315a2da464087c9222a3d24b8498192c9e399c6a69229129a252c4a489430eba61443e488452b163bdc1249064a45332f4c309477315a24fc988955716d23eac5f08fbd29965844aa09343307e48a4a479235247a3cec90592f92af252bc66992f6b0c32da4945986116ad4a2eb389254b0c341f449f4e6798d262b45b48941222e2ed47d589492f6624a45f08fbd12861d74c2887c91e925c24c0c964f29962114ac58ef7049232046349557222a25243e489451242253c4958943108a34ec4a58cfb129a35341cd906319a6399c4a590651291399e65e9551291e48d491e8f3b24164be4abc94af25ee4f8c733986128c64a2c822813b07d661e27a4cf4925293bdec568943127e24f483e9851315a24fc4a589412f6625244958921127a250c3ae8ef72aea1f2446992d9108a3f748769593312e250429d98ad127e24f44a78943239a18ac88286512e5144164a198ad127e250449e862b2f5e441432a9728b12f59748224ef7b15a24fc49e894320fa25244a19851108a24ac49087c9315a24fc49e88d325b23bdc4a589490f92250449f894f239a625cbd79464b12f24fcc4b89489def3bdc82254659d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x55e4a5792f730de5504b088bb51cae5fdabdac94b073618acbda91332ac653dc9b88edeaccb34ec4a598512df262ac5f0894f129262b45b4893f2cca24f45aa912d1f7258d4b8493c125165894b278f0d29ca2534831839b1a9a566c4a28c812da2446472b8cd312921f2449e912d222e33ecbfb8bb52ace5844aa0942918d6234c96c8fdd2f5e5952a72cbe1315a2da4b328b551f7224fc49e912d2c6a4f04b8498ab25165894b278f0d0c565be44a7894b08ba61441538d3b222e0ddc67d893b15c6031c72b94e5223225346a6906307365fdc6698bb52b8e5504a668f65315a59944a489ff127e24f431588e92a225ec4bb6857b0b0a48449894f65990250a463586e725323d947f6952b06864c6418792e0ab3724fc37d891d123218ac47484f12b365444bd8935526a24a049a993130b9a6272970c3812e1553964a489ff1cae24ec06398ad2cca24fc49e87c90c565be44a7894b08ba61444a288e910ba54444a6839b0a5a5db4a72857b25c15996c2896f924d62532ba4d44102de5d22b7cc94720725be472b894123f624eaad6c94d1a9a418c86c56f9928e40e472b893b315a2da4b7c8b571f72251c94595ad12921f24b328905127a092488b8be1127e4ecc5da971f1292517c4a39115197a24ecc568b692df22d5c7dc98ab251656b47d98be12e1224f412493b31d6a593c6698d4d018e25243e4893f2cca527cc28940f315a24fc4a496652ce6251ca4f95c92c99503e4a28c812232503c7d28d3921164bb442396932e463e8ca53564d92925a4cbb6571faa825844988932b2e3d452665e98af19d2523c65e9843128e588cc57961f2292339a7d2c63b1f49420e841883b2c993a9e65e964f30de251c7a98e7b1d163a147539239314231aa845ccfb12924884c21908aaccb599481c8946a117422c97b9382accb395c4a796f9127a092449d9851018e252c2128053129a0e6c22f96052d8204fc7f696652bda61a4151918104be09bc0438fd507ca53c407150d999f62524c4296c727055be64a396f9207224eab7cd6f9119e18044a3890512921f24c56893f0c564364c56893f12925be44678947120a1f2431588472fce53649c095cf112a53da86cd0d90dce517c42397e729b2529cae784cf2cd1503ea078be1315a2da4571901d1d6a593c94a93f9274e251c88a8cbd315633eca66955130864bdcbc08f8919b6587c9a190a718d55be672b96f8ad930444b6456f9a3f6395c5da8d3b1296251cc5598ad127e44b488b8be116d2334c4a690631a9a5be44a5894d129e0e6c06398510492014c21292a9293a097c13790f52c0a117c95b8fd52d0e52ac04392cb06e6038ab7ccb551f724a2c8bc93a72c225c24aa096f93096251c2968949108e1f2488a8cbd19f624fca669551291e48d491e8f3b24164be4abc94af25ee60fcc218c6b19021d7483e951324765d0c7b45239997a251cad8923927b639eab43c0c72d0d4e0ea479382a16f49e41cd90b712954c5e49f894511d24c5ac55c94f091e62ac1d883b3081a5372c55d8ab315a24fcc0592c6ad93013c18996c8b157253cc2898ab28ea24f4b1f894ca8eb51d44a0894727de40e449d5475b0a262ac4a7848f129251d44a5894d2e7a570aa3ac947129262b449f985128ea31ac99498ab2232556c6409221222e44b488a8cbd129e123c5f08cfb16d225346a6973d20c62d546698fb9251655448bc97092c4a593caab93e325ee52bc7a59235203e2ed4b0895412686587c66d8f892abe483479d920b21c64cd4ae18d3aad7324fc37d91c32d71556ec55894930a2253c247955b315a48ec49f862b12925afc42e89470f92253c24792d2aab7252c4a6973d2b854b4e22f8fed2f9e439c9ad92e6b157253c2478949315a24fc4a2885d315624f40ba92d3315624f44a28949129e123cc56893f2d7e3d3a969c94125a6556ca2094c31276439c8418f190a7e1d9c9be58ab9292251442e89470f9251d44a7848f30a262b449f98ab128218ac3b388e9129a3f9c23b91d31fa64fbc0f3893b09e251ac89c90e722d23fb4a2090a1029e4714a61906d0806103c33893ad1c8a430a89cc945127e24ec27888e90ece44e4a9958ab928a25244a7848f315a24fcb5f862b11d248ecc558945315a48ec49f88e90c562524b5f885d128e1f244a7848f2a1d62ae4a58fed21ce470cb3f550f88be3fb4be790e72a1d535687f84f129aa405a89cc86509e244e2b8ac945127e23a45aa8b69248a5c5492a53db9d163a9aa3ac9490eba51d44a393db315625329edc94f30a262b449f848f27b64dbcc2893db059a51d44a3841720ae25329b7c94b129a0e9cb9e936ea7b762b44a08949127e25149ed987d12954f6ec56893f28ea251c4a7839f30164b1aa3ad47527b651d44a58601120a1cac46c88bd1dd14f6ec28893d083a014c9ed900d117a57baa3ac94f091e51d4c5689492dfe61cc45e88b3118622e499c92e5129e123c1cf87c9108a614449f927b2f665a7496c856d129a11dc218900b21ee57ac747867125ae37f43bb8f510c0a46f4a06938aa8eb5ecc49e52e5929e123c1cf89490f92614420b8845315a24fc49d80c725ca556c9d98189030e24f4a3a969928aa58c445992d9205a58e4822900d27fd4ce64a7848f2dfe25243e4884530a262b449f8945289a4b4c49e933909e2246448e967928d6) (ReplayFast.packedGroup 6 0x5ec47f0893f16d223a4b5f928d29ea4ee494592ef2e8a4af49739439262261ba8a5c94d1292248472b893d22960eb41d59138a2974ba449e89451292253412287671fca3d8c4a094c529f2476ca61976c9fc34ba41228949128a1d9c8ed94c32ed95c06b808e80a9f3217449f923b11d25afca7c92e6a27325144a48e5712424ba4a16902f2a9a09143b3906d29ba4c749e28f45227224fc9d988e9128242dc7f095109d9f1f244a44ed5a24a014ca584f31925225229e6cfc927994c9622f8f470b364c9479881ee9bfb250c26d8f74b0bf587cc2f8ea6a2ab6144b8b945cab3f24fc4a288e92b3d3b5e76b9155117e22dc6fe8ed51d9e452a7e8c087260607dc22a97870455456687386f71fd95e1e10a978712815dde8179776af2b5de449e979522b23f742fa8fd12c923c7a98ed0e70dba3fb2b35c9472cd6546440e931d236a40bcba950e3b0765d82b40c9430eba5a0290fd4c51216487c4a656f79e6639d2c35d86b1295544649f88e926b65444b7b54e3928a03c408794e2a1571eac3c7878d0f26426c40e90aaa66b38fc7328e6d12b1561ec0796a49f17530c2b88f8aab9f5d1480a4e8db0a24ba2868c94318d644649949220a833506478e572dae5a0c64868531f9f6a24fc5b4912d263d3976122893d28ba44c288bc0c72a115d8e91997451d3a5d8cb1a5681928e2114b4051b99cae24948dc56df91b21ec4b6f576197425bc4bb09346ad03252c4a1872b2d013b665d093f924664a54ba28b69127e24f45aa912d24aa3b627ddcfbb242e445c5d092329cd7117cb8b4e639cc639ac72e4e8b9d163a34ae7520daaf248329d2d227274a561ac07cb69301e24fa906d20d266a438c99952a39c563f2a9fad3f519a6336ac45c91d21f15b1ec4296c7291e52bc91a9579247a4be4999d20b1e77395c79d516b84be45aa753d6232a0f56c4a83961eb0df550491b517583b245d291bccbd2c9e486491b955130de4bdca578f4b248a55a47538f532666622a7f9cff3129d397672e8958b0a361444908948a4d73fdc17a56f98b0a40b2c55c59d0b06463282fc9450e6a417aa18c3812861479e4a791e72102123c89a8de9252d62b60319444b01f24f45aa980eb0a3614449489489e7b0dfc21084891e7961464a79851129262b449f98ab2df249ac4a092a3129a602c72b97f707565a0ca8a926b1282395c8fd5683ad0624ec029824906ee4ff40448f6f23ba038a951c94f24d62504b7c894b129a395c951526badf2253cc288949315a24fc935949f2ce624f495a945f250e395c4a693652d0e252443085430ac23d7cbce94490b2e5a6ab43c0c700a609241bb9686a56b253cb7c9673127a24ec4a680c7092254daa79c93f128a23a4a7989eb256959ce93598512df20ddc4a78949315a24fc3158601119e2534c0596732b76517c37397e7250e395c7e282492b4a4f0cbfc93652ac63c729c6cd39211559ce72b893b315a24fcb7c98ab24d62524c05894d119e1804315985106ee253ca2f86e72ce64e347e2894526ca5f9c1249687ad0e558cba457e78c56233cbf386e728be246448e94a128024764aef95550b22166433b86731e464b14b6b556381123dbc07680e2a9f324fc31591c3048a53e2ae5c85d2b9549aec2896f9129e25244a5926b2ac624f4acb8249129a4d948369064aac761449359119315a24fcab19665197e252c69d911717c22da48968cd327e63204ae38b551f7245e4b8493c1129a35347868e57315a24fcb7c89492ac661444a596653016253c4a6839b08ba0a9c1bb91452f9e1f7cb2a824501264f24bd08f5d06d239d2786cae124aa5894b278f0d2da2253cc56893f17c262acb7c8b551f7245e4831839b16d2495489697092c4a593c9e08f0d1cae18ac8968cfb2fee2ed4ab396112a8250a48458c6b25b644caae3d8512df2252c4a782a7084a4734ad153f39cae62b44a796f92ac649ac4a4894b129a0e6c22e91452f9e1f7c9f9526bb15a558c4a4945f250d558ec2896f92ac624f4935894caac762b457192951276031cb328cbf2df2253c4a5845d30a20a9c88b837731562f845b4893f225a18ac66995632b8e53ac5aa9255129a0e6c80e95412c222ed41228df501264f2437394ff2fee5efc73a848922fa0fa41b1842d292e501499e501d9296253c4a6839b20c635345b48ae3252a4f0449f912d203a2d5492a96252c9e3c3464091190c5611741538d3b21165ed479692f0ab8f558cc56893f30a262acb7c894b2cca24ec571894f054e34ec1bb8be1247653ac4a68d4d20c60e6cbda95c7176a395cbfb55c796d24a549e0893f225a40745aa92552c4a593c786923b12922174474876719a618ac65f911719f6571caa094cd2aa2523c91a923d1d8e482c97c9579295e4bdcc1f8c6b11a655d49db945f287a5dfc83e8ef327923c7c7078eef213553ae063894b08ba0a9c1bb824900a61094a758fe92aba47348df8e351fee6082ab1d8ad127e2524c2898ab2df2252cb328cd3225a2da457192952782407465f8d3b222e2f844a78cfb128a253491d90630736558c4a5894f315a24fcc5598512df225341cd89451276031c22e82a706ee0924029952f084a53ac81291892aba43cc7fa8191032e08ec98c83292b1e45d4833805b3151558e5aa92552c4a593c78692371a9a5ed4aa8948f246a48f4763920b25f2)) (q (ReplayFast.packedGroup 6 0x40e44a35165927a44b449f93ed02f606a40d597830f9227fc97493112986031c49d8861275a24844a7969d22ca4ba4490894f13fe4c44063893b2b1624745be8b7f0d261a64420912d127e24644a6989d1c394596a04829722ca394472d917eaf07251c7e59782a6233954490894f12522474974824530a2395c5bf8b7d278a08cc49f912d26564c443448683127a014c0c5818d29b6251c7ee87c92c5a24844a792e930a2091472b892904662df49e2893f225a24f40c594db128e06340298b7f2da63fb472089ff1cd64c0c4a5902f08aa56449bf92890e52440c8ca961929e20c34193826f1e9958b6b028f312c5a40bcbc789f903de2104b95562d928e44b449e959126fe4a24394962c9cab25244948e551292496c49e8e571e9d496e49e817525d2107492d902d20d946e63e487df128e0ddc9bb4e55a25a24fc5be81811cae4ba49a08e55128225248dc893b2dea09147e797992d3e150c8a1900516fe1a4c34c891d123259ec784895b1212502a72ad2e9048a395c9df50059292395c8029804a3734ba4a6891b9129d54a6490894e9cbb39acb02c93d1296581472e507b8126614449e8243129641ec23595272a524a0a9bbc94708c6024c9bb919d1caa388ca0452699caa4dda9b6d36d11a6551c4a150098c623d1480450058fb640144a789c112995a7e8f9886110ba24ec4a28269018e01a421a82cd2d3d3f6e0659252a01309148044df7928218246fb91c6a87b3d143138232b0bf2e84c2f50738f3641ca795c86109ca150c2df502d9bc6379c490894f210205d472b8de923be251c121892928b240e449d523b9bce53727e7d4c30dbe08ca929d2e924a624a44a45253a4a6251c9d88f311f9e534412280c7091e25144a482331fda4fbc7a290e712824d6cbd8923b1d0a59fa91dc94524763c8a929d3b11e623f3cc2894d1127e0914063848f128a2524231809329b63b6c929902d04663fb49f7818703123d149f390e712823f2c84091df1e564d6ca1e83771fb60a6c934974b06b6394c73a543d92823d140cd9125201a250c3aa88d92e3a50f48a8502d9e623f3cc2894d1127e4ec431394db24a6066c892900d205a250c36d900d119e3f12816c8d90db640b2929cf3124a6252482d8945091e48bc98783a712994c3e9879298a45f24944a452539292416c92993b1245e250c46c89450eaa6144a6d900d048a5b6c7988fcf29a224fc063848f23d608cc7f693ef03123d14873894121024d6cb8e8f3526b2242ca33543da87a495a82dd3b1245e250c46c82451f9e031c798848f128a252482d90c525124ddc19991ff1d3d48bec2880931f9e031c1228edb1e62123c4a2837701c63f54150922f1f9e0ddcc2884630126091476d8fd505423cc424789491cb20d6c19993e71252484a917d22f1c5208cc0c3818927ce3f6c8408fcb23622532714c9490eaa3b348ff9376a7633cc47e7893d2a8624a44a456f5a1ce1bd4a204e8da98615c49e252ebab324baa7e7cfcf12763a3481c89469d1b25144a4893b10ca3cc4746893f09e24ba4b7a848f27622532b7ac941129a0e9cb7a96bf258d3a369748949123a3cc445e8929118622cc45c8e8d08c606044a2893b10ca123ca6d809325d64f14a208245201a07cc4a080cd2986439c84094b51f964e4c3ef94131c52578ca6297ff29365954b8d94ed0a86579cbc3878b1e1640c48e38ee11da245748f291bb1e223b8a9dfd599277d3cc663f894519f625249749851174209147988be11cae2464490891d2296251c65f8463012625346a6954d0fbe0ccc42e96c312762b849fc923326d6476c9f680cd2986602c11c98a724c661dca0c8b6b21ce24f45aa8e7312822ed469c90932bce495474092bd2e8a40547be97611d2a6194c0695692c4661729b5d6c3127625144a4914b128e24849748e57129a553442e83331e621d9c49f980b251a4dac98e93fd0e6e24f49c588cf10f255bab61c9451292452c4a3892125d2614472b894d2a9a217466983330fbe35341228edb197e3cc45f08ba10ece31fc67d80c72d864ecca34931d127e2da44a08bb5127a23a4315912d216e3d5c98b923b23865ebc95e97152e8a4054899905f2a76584caa88f2328723cbcab49519315d452e72b8f3125d2452c49e959f1d9e252497489450ece211ca26559fa78a24fc4a288cf129255bc43c88770ece59329c5c945127621949c5514b9292395c79892e9128a1d9cae4914b119e567c4a489450ece530cbb6559fa78a24fcab788792c994e2e4a2876712764e2cacf514ba29625144a4876729865db28a5cb571f724ba4c288ba12466485c4a2894910ba452c6a6894d1d9e248472b8f3117c21d9c98e93c51ec254dc9fe893f16d256041d58e451c9223a49dc928b2bb24bbcba28fad2b9647ec23b893b295a473aae5d64f197a44546698c7f128a33ec4a48941176a5ec495e94392a8248dc9888e212c32572cc31921f2719452e4a68ecf1292248472b8f3125d2452cb3b894512923cc472b892110ba4ba4a16902f2e823b3c1228767119e44e41d58fe51ec62504a6294f923b659b4b6a94c32b1624ec87385432e02595289ccf311cae252476792e9227251a49fe97491e5249d4a618eacacef59dc5ab8fb925d261445d09233242e25144a4885d222a334c4a6954d1a9a2f843b38cfb1fca3d8c4a08bb5298a) (q (ReplayFast.packedGroup 6 0x251c9ea9794a99f533c1cc8e30addb5bb4c434de99bc637a4bc1523b9bca48ea781c2451e063b6ac28d85125d1482e172920a9d6f3adc4a35767aece4ba2a71c0f329c552063139480af5b0914bd64f2b8df63caa9b6c8cf26d93af67818ebca8333c0ca0c52c7adda4b1a872c37f21c937b66f6919c9d0b3a147455117848a445a6fec8471bf94e969d296e6af535ea44a450439e06410ac49d8932a51477eb7691deaed75daca94507ba0f64ba298ece57263945ae122916a9ea73c0ca934ff3adda3fcaaa6d6ed2a99540e7819502aba70e9cb7695d2a92b3c0ca4a54b3adda52ca834cf0320d14a66b769298aa0f541c7a94ea79d4e3d4a8f6cf0323d9536e78194da9f773eeca0e5145a91e39ea79dcae301ea2b8277dcf03174248cc7ab8efb16d142ae3c890aaa1c72e848715629ae8a3eb4b1450e588424392905c2e72e22439612b90e4aad72d5498f524ba4963cb4ab552f9aaf248f691a923d25f2482c79d4f03b0a24ba27ecd85125d1482eb76920aa41b5bb490656c7adda5b1a86cd6ed21b14526b769148a46f5bb491b508badda422aad6d6ed2b5954deb769536a3cf5bb48f358a7adda629abc0d6ed2f0162beb7698aead9f5bb4b67523dadda48f2a14d6ed285139eeb768e7aa41f5bb4907553fadda54fa80fd6ed203d4a5eb769296b0175bb4c05542dadda50b2739d6ed1ce55c3eb76970eabdb5bb4af64e39adda4a5aa5ad6ed29694e4eb769392a3a75bb48e95247ac3e5852b76c9211291583e244960eac2b334c88a9614a80f501cb764eb3a85e3aca8cecdeb1bde3b2abb3c10f02225d9ab65d28907725b2a804d2e9048a44c449f900927a144c6974863b0c5644c272ece5d127949a6934919caad755ac92357c59296117c1cf97c5127a05c4974893d04a238e2a5ed85125d13d467a8860b297a3f62a2bcf2d0cea3c847b5900d28ad61c61d3894b082e61c285fc947103242fab40d34330bd46e62e480e29d6f3f7475b8f229d7b09141db83b9053a4c0c78e5341929224a49a0526fa05e118c9378ebd2b214d069a0893f225a24f48dc894325d20914c288e571242253cb408921268224fc896893d16fe2df434191b91286395c781914524f23c5c48e891928b238dc0b791df128e6014b289590a8b324848dc8943268224fc896893d25d2091472b94592b663f3c49d920f2d3a251ab40c94b269a251cb4092e930a24d0449f912d127a252c09f824508be515ca04971716fa38dc0c6915505325a32b40d4591f9e5a7449d4f03a37223344a15145a37224844a7914508c6251c781845f0f925a028a2cf03268224fc896893d16fe2df434186892372250c974824530a2233448e8919228a251c395954903de515c7a391b3221d3c0e490894f268224fc896893d16fa4ba412298511cae40bc78b894d07560eb4781818b260651728a2c921129e4d0449f912d127a4ba4c288e5716fa536c0c5920f2b653c5e817891d2372250c3ae88cd1e2e24844a79341127e44b449e92e930a2395c5be914523a61f7ca62951b2826536c199818b29b9546e5bf8b7d0d061a244a189472e4a21143959651235a3f8c8da93892a3648929a0d341125225229a0d3412372250c4a492e91cae4f1406394c32d3a24ea9a0d2e9128e024c65f934116fe2df4bfa81c929124cec8dc8c6925fe61445d08f5722be091472b9799129233ec494892117c2253c7de94db2db6118c8ed8e2d018e03340658e4f20da24ec5708fcb292642049318e4b1c8e53bc8498f9126ee252c69c8d4b233e389cba28e5f06f65e9c7108e112c9e54047318f071f7e5e34a658faea6834d044908948a68346e44a192e9048a395c4a4892923b6031c06694c312766014b4e894726824a5a8dcd1b9129138de0bf81731c6e24fa8dcd2e9048a614472b89291242253c8dc93112e4e4ba4c2882451242253c8dc892913fe395c72a8e4d123224a448e89ff25d2091472b8b7f16fa44b434c8693127e476c0bd80c72b16510449d884104c262744a04e4d927a4f0c423958a9cab4c4472a8921129e24a497482451cae393498892e930a2091472a8921129e46e448c8929123a395c5bf8b7d26765b140ed95c12246014c49f8eab225a4cac9d88e6b010e48ec4a5818b031a536c0f7902f2b224dfc94487291e463cbc4d9918f1f0a5712797cf2f1242253c974824530a2021c0f7845508b640bc0fb94db1cae032c98e89291bbe379ca60932b2f322514b03885d05b60b747cf90231fa2098c13291e103f6420ca6a91f3070d393649e912d127e476c06680cb20da3fdc7268f312d2d5c9e4a3837726ee39349a08fcb1c0e53729a0c921129e4ba412298512db6536c4948e57282638b4715893d1ce651647e79441268253140fe893b21ce5c9c4a053b19fee4ec4b025311a5d261441228921129e46e44ff9311018e0334a61893b10c24eb48b2893f225a24f481c894726ee504c7e551659242253c9749311019a032c8b292631299459698894c31cae4ba449491652882439c063893b10c209844a0854322862df45bf933b127a1a64b8d8e992fea4e8448c891d13fe6014ac58f0912b624248185165a5d24c44063893b01960334490894f16fa45940c6893d225a24fc9f6817b20725e0a8b2d2e92622032c0668921129e2df48b292e92622031c49d8921129e61445be818b29b6) (ReplayFast.packedGroup 6 0x32f4a8992452cd64d2c97c5395a7ee25243e48943278240d45f0875d119a46b4a5e8ba125d2569c5718ae110c25a742d88e57123224749ca901f1d1a25045da8f4928a540d64948948ab4f4fdc4a487c912861d7442292e92b1609149a094bd174237f4ad3969b127a2d5c49d8fb5206a539c8d053c1a7825aac4a1894927ee21143ae87c925d20914ac58e5723b54f0663493f712921f244a1875d1e922da49e094bd17423d5cba2921b127e34ec422911519a65bac22f8cfb25d20e6c72b8929203e2f844a08bb526820914ac58ff32c9e4af4119928d29964aec63493f712921f244a1875d1e922da49e094bd17423d5cba2921b12522f84b2794cb0736117c72b8ff3108a4ba4ac59341203e2ed44a08d3b222a4c8cbd8893d16ae39aca9b93fd251632f472291a1248a4624c1f83e9221656b295dcc812aae4aec46995a316aa4a2c8d093a52686523cc2f8cbd0126624ca6d96db068a0cd426d9419201a3d649b48dfb2e3a4d4c07197870a76175c7d852bba97a2e847ab974517c2593caab839b08be474c23993c12436532caf6901f176a4af47f992e9048a4d0469d93f7222a5bac49e8b571cd654dc9fe928b197a39148d092bb2e6259649a1932f2c3e56b2c2fd3f7222a334c95d985f25ee58549fa96ecab4709141198ff31cd64ff40ca8e452b45442e884910aadd72524a5e8ba127ee4ba44a28c7f0ece5bac991980920021f2488a885d127a2d5c72b8be129f254dc7dc901f2b664d049e88d3b1cba32f49198941176a56045b48f4918d25ec4a7992bd25165d1488394392de2609c922956924ce4d0ca8395acadd725244a2876727ee5baca61976cadd75bac9748949297a250ca7c8e5d128a395cc24d3f70f924ba4122845f0736407c8e98fed0466476c4a094c521ce3d14a8854f9a5d225244a294bd1fb6494c735893d1cae4fdc3e492e9048a117c1cd901f23a6476c4a094c529f15bae4948948a647252422f93f70736602480087c91cae407c122931d1282476c11997cf127e18eca88507b81260ddc0714ed58eba3b529e8d3d1125225229e8d2e912964f444a1893d20f605a41288e57264624ec9e2894929865a7283dc94720f64fda913d2272dd64454c24582b92822edcc15503797423a8481b91f69ea709147a953f792924fdc49e8fd911a63fc44a589471c56117472b92e9297a24a44ff8919123a024c12294db292a3d4cc4994dd201a41b47a28fed23b638fc49f971d239a474c0fe8e651cda25049058e0124b24e3c79c8ff9260e4c947b594bb0b2a19c479197872dad380690592e9125209147f8894b128e38ac0498f531cae624ca6e8fd913fe4fdc49e906d23b624fc8e691df1bf63804703845d2ed61f7c7f694db201a525478188d32b9e038cbf09121294a5be4712893b251246a49ab8eb301e64f24729900ea41738ac49492e91cae3fc44a58947312609140498f5320da3fb422e8fd9239a474c73694951cca53748ef8dfb1c0e38fcae78377054e482c9e480e31cc20bd27ecd5cf1fe2252c4a38e2b08ba4ba44a18fd906ee0a9c9e4925f048a3c0c1678e232799573e7158ff1129647344a4892917c24fdc5aa8fb91c5652f45d09233127a395c97482451fe2252c4a3989301263d4c83691db22f25d14b2795cf128a24fca6e8f45263a5edc7f6845d292a4d044ff8c7f1a7632fcbb591d30fbe53140fe885d12822ed482f935b2e2a4af4a1c91332d4a55a4c218ea72b5938aea9489489fe33fc4a948948adf31624b7c4ff19fe224a44a451079f5a58a48839220a8873fdca21525f928e024c1228f531f96497a7f8cff11cae251c71583332a9a2532715c94725d2395c715893f1a9a09148ed80c71276150c4a4886117c261445d093f716aa3ee4919934116d658d47d697452c9e2b8492a91a1299a032c92994c3019a118c0498cfb29b632fc83698a327da50647168bb504725bd469c98052f5e4914b8d8f052286334cb2a97ff293650e4760879b2ad23204b2b96231d4e610cad591449fe338ac9748e57048a24fc8ed80cb24a625047f898a29c57395c9fb8b551f72251cc288ba12466118c974809319f62524a6d8f03048a4d045f0893d197e25346a6980b2a9a4f14119823706660cd45b491791c563c7492997451f5a37ec703964f2f8e2f849fb8b551f72251cc288ba1246624f49748e571292602c9e291792e8a593c1228233129a553419a94db1c560ccc7d6925319a61f7c4ff900d1e0632fc70f957312822ed4bf08ae3263e603ca66893d119e18acb8e89491a9a247448c8e5719f64ba47b59633109660dc33886770b1241bcaa8946322e23204a234e1f928e395c4a4894d2a9a1f7c4ff97e112755f1e4a18c6b06ee532c07197c71c3e3cec9808fd51f924c7c92a979d127649ccc1f908f0a72150c69c941b305e51c2a23d44725f355a4c5753f7928e4fdc72b8edb1cae4be4974894727ee094449f91db019a629c4a64edb929a602ca9b53f792522522979c94728263f2c9798f1ca8e332fcad894712d4656aca5793f6a5f354a44a453f7a7ee4be2bc1d28b21c5621eb529341248952963ae94a49c6352bc9065751aea224a44a45795aa82422aba8c94125d247ec81c893ab1474f1413080cb31455ddebbb91d2a2cf014c12889471bd2024c1bb941322cd4bce97980c30116118c9349750a7ab)))) (q (q (ReplayFast.packedGroup 6 0x492e12292e8b0b723a43cd84ef0f3a616c97d553f9a9a55e46698cdb222a5854a9f920d24965b3aab5d56b127960665da894116d224fcc0c8e9d2c8e58d2b40cba123425a02a19d80b258d487eb2a921f2f9e50cc4a54deda3e621846f6893ab0d72d547dc93412c6950a672b9428af072d547dc8ba1246624f48bc9745127e44b45b4978327ed5ab688a96acb10b60fcc42522799a6489ab63d3432c3e610cb635671a7ee59c494a56279cae24a411b5175809a04448ba539fa73e50dc046821d2c4d439688a9884b0eb250c3ae987527ed4e569ca894907364394c35845f25d258ecacb92fd2ece044c08a94b9125657b297ed3f720724bf44a494bd174238645b48f5715c64a54ba2915f23163f5465e93952b2e4ba406390e51cba09141cd8d3b2dd644649fb911519a6418c5da92bd2ee243949748949297a4e5472e8e19127e565cb7596c90cf2017c6f58f3d23163f5480480c7073661ac9fb87c908be211cc2491b52cf647cc80b8ecb05965dac70b8ffb2fe65c32bb8d7711d423b64c0796a5243261246408d4d211546d697485850b12160c8da92892d82470279ece1916d2462c7ea8cbd129252f49ca959725d2031c1cd845f2c76439472e8f3d1a765bac88c8cd327ee418c40f88191e422b8cc248c8121c6395c80f50e3a1c649545aa813f20863bfca1296c907ca0f9c0e9943127b9438ea5e8ba116d23d5c57192952e8a457c9a090e3243260ec9fb911512822ed488498871a9a422ac24c9290922612297ece57203d3c8681c93f69c334fdc81c9395297a0e6c872986b2316117cacb96eb00d2386479092e92d92071c97e80c71e7a521c1c098231cae474a70cd2e9018e09149fb89490f923864423969b1f0d462e6f78df323165bac4a494bd272a0e6c872986b08be4fac09b92e9292a021c7fb8ba1048a5dc45aa8fb9246640347ea8cbd2b2e4024b1d90691cba34ec88c93f7222a1f246699063108e5a6c88e80dd15c649cc7da984f1ff24c8c5f0914119025d547d6843b263e3534845518ba7ee4e5415196eb07d20acc8c5881f1bde2524a5e839b21ca61ac22f8df327d64034aa3841f25d20914bb88e5d26da3ccc7ea95972012031cb1d90691e7a1f240f18e69108e5a6c7b58fc527ee252497493952b2e031c1cd845f1be6211c3e4969b2dd60acc151963b20d239a41f4918b1faa39dc71f820d29d244ac1b690611ff6385cbb54fc5a9e2256407183811f8a521c2c4859b0b2a1ba449f967b235e54349a98f131f62423429d946112813f56a5e93952b2e4ba406396eb0736117cb1d906921ca3cf4122986b054e5b6c7ea907b009212449104fd5aece044c08a8fd5083e5a9c4ac5597a7ee40e449d50e5929227fc872563b891a11cc8e950699e7a117cb8890692c76525279fc26f091a11cc79f50e5929224a487257bd82220494bde52218736024c7a99296a1cb25249fb88471cae5bac9ca911925d24394635932924424fdc4a487c925d2562c9ca8f3d2dd652f422f839b1cae5dac8e9984908e624f4acb8e6b23da4ff402984251fee5c447229102a443320491093a927ee25243e4958b1df62f841229341222a334ca5e845f174233ec1cd901f046e474c11993c512822ed449f8b691fe62524a5e92e9048a44c4bf7891d1e7a4d049fb9115174233ec21283b5083e24f45aa94db20d24cd46a689191f724a2c65e8f372c6a589487191a1248a511a7f9cff3053a0a8c15383b922aa32f40f7893d16aa55447a38fb925163e4c6a696352ec6438c8d0924510325624c574ff3a5d252f49e28b690736117c8e984731fe65bac9ca911918d64ca49108efb17c24d049fb911519a62e8467d906328223534aab8f3d1cd647b49e196caaaaf2d547dc928b2c6a589487191a12aae4d0c9d2983325ee5e04b0a961f197a024c19a8f5328864a5aa23d551288d504679e893d2b2e39ac8f696cb80a63fdcb889102a7534fdc4a487c925d2562c12290e5297a117c444887710f222349d496cb282207bc49e83b5264a2524a5e939527ee1f24996893b25d2117ca088b55127a2b8c12297cb292a3534ac58f3d2dd62e8467d839b20c6320472b8cd3223231ac974932917c23bec7da97452c9e532caab9227048a4fdc88a8237046657b49e28e3f04de4c7c9d59343220260cc70392f723be491cbc053259cae6122923ccbd248d43969ca93f712921f24b75845f25d20e6c422872b1cae24a448c891d21ca0914ac58ff3046e474caf693c508e624fc8989325129224a49fb87c9108a4ba4ac594bd1cae4f1449f9395048a44c41cd845f203e2504be788cd2dd620e4b4d85850b1224ecc2a97c1062a4e2498194db03de509474280db2b4a5ce2992d18d2d3a47cc42c893b04be4eac9928f392fde608ca7888892e160d0c40f9046a64b0e6c4a494bd2bda117c8e984732dd64e5497490e5048a08dc49d825f27564f1449f913127ee1cac3e4932531164ba49e2893f27ee1cac0438f8301ba036cbc795a5260d622ea08930731165e3cab655a5ab4a4f0c2128ebd24d54e569ca93f712921f244a1875d108a4ba4ac593c1206a3bec5f0824526823dd446691ad0e5631a488a8cd32dd652f422f8ba119f6395c48c891d263a407c9e28941176a24fc5b48f49251a5d14855964f190258a46a6908f274a37f42cc893d16ae04fc9a6928b2a06) (ReplayFast.packedGroup 6 0x4174b6352a39cae3d4c951824317c2492c4a494bd17424efc49d8ae32a86484c9fc92e927ee18ec0b49233119a1d7476a80c723f644543e48845129a353476d8f49255225045da9395197a5c9466997451f5a097c137891d257a34e4b27954522325fbc9df8ae3129252f49518f531276550c12192130c764ba476d80c7249605cc0b491fb12822ed45d093f924664fdc3e4875d1e925d1495e954522322f84b27894d272a34e448e92a904de097c8738fad19a65c9465e8d4d108a4454b07816f24f257b4ac8924b10f221dc93c8949128224749fb872b108a1f2485588e9255e615448c8e931d523c7c9288f931d5e3ac48178edd2f9e5c0cc2d91d6ab233204ac893ab12921f249258f271fee3c7415a94fb085a446ca7883812e16207cb245591a00e564440c881d1e82492ca1c93b52f2956466409119272a34e465e894927ee2114974924b297a56447c9902f120622147a38d5d03de1344845818b30aa5504b6497ccafdf5fbc8588919190243e488995412116356c6ae90ad219e0fc4a789116a1f325243e4924b21f23f8cc558f92aa8b2524925894524a642c47939545200d4efe9df8f531db64a8a9dfd039128d4a8e7a9894925464ba49df818927ee1f2442297831ea64ba412292a3019a395c11b90e712924efc0c493f70f921d74925893d0c7625346ef9253232601246f08ff723f62504c578f0320f65e9485594e2b15f3d4c49e924b2546377c92992e9048a03349df818927ee236431d894d1cae08dca5e91fb1282439c5f08b551f72464c8bc934117422da494591a124665d14b278fad197a62bc9ad88e92bf65b7ac57d1fb12824fdc88a8b552516334cc575783ad3624ea9dfcde31bc2395ca6e52a3a5d2395c4a492a3128e21143e49115197a52f45d08b551f7248cc925893d11b23d4c9a08be1277e1d744a68d4d2b164e549e28d3916d259c4bc1928b1f5a60ecc1394cd19a65544c178cd3129252f47a98947108a1f243ae958b278a59c49a08ba116aa2da4945983b17c2609c7dc92331f5a3fb48739783127a18ac88a8cbd2496236493c887710f24cb449d826312824424c57582faade62bcc179148a2134d6cb6f58afa99a55444a28c81223225349ca8d391a9a24f4315934117c2492c4a494bd174233ecc57908b1ab63574a0f88ad221255a49228bb523f64a6a9dfc9492546251c3e4893d1ea6492caf9894d074e5c3c9df8941243e24eca689531018e3d140c38fed29ea097c137935d129a3d4c1d38949243e24eca9893bf1282031ca7a8f4529a2492c95189470e5621143e4893d21fe404442e935b2f6213a4791535da6ba5b7c4a282cd275624748ea843129f619dc339867524623f74ac8909b10b25e3a8eac945059a53444a487c9249647548eb860b263653ec91882b51e3a3c9c83b943b2aa55b7e92589470e56252442287c90eaa2174bd896df1e473c8c75b926f2f9d404690f893b1ea625240638fed04de097c4a695311e8a4efc4a0970f2be64a8c4a388450f92492c4a282cd08624eaca7d9011246247cc84d8819103a5ce42c4967aa43f4efc4a0894d074e252495189470f923d4c122893d1cd64f14a1e921f103220749a988b92d714efe4a683a724964a8c4a3872b129221143e48f53048a24f446c91fb277e11dc80f893b23a640bc93790bf2b224d4c7c58e6b287a3a742728ed71fb93a7645c91d69cd72524a61969c9f1709144a490e71f165a72951cf53048a536c72b954d929a602caa692a304653d4e4948948a1e3123c13190f0a26b44d46f191e6a0ef1d744a45831928631acc185149a49633ec4a28c81223245228bac05f2d9245d483b524b929252f44a592e924963d4c49e8e6b1d3a5f1481692829d3b252c9ca894c9ea73d4c74e894d21be252c9ca92e9091e060491d94ce9ea725344a59395091e3d4c49489489ea725244a6894b203e25049ca83a708be5f3c49f8f53128e1f24974862b2d565afca7a9510ad572f84b558c6b297a25344a5901f176a2e845b48f57127e44b48318e9d272a35347a98947222a334c65e92e91a7633ec4a28c812c7e43445aa986b2aa24a2cba292bd291e46849a39681246a610cb0a96a31c615aaeb558949129a252c80f894125d224fc9ca875d1ea6251c42287c92b1653d4925943d074e117cbe78f4917c2568c1198b55129252f45d08b691eae5d14b278f53128e21145da8941127e44b44a5894d20c63a749ca8d4d0f9244546698cbd25d234ec67d928b2a22103c8d09245190258a4c2195512d5a523ca579235241a5854753956930ca5e7c9e598711e5a37b494e85832cf53a767a98cbd128e492c4a494bd1296117c9748d3b174233ec4a18c69108a3a74b238be1268258d41cf848f2966474cad19115298a2d54b1d87df1f7225045da92331f763ef4854893f16d245e4ba2894d1a9a593c83194cb307e6214b56875d0c564a2ca4794af2b1648d4a7a920d2a2258544a28c812d0142a68ed90a92b1558ee4a59635091e407c4a6563592964e544a656479252252274ec9491d3a15844a18f532d3a251aad1cf53128e25243e4884525d2252ca5e95a30eba562a74ed2e912762b8c74e96cf12522522b67d4bd17425b3a74ec94b272a2532b67cbe12a865344ab54f53929224a44a58f53272a25327a9c94b25d2024c7a9845f073e52cc963833320d9)) (q (ReplayFast.packedGroup 6 0x52f45d08b691eae2b8c94a97452c9e423c4a19329299644649138cfb19a6251c88a8cbd307e4bdca578f4b0f92492c4238e850186550cc188c8121e24fbc2478245176a5304119980f04be09bc201894d3062123c67d92a3128644647a78c6b2686587cb0a82cd1bca377caf9924b2e1e4eac8808ebd1a72592c8018d4d2a7e4834ab493cb28354a5e4a28de51bbe60c4247894d074e4a5cae489469f2725244a387c92496211c742893d0ad616142c1858924763e4c31d8819296d57264a4885d127a492c3b395c9119e5ea4b2685f52df143c64948948aa872524c1889292a853d3e7a790f1129260c449d893d1252550a878d0f125d2251c7a78ae3127660c49518943249652f45d0824529a25b3c06391ef01263c0c1bb929512822ed495e9051301e5a945e6979f27965de4b7b97aca0a34a8c4a1894706ee031ca5e8de93062123c828916725e603c49b050f1a1e225243e49831091e44b47a78ae312764a8c4a1924b297a2e84423894d25d20e9caf9824529a25b3c063943d16d24a54371963f16aa5de492a983b2bf20b3479f88cf2ba62ed4c4394392c365cb4bd8804f2f7a37b48ba907b26f64f52afcd24b1292251492995f91bbe37948ef967eac7f60c49518943129258fc4a287671d99574ec18848f2ba65dda878cf4f15c624ecc1894bd174225048788b551f6a60acb0e8be0aeef251c4a48847127a189cc18924b074e11dc46797769e9f3d3cc055527a97a024ca938e389e9f15844a4580bb016252443097a8b017602c9748f4f127a60c42479159048a251cb6d94d123ce5cec4a091efa3de44d2b9dc4f13062123ca1e8949129a5cec9aa83a721326014bd797fea3cf60c4b6d94d11e064a8c4a18377012609147a78945315a479c4a08bb51f724f2c7958def1ce93cae4a48f2b2c353ee649e8b551f7245e44a494bd17424af4aa0892917c15b6ea6d900d129252f412296db2546250c1bb80933062123c7a7893d287a4564430924b15c23ff42a190bd29da41e487f91b9288a449402793932b0653140ff88cf238e193c8ad4ffd96aa3ed45d08941176e3ff497592bd2b0d3d3e4a49831091e24a47a7580bb0165664974580b928a602c974926901964ba2934c949297a1f7c3e4894708c6024c951894306ee49a4a118de9272e60c4abd956b285e0eccbb5556b95c225243ee87d90f924a8c4a194bd1bd260c49258ba1127a2d54ab58fb52de660ac73c9449200e5204794848f29b95666acc8941018e4ab2accd599255a031c9745599ab3260c4a5e8ba130565f24247981127de54b49425811959a604483896e0ab3356645f04f2b8b863caaabdc09304a255eca03580bab322524430980b2cf6211c4a35831b0624fdc81c893ab0632524c18893d12524e542488edaa72b25349ca8d3919f625244948be1306224f497492c92ce24d04a5e8ba116ae4fdc5b4928b234244549518c6b1f7248ccba2964f2652533465e9885291e60fc90b8d4d0f92492c42390cf247a55e4b5694aea42f4a8c635894325d24ca44a4892917c252f45d0983116ae3ee4919893d259259c4ba2964f26824fdc5b4928b23425334063921700a6583c4a693951a7209146a691151bd637cc9e5808d021e542481c907b06e632f4c1f91fb1e7e40dc9e58deb25d2252449480c7272a34e49a08be1297a2e8479f94ff176a4914ab495b121b24e7ca1b81e52ca6062c8b5503783ee40dc10e95b1286e43628fdc94912522f84b389341297a2e848d093f7222a4ba49258cfb0922334c8fd8bb5246d60c697489491252091495189433062602ca6d8377283e55bcaae80491cae5532ab7d56f128a507c951894325d260c41bb894912523c0ca6d80933016091473a8fc905424344029819d231d43469748949297a60c4951894319a62534ab7894505663204868911927ee40e45718847283e439449494db201a602c77d924b119e4e5469c8d4d17c21f246358ba119f62d54b7c8fb52cf65d148f9964f2e9e55aca14541fa7ee40e449d50e5a7ee43949258d5b1aba507c951894325d260c41bb894912523c0ca5e80933016118c31588cf048a39d46f5955d2722014ca2b50e5a07224eac18ce5727ee4ba4c1880c7207224eac18ccbd249625349ca8d3925d225244948d4d17c24fdc3e492a318d6250c99494bd174233ec77d93c52ce25d14b2794cb108e3a1481c893b23f62ed495e956f128a320488c983121ca523c66996ad1cf652bcb0f9579268648f4aa093cb219d55be92588cf27ee25243b3956f2b9221e4b2652a3a496252495194b1127a3d4c6fe93f69ea73d4c24792a325420914a58920f046606247358947127a492c83b92929cd73d4c95192a1048a5534a6d520fa41e4a8c95080c71cd624ea907d20f128d52c67a992a325422524a5e94b1091e5c840ba8f4f127648ec066902d1e3a504c7358946a9633d4ca588e571db552c695192a11ea625243ae93f70f922114ac5924b119a52c494f872b30ea5a6c47492af0f56395c98e8e93278a4a3497d8f271dda494c3c990a4ad3732f44a693951a723d4c95192a112921d749fb87c9108a562c77d924b119a52c494f8d4d222a31a45f094bd174233ec4a28c811bfa5a6c74297230b3216145ab893b15c64a7472b931d12322474a898f93231a45c47dc8fb52cda47ecad39819100e2014b14964f1bee) (q (ReplayFast.packedGroup 4 0x38b47e59279201a0ddc7818245129252f423196272496530c0658e4f20da031c7238e4b12765d2cbbd8fc928fe57443f487eb2e995746ae8976f2cf539ce9fb92e9129260c449f8e57278a39cc94c97512986031ca6287df1276595443087ef2cf53f6ec18893f24964ba47ed8e572789589ec18893f2496117cb13894727ee0e7c96392a127be52cc19a9252a58f4b1cb1393f72a4e251a963d831127e4b1c0328ddf2c4e4fdc6f0912f1bf206146f193df287e4a82963d24b1bbe494a6fccddf2496494c6fc962727ee60c49ef893e9bf3589c9fb92a11bf20e7c4a4894712524b1ab13d2e9129260c481c893b127e091406382692c4d60c6c189543207224eac18d2e9128e60c44a683a72e0a50caaa1d2e93062534497495433062123ca989297018e3fb407e903930624a8c4a189471bd25242aa1c9291291549e122848f073e549a94bd29717c224a44a45297a52e550c4a69831091e25149518943018e0b34af984311e7e5c3c87895311fda4f9c12f960aaa874a5c4a4954330624a8c4a1924b018e494cc5690812b9224a496355c9ab92251a94bd543252e37946ef8f2708c63f2c248942d12993c9e79389492a8624f4c1889470f92211c7a7848f1f2654d4bb687632aee1e5495f80c3263a41647a8894c9e9f4a8c6358f4f1292) (ReplayFast.packedGroup 3 0x9492a5260c44948948b06360c449f894925d2250c95093f7091e4f143ae923b108a562a91dd3f7091e4ba44a18949306224fc950818124764f1406690810eba534449d894725321f7cbf0558b8f92562a9fbd2e92542250cc18893f12924fdc72b93c52986031cb4e893aa5d3395cc1892e9127e4f14063893b1fb640e44a34fdba5d23f6c73982cd306224fc0c0848f1292118c049952d29a257cca4a9193278a48eca20894112764e4ca6194b521ce09aca6287df2e22526cb2a92311006202488890732e3539ce7ed9831127e4ba49fb82451ce6536c72b91daa9b760c449f919329b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000800000000000002000000000000000044000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000800000000000002000000000000000044000000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000800000000000002000000000000000044000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 90, 157, 215, 230, 235, 251] 0x800084000800000000000002000000000000000044000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
