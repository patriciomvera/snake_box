import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1021fc3e879) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd7da834e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1c23745089d)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x130830)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x73)) (.fork (leaf 0x13a25449885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xec5d1254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbfd7823a)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x11662526c)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1922a444885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xe05b9370)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xb4d622c2)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1338b6)) (leaf 0x1c2364688a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d8aa)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13a8c4)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 11 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 17 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 1 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 33 1 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x14a25446885) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xdc5b124a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3b46e8cd)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x106605408)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf1ddc256)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc6585308)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x11d633270)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x19a2b446885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce12423807) (leaf 0xe65c5250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11c888)) (leaf 0x1722a452829)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x110e1a268)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ba2744d88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfb5ef25c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x123816)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x129e4c276)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 24 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f23dc74879)) (.fork (leaf 0x14621c42883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd9dac356)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23d45c8b5)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x131832)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1aa2744a885) (leaf 0x14b866))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12b8a6)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc2d7e23c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x119e2c26e)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x15623c45883) (leaf 0x143856))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe35bf24e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xb7d68236)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10de14266)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xa213424845)) (.fork (leaf 0x1762744d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf8dea25a)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd0d9a244)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13b846)) (leaf 0x400788ee1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 11 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x14e23c43883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xde5b524c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xb255d2b8)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x108e0a264)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e25c49817) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf45e13c0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc9d8c240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x139842)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x5b036)) (.fork (leaf 0x1a626c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe8dca252)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x113e2026a)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x15a29446885)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x12f82e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xd55a3344)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x12c6514a0)) (leaf 0x1161f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 19 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(prev h 35 4 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1021f43c841) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd8daa352)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1822e4588a9)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1025fd260)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2744c895) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeddd4254)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11e80c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x11862926c)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12789e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6d662ca)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10ce12266)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x15229c14827)) (.fork (leaf 0x1762744d893) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf7de825a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xcf597242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x125643274)) (leaf 0x1e23bc748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13f84e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xdd5b324a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb0559232)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10760740c)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf35df258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc8589310)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x11ee36270)) (leaf 0x1e23b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x42004)) (.fork (leaf 0x1a625c4a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe7dc8250)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbbd70238)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1358ba)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xfc5f125c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd45a1340)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13c848)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 0 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 10 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23d45c879)) (.fork (leaf 0x14621441803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3ec5f8bb)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x10aa13) (leaf 0x105603404)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x9211404805)) (.fork (leaf 0x115195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc458123c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x11be3026e)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15a2744888d) (leaf 0x146685286))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb956b2d4)) (leaf 0x1d22e4548a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134838)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1422744d88d) (leaf 0x158880))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12e8ac)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd259d244)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x128e4a276)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 5 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15226444887) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdf5b736c)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x11a884)) (leaf 0x15229442825)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10a60d264)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1322540c815)) (.fork (leaf 0x13225c44819) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf55e33c4)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xcbd90240)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12263d272)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc3)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1478de))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xeadce252)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x11d88a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x114e22442)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1d232454889)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfedf625e)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc3c861) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd85a9350)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1722d4548a5)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1015fb260)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x7c078)) (.fork (leaf 0x16a25449885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xecdd23a2)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x11762726c)) (leaf 0x1e23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15226448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe0dba372)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xb5d642c6)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x10c611266)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c628c31823)) (.fork (leaf 0x1722844c819) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf75e725a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xce595242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x124e42274)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 11 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 1 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 33 3 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3105209411821441004) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x119802)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x106e0640a)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf25dd3b8)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc758730c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11de34466)) (leaf 0x1fa3c47686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbb56f238)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x111e1c268)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1021f43c875)) (.fork (leaf 0x1422744a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0xc216424819) (leaf 0xfbdf025c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd3da0246)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x12a64d276)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 24 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 18 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23d4748d9)) (.fork (leaf 0x14624c42883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12589a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1f23dc5c8b7)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x104e02262)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1201c02803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf05d9256)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc3d8023c)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x10c177) (leaf 0x11ae2e26e)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2744688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xb85692d0)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xf21a42c849)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf95eb3d4)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd1d9c244)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x128649276)) (leaf 0x400788ee1d83a058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 2 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 34 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13222443885) (leaf 0x140850))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xdedb636a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xb355f2bc)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10960b264)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a624c29813)) (.fork (leaf 0x13225c4a889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf4de23c2)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xcad8e240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12163b272)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x60040)) (.fork (leaf 0x1a626c49883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xbdd742e6)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x114621440)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x16a2944a885)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf61742d853) (leaf 0xfddf425e)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 25 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 19 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1021e430841) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab354)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1e23b4588ad)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1035ff260)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1aa2644a885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xeedd63aa)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc1d7c23c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x11e23445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe25bd24e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x11b886)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10d613266)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762744d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf85e925a)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x126645274)) (leaf 0x1e23b4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x11e22443883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x12681c)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb155b2b4)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1328b4)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x12223c0880f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf3de03be)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x120890)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x11fe38270)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5602c)) (.fork (leaf 0x1a625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x129822)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xbc571238)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x11361f26a)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x15229444885)) (.fork (leaf 0x13a2544681d) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xfcdf225c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd4da2342)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x12be50278)) (leaf 0x1fa3d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 19 3 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 3 4 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 10 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23a45c879)) (.fork (leaf 0x18a23442883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdbdb024a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1c2374688cd)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x105e04406)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x9a11406805)) (.fork (leaf 0x13e2644b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf15db256)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xc4d82302)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x138840)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x19a27446885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe5dc4250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba56d2d8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10fe18268)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c2d853)) (.fork (leaf 0x13a26c4a88d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfadee25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd2d9e244)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x12964b276)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 24 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15226444885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18220420831) (leaf 0xdfdb836e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13225c0c817)) (.fork (leaf 0x1b22644a889) (leaf 0x153876))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf5de43c6)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x121892)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12363f272)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x6604c)) (.fork (leaf 0x13225449885) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12a824)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbed7623a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x115623444)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1822e450899)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xffdf825e)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd75a7248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12de544a6)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 19 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 11 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc3e841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xd85a9248)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1622b4548a5)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1308b0)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf3)) (.fork (leaf 0x16a2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xecdd2254)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc057923a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)) (leaf 0x1e23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x15222442809) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe0dba24c)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb55632c4)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10be10266)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1422741081d)) (.fork (leaf 0x14226444819) (leaf 0x154878))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf6de625a)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xcdd94242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x124641274)) (leaf 0x1e23bc768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 1 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 26 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 33 2 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3105209411822042804) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xdc5b1360)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6e8db)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x106e06262)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb21240c809)) (.fork (leaf 0x13225c49817) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf1ddc3b6)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc6d8630a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x11de34270)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15a2344280d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbad6e238)) (leaf 0x15229444829)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x11161b268)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1d638c35863)) (.fork (leaf 0x1ba2744d81d) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x123896)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x129e4c496)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 18 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f23dc5c879)) (.fork (leaf 0x14622c42883) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12581a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1822fc5c8b7)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1318b2)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13a25442815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xefdd8256)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc357f2fc)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x106a0b) (leaf 0x11a62d26e)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a23445885) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18a19424845) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xb8569236)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10de14426)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19231c24847)) (.fork (leaf 0x17626c4981b) (leaf 0x15787e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf8dea3d2)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd159b244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13b8c6)) (leaf 0x400788ee1d834058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3185309611021c41006) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xdedb624c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x108e0a412)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x151872))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf4de2258)) (leaf 0x1b232444849))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xca58d240)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x120e3a272)) (leaf 0x1e23bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x5d03a)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xbd5732e4)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x11462126a)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x19a31446885)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12f8ae)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd5da4246)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x12ce52278)) (leaf 0x1181f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 25 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1021f430841) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd95ab248)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e23a4588a9)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x102dfe260)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2644a885) (leaf 0x14a864))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee5d5254)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11e88c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x118e2a26c)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1922a444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe1dbc24e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10ce12422)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x15a2ac1682b)) (.fork (leaf 0x13a26c4981b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf7de83ce)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x122814)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x125e44274)) (leaf 0x1e23b4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdd5b3364)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb0d5a2b2)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xea19431845) (leaf 0x132834)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xda1341680d)) (.fork (leaf 0x16e2644b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf3de0258)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x120810)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x11f637270)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4e01c)) (.fork (leaf 0x1a626c4a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424847) (leaf 0xe7dc838e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xbbd702de)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x112e1e26a)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13225444885)) (.fork (leaf 0x1ba2744a88d) (leaf 0x2bf))) (.fork (.fork (leaf 0xf216424819) (leaf 0xfc5f13e0)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd4da2246)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x13c8c8)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 25 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 52] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x12a23442883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xdb5af35c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23a4688c9)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x105e04262)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x11221404805)) (.fork (leaf 0x117195) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf0dda3b2)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x15a27446885) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe55c3250)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xb9d6c2d6)) (leaf 0x1722a453829)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10f617268)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ba2844e89b) (leaf 0x158900))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xfa5ed25c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd259d338)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x128e4a492)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [83, 92, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(prev h 34 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15224444885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18210418821) (leaf 0xdfdb824c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xb3d60234)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422644a889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x121812)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x122e3e272)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x64048)) (.fork (leaf 0x13a2644a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xbe57523a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11562326a)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1722dc4c897)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xff5f725e)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12de54278)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc3c841) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd8daa248)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1722dc548a7)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x101dfc260)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x7f07e)) (.fork (leaf 0x13a2644a885) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xed5d3254)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc157b2f4)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x117e2826c)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1922a44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12781e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xb65652c8)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10c611420)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x620b414825)) (.fork (leaf 0x17627c4e89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf75e73cc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xced96242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x124e42482)) (leaf 0x1e23bc748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 33 3 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3105209411021441004) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdcdb2362)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x119882)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xd219431825) (leaf 0x107607262)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x11e22c0780b)) (.fork (leaf 0x16e2644b887) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12c828)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc7d8830e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x11e635270)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15a2744680d) (leaf 0x1458da))) (.fork (.fork (leaf 0xb212423845) (leaf 0xe75c738c)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xbb56f2dc)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13583a)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1021fc3c877)) (.fork (leaf 0x1422744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xfbdf03de)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd45a1246)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x12a64d498)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 3 2 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 21 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f23d474879)) (.fork (leaf 0x12621441803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdadae24a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3dc5f8b7)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x105603262)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x10a20c02803)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x14c868))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d93b0)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11b62f26e)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fe3dc778df)) (.fork (leaf 0x15a24446885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x128820)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb8d6a2d2)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615428)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1422744d895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e82c)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd1d9c336)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x128649490)) (leaf 0x400788ee1d83a068070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 34 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x15222443885) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xdf5b724c)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11a804)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x109e0c264)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x420740c815)) (.fork (leaf 0x1422644b819) (leaf 0x152874))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xcb58f240)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121e3c272)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x43)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11d80a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x114e2226a)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1722a44c889)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfe5f525e)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd65a5246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x12d653278)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 10 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23dc748d9)) (.fork (leaf 0x12621c42883) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1722dc5a8b3)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x103e00260)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2744a885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12b826)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xc257d23c)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1378be)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15623c4688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe2dbe24e)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb7567236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10d613424)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1021fc2083f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf85e93d0)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd0599244)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274)) (leaf 0x400788ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x12e23c44887) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12689c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb1d5c2b6)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x108609264)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16e25c49887) (leaf 0x150870))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf45e1258)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc958b240)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x11fe3846e)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x5a034)) (.fork (leaf 0x1a62cc4a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1298a2)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11361f43c)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x19231444885)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfcdf23e2)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd55a3246)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x12c651278)) (leaf 0x3e83e07a8f21c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 2 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 4 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x12a23444885) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdbdb035e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23b4688cd)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x106605262)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x6a0940a805)) (.fork (leaf 0x13225c49887) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf15db3b4)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc5d84306)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x1388c0)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13a2344280d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe5dc4386)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11c808)) (leaf 0x1d22e4548a5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x110619268)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ba2744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfadee3da)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xd2d9e33a)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x12964b494)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 6 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x19226444885) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18220420821) (leaf 0xe05b924c)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xb45612c0)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x133836)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14226410819)) (.fork (leaf 0x1722644a819) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12d82a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xccd92242)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13a844)) (leaf 0x3dc3f8778ea1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x78070)) (.fork (leaf 0x16a2644a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbf57723a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13683c)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c236450899)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1005f925e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13d84a)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 22 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x395c72a8a7a9caf29b47138a6e9cab39547298e4f14d2295c72e8e57141627cc4fa89e113aa02344e54e579c9a39547238e4b1c3a393c67b8a691cba29ac5298e5b147e289472b8991134639644d989c313ad397652c8a57117e27ea72dca5914ae28b44618a2e9cb3391c7258e1d19ee296452b8a25144e284c50a8a0713e2395c4c889a31366270c4e989cb139a02f426b886a9caf28545098a5914ae26244c580bf09b221aa72ace4d1caa2952726ca471c3e292272ace551c9e394c5218a45145a28bc72689d513ea33cc5128e519426230450a4cf399e6282a726ca2f145a272c45d89cc9ca7393c72989da9c9f393c67b89c49c9f393c70e89b49c9f392c72789a49cab391c72a4e4b9c8e392c4c94e479c8e386c4bf4e479c8e3924721896912d6257c4b08951127a24dc44d89389cab39547258e4f1ca633dc70e8a2b19e6282c5148a151426264c4d289b5138a276c4fa89d513ae272c4e689c31366268c4c889891316030c26e886a99e7394c7238e1b1c96393c70e8cf71b1e33cc72289d912d227cc4bf8a0d132627bc4d289d5136a2712729ce5319ee271a729ce531c3a26da729ce4f1ca6269a727ce4b1c9e265a725ce4b1c362602725ce471c9625ba723ce491c8e254a724c94b1c322532722ce4513f5395672a8cf71c3a394c7278e1b1c96283c50889fb1b1e27cc67989d9138e26dc4d38997130225b4722c95f114a2582679c9fb139622e44e64d8f93f6278445e89e29cab39547278e5319ee387470d8e4713ee27e44f089e31b1e26044cb89a7136e271c4ec89db139627144da89a5132625fc679895312d2023c4af4cf3929633cc4a64d8f9c96391c4b6896f12c2254c6c7894c9cab395467b8e1d1ca6393c70d8e4b1c8e390c4ee89df1396271c4db89a7132a265c4c4898112da25bc4af8955001a24dc49e4e4f9c36393c4c14e1b92ee386c4bc4e5599ee39544e44cf7937638944de4e559c3a39544dc4e1d935638744d64e559ca639544d44e539ca6393c4cc899b1312260c4bb8cf712f1395672a8e531339395672a8e45130d395672a8e4912e9395672a8e4d12b9395672a8e51129139566758ce91269394e7228e4f130939167248e4512e539267268e4912b539367288e4d128d39466748ce71265393e7228e4b12e139167248e4512b139267268e49128939366738ce51261392e7228e4712ad39167248e45128539266728ce3125d391e7228e43128139166718ce11259390e6708cdf1255390665a8881196538d671a8bbc9c7f38d45dd4e3d9c6a2ee271dce35176d38e671a8bb49c6f2ecc71ac877176138ce00488e3001538c600488e1001538be00488df001538b600288dd000d38ae00288db000d38a600288d9000d389e00488c50015389600288b5000d388e00088b30005388600088b10005387e00088af0005387600088ad0005386e00088a70005386600088a10005385e44188791125385644088771121384e43c8883111d384643b88811119383e3c8800a9c1b1e3c0054e0b8f1a002a704c78b0015381e3c4800a9c0b1da40054e038ece002a700c765001537fe3b1800a9bfb1d840054dfb8ebe002a6fcc75d001537de3ad800a9beb1d640054df38eaa002a6f8c753001537be3a8800a9bdb1d3c0054deb80161d340044de980161d2c0044de780161d240044de580161d1c0044de380161d140044de18e0a001a6efc703000d377638080069bb71bfc0034dd98dca001a6ebc6e3000d375637080069ba71b7c0034dd18dba001a6e7c6db000d373636c80069b971b5c0034dc98daa001a6e3c6d3000d371636880069b871b040014dc18d7e000a6dfc5a7000536f62d280029b7714640054db98a2e002a6dbc515001536d6289800a9b6714440054db18a1e002a6d7c50d001536b6285800a9b5714240054da98a0e002a6d3c477000d369623a80069b4711cc0034da188e2001a6cfc46f000d367623680069b3711ac0034d9988d2001a6cbc4510005365622780029b2711340014d918862000a6c7c42f0005363621680029b170d4c0044d8986a200226c3c34f001136161a680089b070d2c0044d81869200226bfc347001135f619b80089af70cd40044d79866600226bbc331001135d619680089ae70cac0044d71865200226b7c327001135b60048325001535ae0048323001535a600483210015359e18080049acb0bfc0024d6385fa00126b0c2fb0009357e17c80049abb0bdc0024d5b85ea00126acc2f30009355e16a80049aab0b4c0024d5385a200126a8c2cf0009353e16680049a9b0b2c0024d4b859200126a4c2c70009351e16280049a8b0b0c0024d43857e00126a0c2bd000934fe15d80049a7b0ae40024d3b856e001269cc005056a001a69bc0050566001a69ac0050562001a699c005055e001a698c005055a001a697c0050556001a696c2a3000134ae15080009a53063c0004d27831a0002692c18b0001348e0c480009a4303e40044d1f81ee002268ec0f50011346e07980089a3303c40044d1781b6000268ac0d90001344e06b80009a2303540004d0f80c20012686c05f0009342e02e80049a13016c0024d0780b20012682c0570001340e02a80009a03014c0004cff807e000267ec03d000133ee01d800099f300e40004cf7806e000267ac035000133ce00c800099e3005c0004cef802a) (ReplayFast.packedGroup 6 0x165a7fcc20d10e53fde3d0887e9cd321b40838e689f6f39640238fb710f93fd6364887c9fe7045408c88691fe310f42b74fef8b661a5276dc36d1db622127f6c24f0529347e68f8e149fd7221c10f837f1dd93fa637786e91c253f9e442877d103d3f96063886a9fc701b40318e109fc321c42e086750c353f7e73184bd1e7e02727eec21f042608844438873105e218a742c8850c763a127edc887105e199c4314fd98f4621fa7ebc2eb05e221ec36586b69fab09e443d4fd3881209027e8c7b50f62385a7e7c1e710e13f3626384cd11153cc62a38f309f97115422c888a9f931ebc2cb4fc790ea3f162d9868a9f87398c03885fc9f8316bc43f4fbf8432090a7dec7b70f66385a7dcc1051f713eee11182191f1a17044394fb9820e042c434848f0be93ede43687a70b66165a799c8711e66186a7dac8850fbe207a7d9c6fd1f630bbc43d4faf83ca21c273ece7d11093eb6388886a9f4f3e9c62a4fab9f4e315a7d4cfa718b13e967d28c949f4f31447158c529f4b32447188c929f4717142fe4f438b0e3d0a7b0cf6118d13e867b08c6a9f3f3d846364f9d8cc2199c3348871110e0dfc0f24f9b910a207c7ccc7df0fc23e5e0e4886e9f2b38bc1974f938cce1a4a7c8c87f0d8e1e847c7c5b90f9d3e3632c88729f17120c24a8e129f1307b44384f879c520da41604f8590da3e0e2cb85a11c123d0a7c0c86f06d607227bfc6cf0d963df6140887a9ef70e4c0d94f7990ea13f43454f7784fe21ea7bac27d10f53dce17082db1c213dc633086929dbf3b7c40f8df70eea385a7b7c8751edb19b43494f6b910e35146a483fa9d033a044424e9b90e621c42eb8e9a9ed3154409588709ecf057c1ac81809ecb1c1c3868e129ec721bc0cf8e969ec331947168c669ebf14842bc4f5d8a0218fc3454f5b86e63d663f6886e9eaf21fc2dc876f0f9d3bd62c88ef49eab0cfc1974f53843e09227a8c87501da09026c1c3f71b060fea7a7c82311093d363e887cf1bfa381c70b4f4b90d201c408a800e9e933c040e285f49e8f1c8c7094dbd910e218c4308dbd1b86222a7a2c861110d3d0e2bf8e169e8321bc2e085fa9dd7031c79dc04510d1377e443885d1bbe218a792c2190426086c7928f3b1dd53cfe012844310d13cae3758f2a9bab16fc43f4f3b910e1f7c43887f910fe1dd441486eb1e5614cc43885c51e761862775cf250436084c10c8eeb0efe21fa775c88710e21fe47758dd51c2e20ac43187b110fd375644387df10e21fe4414854f1baa186c2e28f2b910e1bc47954f3d8fa221fa6eac88710e237546e886151c02217279dcd990bfd3ce607282409baf375c7094f378e3a384a79ace631e02070c2fa4f339dd63cc62a78e169e5f01ac4354f2d89621862795ce130e3a3ca641688609e4f1dc43bd8e169e4b18dc3128875042621c2791c213044e3a4a790c5810b16385a78fc8010ff621c41c788869e3b01ac0e44f1b90fe1e0c36587ce9e33111c2b74f178a7a148c70b4f158fbe213a789c0211e2301c404e4f0f86d60dcc4274f0d8a5a147470b4f0b8ae215bc6d4852d1c2d3c26436811d02fd3c1e27e886b008e01a40634f05878a20e44434f0382b2057c70a4f01821614fc4364eff90da030c0fa81869dfb1bec37c86f3013a00bc43d4efb90d61c5438780cb1df3013c43e4ef787fa221a77ac59302b6385c7188e149de721fc3da876b0fa93bc643685830a46167a777c1cf10dd3bb61fd88869dd721c42a385c30c353ba61b087a910d93b9e4378531091617d2772c871024a07aa771c87501d21a2a770c68b10e93b7e41188849dbb0a0c43d4edb8fca0de44374ed999ba33b2711ce2318653b5e7118c309dab388c6174ed39c4630b2679ccf315fd3b466798afc9d9f33cc57d4ecd99e62be2765ccf315ed3b266798af49cab39545464e579cae29e2763ce5714ed3b1672b8a749d87395c5394ec19cae29c2726ce4d14a53afe7268a509d7b39345274ebb9c9a293275cce4d1495394e7298a409d6f394c51f4e4f9c9e288a75ace4f1441392e72589ec9d67392c4f54e659cca2742758ce65139d33de67b89c09d5f33dc4df4e1d9c3a26c2756ce1d135d391e72389a09cbf397c4c74eab9cbe263270dce1b12f93aa670d897a9c9339244a84ea79c92253a721ce43127d3a96721893c9d47337c4944ea191061fba74fc8790d453a7644083909d3722040d84e998e86372c4918e129d2f074c4374e9590d2003c44a80109d271a4c43a4e918b823a34747c37f10e13a362e085cd1d1707ac4384e898a5217d2743c21303d53a163ef88249d071e943ea4e818fbe207a73fc8850c6239f63fc88209cf7090c43a4e79810601ac16e80a29cef21cc26788350ca939d62ba8e738a92154c70b4e7190f61b24367887d049e09e2737c87f0d921e9c3e74e6d8fbe1f840e74e6b8f461e9443681051cd3065c0bf4e6790de01ac0e74e239852388c6154cf395e238845794e539c9e289c7298cf29cc3021404388711c2212cc7148e129c9f392c7278e609ca7393c72989f49c97399472589d29c9f392c72789d69ccb272c4e68e6380de21ac249807310d139864f88a071412363c4f54e4b9c9633dc4e14e4b9c9638744d94e4b9c8e392c4d14e479cbe391c4c84e5f9312262c72cce5910d6117c2338869009a21b272cc04900a221a4231886c9cab)) (q (ReplayFast.packedGroup 6 0x44c4298816d219d453e43785f51fbe15ba79dc86f22921c4c435910d0fbe18ec1ec8f3b229e1bac7b24f3b8a6a14a42988f3b02fd4526389886b221a0f54436914905de0394375914b10de1f7c29491371eca1ce48a7881b229a43d48a8c7cf10fd453e43785fb1b3e17d289bc86d0f4621fa8a5c86b01ca21b41ea83d707b64274035914b013a028c7f287ad0f3200cc8798fc11cb244da8a6c6370481452e43580e510da0f5c1ed806b1fca43cc7e08e591c99452637c910ca28f21b4726859b1b5644a28a2cfd12151450e2989114a283380470b513f9c0236d470b4e879d0e21c289ec18310d944ee6d38e12a273084c12251378b4244dc317863b0c8221c477781d7048544de2b785790ee244d66d88e16a26721bc2e2847f0bf944c629885290a6a21a44368045030144be7988578a25b21bc7e891032257170c2fe51299c1a385a893c7791fa1449644383c310e53a26744886ea1ff1bb47b250d590de171486a510d87ae0f5444282ed11d20ecc1dc834510fe213439c872d221a1f3a806d00d07e62192886d10d21fd448e43e804f221544866cf8f8c9b4736846d18f8ca23f21c42ea84a10c5a186288ec86d0a56116c726510ba21621f288dc0e5223301ac04e51179f02347477751158c5a3fc2884c6c910fa011c88451139cb23932888c0671c21443e2e085fca21b0fc4443900d21f62182885c29904de0a5a884c6c9204a441e127887ca20b13242678e12a20714cc28f8fd0a203045443450ff8b7e16e412250fd884e21a287dc2210cfe21c287cc88506860eca87bc8711c2e3cc42ec861aa1eb16dc43f50f38a5e14a47cb4eb7850a0a2c4444e539ab6359c0674d599ab235840674ea590de17f448885f69c87114c2cd8e4d0a823c8272ec8d51e3621ea726c59710d9386e436857f0b3d410e4359043019a397e05b8e109cb7067c0d588710c5e1fe4798861a9c8b39145014e559caa395e72b8e5b1c96399467b8e1d1c8e397c70d8e4912ca257c7268a6514ae3acc04a89e09cb7396c7278e4d14ca39745014e5b9c9a299c75f8a651cb628ea722ce451b1e3acc5024e459c8a39244b28e1b1cbe391c70e8cf71cca363c4f34e499c92390c7518927124a3a9449b8897127139367268e531d6a28545098eb7145a230451750f1a1e221b458185b1160143c65809071160543be877887321e221d45c7821b171943be8778887171e19e45c650f1971e411c5c650ef971e41145c650ed988e38a462450eba1d61c3c43e50eba1d621ac1888c6ea1d71c6c63750e9991638bc64650e7993221fc3c28c96a1cb32747198c9ea1c3332466590e121c720dc43950e19996405c66450df996e437c4428f5b1971437e65b87e1197142ee65e8cbf2176431e8068886a17742ec8638884a1bb067c0e750db88fa384a86ccbbf0d322f0286bc5290add420669c8d371a66420286ac47f0bf1434e30c8870a1a321cc26985cb1f194336866886ca19f3f940348868a19b16b47fd50bd90e6198485e50cb9c5a384a864c5c7035e21c2863ccbd070232fa862ce63218717f443750c199aa335a85fc37f1f7621c285ec5c11f193ee60828fb910dd42ee65e8f1f197d42e67ad884ea16f22141c283b6a16b083c43950b39a1e384284ec06b213942c613088889dd717e42fd8e6311ea3baa857d06b215b242c3eb50ab82ee07047f250a990fe1dfc8475097a12e221a853c86d022a01140c350a593c212ac4f150a3830e22ac0c250a1951e1544548509f90fe1e14847509d805e027284dc42310d1426610c82130436221c43890978ff2423284ac887201a4232849c27b11323b72848ce1b1cbd423e3ea887ea0eb21ac0229074a11b218c443508b90de067c81c508990de041482e5087977e1a845e050858d2e21a280fd01f10fd420e0cf8e96a10321ac82b8e1100ce033283fc873035202ac108507d90d63f94065807920ad41ee25084a91c2541e63fc8866a0ef011c83ac0771fc941ce4328886a0e3066c2dd8874a0df21bc34986470bf941b6443885f122e2192835c7d310fd41a642f8886a0cf01dc434504390d6019c05680cca08f411c821506590fa0a6444e829ea0c7199c3368873033e21c2830c86f0fbe407282fc8710c3623ec309505d83a221ba82dc86f00ca3bba82cc4470f0e15ba82bc0ab0166384282ac8850df23c7c41150538f4e1b243e9505190e6082c687820ea09f04940918e14a09b166c2cb8e0d1e2d412e0cf81af0bf94126437819f03a1411e113866910e54116111822910ea410e3378870a083013c063503f905e3c5281ec8850fee209a81dc827110940e60828e96a06f199c3485035890a172c2fb503390d6032445b80caa06321a421588ef08494036806880910e140be3eb890d0fa140b64358047019140ae43881af03d540a643f8fd10fa21f4c3b590278f2e385a812c6c90d9e408e14a887ca04335f470a501f8faa246c3e9501d90de18cc7444efb8e263bea80dc1331c294066279886a9feb0b8c7084ee99dd20d7c7fa87ce9f5b01140258fad10f9405e41883d1110d40563c9884ea02722143bf8f1f1049404614b887ca01f2094442500d9e3e0e24442500b81a221aa804c871200617340d78872a00f221437e8fe6a00b207c442500383d221c2800c66d0cce21c443981af03d13ffe3c2877f1ffb0ed44424ffb8a52) (ReplayFast.packedGroup 6 0x3e9651a8ead9d5a285a722cead1435392e7258e449d673acc7224ead9d5a27f2873ca011d5b3ab44f250919d5a27a2724ce492121470e8e190909db3336476c50df99b63b62753c9251d4d39064938ea6a17742ec72090dea1cb43948738fa5191243a28cbd197232546668cc9194a1db43b48755197a32e3e7a8ccd1991f4143b68768f60a32f465c6315199a3323182876d0ed18bd465e8cb8fa8a33346647d550eda1da3e9a8cbcc45232d46666219198a1db31048764e37974238da8cfd19f231d46868d0919aa347468c8ce51b5a36a46c28dbd1b721dd46be8d78b6b236546e65a191b899e733cc8c84ed19da246aa767cecf23593b3676691be9d973b2c8e050f1a1e22b6c7644ec194b63b0275cca311d71391e7238e649d5b3ab47584e479c8e33da756cead1d5d391e7238e1c9d5b3ab44cf8eab12c63aa2753cea71d4624ea80bd01721c54a0e17392818dee21ea93fc2e310e2475416e8e1103460e848014eeb9dd621ba8bbc1db22ed41be83788749ebf00bc7af51818a8246028b6d16d10fd3cee79d887ea09b41344364f4d9e9a21fa76fcedf1109477e8ef886ca2cf12248b350dda1ba21ba8c1c7a32305390e721886c9f1f3e3c43f5155888e455281ad03510dd3fce0828ff29f6f01147db5039a07221ba829d05310fd400682390009fa73f4c43a4f559c5e3d527b8cf7110e93d767ae88749ecf3d9c4364e718d9639c293ece63092d3c1e2828f06a4f70ecc4424d599ab221aa729ce5310d54036418900ca4f3073c437502fa05e21fa6c1cd83110d49de1088872a4eb082c43952738cba21ca938c69110e9388671085a8a4df167c436526d8b3a21b2935c59910d949a62cd886ca4cf1f5c43f52658d1e21d2931c68d10e9387e70f84f4a4c3194c439525f8caa21ca92ec65710e5496e14d887ca4b30604436525784f621ea92ac3b31109494e42e8886a4a30044434524f8c2a21c2926c8211109492e4138884a493196c43952478c2621c2922c61d10e1490e30d8870a483185c438523f8bf621ba91ec5f910dd3a7678f8e9ca477389c28d52399c4a11e2730c07d1cc148de71586e69c33386421952359c3e0372919ce2b05ad48c61fc8886a45f0824439522d87ea221a915c3ff110d48a635d887aa44f38bc3ab5225839a21ba911c1cb10dd48860c2886ca43f061c436521d82fe21b290dc24710e948661228874a42f0ef44425215876e2212909c3bb1109484640f8884a41f090443a520d848621d2905c5a110d948262158868a40f10a44345205819621aa901c5f710dd48062fa886ea3ff033443551fd819e21aa8fdc29910f947e671482c0a3ef0a7c43e51f5853a21f28f9c0c910d547c60098868a3df003c43451ed8d6e21ea8f5c6b910f547a635a887aa26b383489a51e78e2621aa8f2c87f05520a9c3e7877710f53bd60b18ef4a3c706942eb8870a3c321cc6d88db30cb5477e08a817ea3bb21b489e817f02be05646b78e14a29f065c8a751db90d60c3c81951d980e2475e011809c9b231b2c3ec4f05a02e3c144394d8d9b1a36442ba51d580f6020c708512790fe1f3c89387d2a3a7084c10f91d190e620bc44351cf8f721eec44551cd90fe1b2c3c087cea3972214203837f22b944d67009134a3931884863cf310aed3c7e78f90c6a27740646e28ddd2275471e7188338a38b38840c84e499c92259a8e1ce4912c943c68788b04a38343c458351bfa1e22c228decb5916b946ee5ac8b5ea3732d645ad51b796fe2e0a8dacb7f170946ce5bf8b80a1df43bc5c951b1a1de2e528d7d0ef172143b68768c4aa1d743ac63851ada1e22c2a8d5d0f1161946a65ac8b60a34f2d645b151a596b22d928d1cb7f170d46865bf8b88a33f2dfc5c5519da1de2e5a8cdd0ef173146668768c4ca32f43b46275195a1d631ca8c9d0eb18e943a68748c8ea1cf439c64d50e5a1ca32828c8d0f1161d463e8778b9aa1c343846664e579cae2a2a86fd0df197542ee85d8cc09cab39545524f198c723c628c6c58d0b06385a8c5c0fd021e38528c4cd571a92028a78fc3811e3e22127afc02300663d7c434518786ca0d9c70a5185809e1c3c43e4ef990da1e943d08ef90301460e43687a50f423be40bf51818d361e7c3ab517f88261044445517d805e00c435a517b90da013c8bcc35f02fd45de439808303c245d682b820ca2e73b6c1b5881ea2e321ac18380b3019945be43781c91f023b6c40f516d8b7e1f3a8b5c87f0f4616cc3e7516990fe065c79d886ca2cf398c247809d004221a28b2c5310a5221a443680451e11458e43780791ddd45862fe915f8a6221a26e8c8871ba2374c430515d877222128adc5450a4e385a8acc86f1cce01ac0eb80a2a2af1e1443f51558882112c4348f3980d20272886c5711b5215ba89bc3b311093cee3d190f50f9d45261eb83db0e2621ac8a48f3b226e4434072806b1fca05dc0e4510d90fe44dc79d91490e2621ac88683d507ae454c3208f38a2a71be437d80e500d6090484e809d039200cc08c914a9f1f1dfc7c75137a21a1be489b514d90fe41c43bf87cea26f0f54886871310d6452431d8f3b07b60bbc072806b213a41d404e8869006614c48a7824110fe452e3bf90cf8b7215ba8a7d07110fe1dfc2b74f3ba21a1c4c435914910de18ec3ef83d907b60bbc0728f3b20e2065c43f877f229e))) (q (q (ReplayFast.packedGroup 6 0x3e64975c07110d14ba643a87df10de21c43fc88870fba1f6c3ff877f25d20464975806b01ca39b48288e7b241e0864838817710e615dc7f285d7220a3cc44198f8ca5d71c4c43550518ff2221c43a88cf20a2486a974c7df10de3e64035871310d5414683887ff0efe04640bc90510aee3cc430488330f2642a47068f651df6134c32f5051a0e21fe444388cf0efe045408c816b02ee21a48a7857724ea414485a8f3f0882151c0dc809d10f63d347b986c90d9e35948fd4d999b32434a7e6c54b0a9a3f32973c88710e221cc4178f451e6e17546d190d2a5cb3b246428c3b19ed4b8e838886ca057089c81552e190d6415c8ff52df8cce418c43982271d153e561268f94a5bb164c2c88e16a5b714d408c886ea5b3092c8fc5093a12621ea963cf37258d351e7bb8d471fa940068049001208a221a96bcac1231a2afa683cd071aae384296ac23b1dc1406e58890c916253ef66558fbd195144963328671224947165488127151d35e68588d79238942c612d90b09e6f1c8479b4f699ed2406a969c09920054b4643e804b1fd94a9e9378e1b254d4b3e4428771249a38142bb52cd942a02d450952cb97a6098c5e852c9a00635ec7c452c7923a1d0a7f6cfed10f9488e437852b0a5e21a403b92229baf14942a08fd0a28b14b428e9144a5634ac48474da19b42375a962cdb3249d4b0e8278faea58321a487e88f324114afe3fc90d2a57b3cc42b852bba3c6492295cc87b087e1a5c8f452b7a3fe07fc93c52b583423a5a86dc48d21b54ace8ab927a9c431e5470b4fc988c23f2294dd0051bee3d3a8ddce171f433f443fa908c9f4f36dc9374ea39aae3e22755c43d2295391665587bd195139268ca8e491d763b145438e451d822abc8d98ecb1d563b1c5448a9d156a395c75f8aa3156e33cc5688fa91d463e9c5668f61164a2c847d08b39166e2cd48d591a7235246ec71c9191236e46d48718e3f1c7a38ec5e68bcb17922f845ee8bd917ee2fcc5f78eb1181e302c94d517f9b6a104c6dc841122fe473c71052b1923e3cf2957c6c710f94ab67e8906aa5573f4483452a99e9a403a953c5871c2d4a960cb8248a54721cc77a9248a543300435e8bfea53b2f8c5ef928725394a7e3b587f510514a765fb8bf3181a302494dce651d9230f461d928919ee3214872529990fe1dac8478dfd24994a5e7e88886a52b0efc1e48e47910e199c4394eaf804e21a27d2c8852312464e16e92149d870bb437d8884a1d72fb46034f9f97da300a8c7cbc517a93ab67568bda9c6f2f145ed51afa35e38da8ddcb31237546e659891b8a1e343c458b4fa19f422c728cdcaab158946ce5558acaa35b2a0c54a4ec195062a6a75cceb91d8146fe8df8ead9d5a46b48d9919b231e3e9e7d38fa19f423e7c8ca90ea9dd73bac4355195a32a3b0c722ce45232546063bb91809c8b39147d25139a27221d2724ce491d5d470e8e18e469d67470c7594e4ba386392a949d1c31d5d46fe8e191be9d5b470c75651ada38646b28d9d1c32365466e8e1919aa31f470c8c74fa7a3863e9a7d0d1c31f413e7e8e18f9ea1d7470c8755195a3864652761d1c31d85464e8e191929f4b470c7d25091a3864242873d1c321cd39168e18e44a5231a043f9528f8e561a92946c72b09314a2e11583949c9f0c640454e4b9c96393a757ce4b14393ace7598eaea123424450c50e7a1ce2862723ce4714313abe7238a1e9c8b391c72250e1a1c2334285dccad217543968728ca6a32f465c7575289a32e31fa711cc131c453ac66098eb0a50f3044758528597ce2fea871cbe517f5467e5f38bfc9c6b38d45e74e399c722f3a8d2d1a5233d46ae8d291aaa1df43bc8d54ea396522cea754cb27167543a65938b3c99e72b546794fab95aa3eaa72ace5515793afe72a8aba9d6b3ad475f4e4f9c9e43a2755ceb521d1424684889fe9c8f391c4ff50e79c8e439a70eccd319ad3a9e49b8ea69c8324dc72050ed927239028ccd19921d93abe8cc8c8099ef466463d50eda1da31f2723ce4713cd392e7238e4aa123391c84850e1998e438285dccb12175439664390e4a32f30fc8cb4e23984e388a758cc251c453b5e6118ed69ccb308476b4ed5983e3b52764cc1d1da93b4e60d8ed2a383306476951bfa37e2f5a756cead178d46fe7568bc29c6b2ebc71a4e39975a38d271fcbab1c7d38f65d48e3c9c772e9c71d51ada35a38e271bcba31c713ab67568e36a35b3ab45d2519f96fa467a8d5cb7b233d46865bc91a0a3232ddc8d051a396ea468a8dbcb73234546d65b891b4a36746cc8db51af96da46da756cead235d46ce7568b6ea34b2d5c8d250ef96aa46928d3cb53234d46c65a891a6a3532d3c8d4519d969a46a28ddcb4b237546f65a491baa337466c8de51b9968a46f2756cead2371466e5a38ead9d5a2cba8c7cb331d5b3ab458a4fa79d5a2c62679caed19e53eae5778cf29da32bac7684fa995d23b42767cae71d9d3d865728ece9d9b2b8c7664ecb95c23b327d0cfa11d9543c656e8eca9d5b3ab48784fa195be3ab67568ac29f3f2b1c756cead155143ae5568ead9d5a2a4a8caca971d5b3ab45404ec39d5a2a12763ca631d8d3b165308ec4a327464c7614ec194ba3b0a756cead1d81464e7568a5e9d7f28f475f50e994763afa75eca391d793aee51b8ebc9f4b3e9475d4eb994663aea756cead1d71) (ReplayFast.packedGroup 6 0x483c90d88cf110e21fc87d888510de04148448dd30fc21f6c3ee8f9920ba01ac435909703de488490f88ab0e3221f2865c4b32196384284bc88710e21fe4439882f0bae425c7a28f8d2492378489a92469ba721d4442886d26464ba443f877f01de065c907921b119e221c84488710ff218bc807533b910e21cc417933aa11321bc44390fb23a6084c994933b0fc2422426d9208a677213c80a84db0f3646ea991c87525d203bc436888510fe1dfc99187df0c763a148028fb3267641c46e988710ffa4bc43a0914ca5e34bfc78892f09ba721b499d888510fe1dfc991863b0fbe40149748dd30e8245326e9c87510da4ba443f88850efe4c8c31d87df200a3a146e9903d01de3fdc43e871310da21ac97c930ca677221443f877f264618ec742887525d203bc436933b24354bc63c9879b25e2385a99dc8850fbe40146e9887501de40f443887f9110e233c907503d910a3c943ef91d30442087c4279015207a24846e2879b237621ac43e8ddd009e384c8689032a64721d497480ef12024c8a99ccc01051a2ffa99bc69d23d14cd678f9002a6673bd492c533189021244709532f90fa3adc695932b91a240426a7cd4f200546ee4438f8d24ba36dc8dd4f11a60215c44348f3f1e2140f6109887323a6221c87d8885109e40f480a84db0e161c5c3cd8e131f1a1774995532390de21ac03593231fc94cb64158e16a64f4c9c7094da197be2fcc6078e65187a4a248728c8519ee30ec7648c09181630045ff8bef051a2f647088bd304ca2f426f0cde11b413c064368875032e221443580e5241e486c4678887265218bc438532990d603940cb91d3042621cc99487df207e40543d0879b230621f40828f01009e3f947318ea50b924cae70b8fd10fea3f72994c86b10de041403590751fca3a5c434804f03ae21f498480a3014a21ec7d9877d0d8e1a5c8be53279e6e1fdc7a252e9a5d2221431d871310de21d443580e500d64c8c7f253259e7e2582991c86d009e1c3c43e4d2b90fa47ec811824b1d6d33fe808902319fe34ac444531fa63e02c48ea53219c2247540d19002a63f21f4040807f1d6e222415291faa63b475498e503d910e374481e531d871a400a98dc1a5033e497a98acfd10a424c52735c4410ae948260d2819f1f194c5e26f84c7262d4c5689a858f26294c5e434852109c2133498b85751b6a482275bc08100fe3adc8ea53158aea4c5e21d8437239d4c66655918719514c4e1ac8e14a6174b2470a52e990da221443a92e9032e4c2c43787df2626483c90d88cf1e4a221c43990fb105e40fc98c892110fa0d8c98b921d1e6a3ee47f253179cb2013c025931710d54c4e072871310d54c2e436887525d2065c985920f2436233c44390fb26264c548e9931910fe084c43991d3020a065c4278921230639ac43e886b1cb2012c98bc70b0e2e4c5c4345319910e22143fb8dd11e9d4c5e4358e13220a120480c500781464c24803887aa62b4ba4985931310ea21b40cb921b241e233c443888510e21fe4807877f10fd4c4e4368105110a3e64035871310d53cb62ed8f2ca61721d4072871310d54c16443821910e54ba6436888510ea4ba4982930b10de1f7c389886b261a474c78a892110fa013c7f293119cc64c3e034915f24014c36435888510de1f7c90d930d260e3f92986c86f1cc601a4434853124014c1e436930710fd4c2e982886d0e2621ac0358fe5009e1c3c43e53098146228c0525307809e05dc0b6887d1df21b248a6530590ea0394389886aa607007c44453018aee23b42b84f4b90d2008c127804b1e954bfe3c9879b1e614bf612890fca5f73b2c58d52ef8fbe21bc03892ee9b47486c467920ea2a742ec87052f980d6410287bc35d1c294bd65df825117814bce5608161157d4bb643f85bd0d9a4542974c86d110a4ba497692f3200a1dfc43f52f3910a21c497988871cfa1dfc43f52f390fe411443a88850efe4934306905120e2486c072871310d54bb6442886d25d24bb443892f3110e1fe4807877f10fd4bce82288851f6621b443a887f0efe403c302860d25e6039490d90710aee15c479f8fdf11da0274975923ca5e71c4c43552ed90ea4bb444390fb10ea21c4979921b01ca1c4c43552ed90ea21c482292f324360394389886aa5d321b49748871110a4bb497a88870ff2403c795877b0ee243da97ac86d25ea221497492ed0de621ec3758fb310e24be440787fd10fe21d48a982191b461e6c389873925f621aa6d1c87325ee21c443a8f311c2e174c9228f650e261ce46d1886b10824bee072916d241d4be6442900f0efe21fa97ac88525d24bb4379887b1f6621c443a92f5101e1fe43fe8887119e454e43f887522a61e6c389873910d645b4072921aa2a74bdc438915325e2385a97bc87f0f264054705873924cd4bc643785c30a3e48fa8a9d15310ea01ac072809d243600cc838910d0e723d328a9c71310d54bd6442900f0efe21fa87bd0f710561cb47a252ed8de621ec43888750fc2202c3ef87db10de4bb443f92f325ea233c8a992f0a5eb21d490d80e50e2621aa979c87f0fb6205483890511e621e4c39c914ca5e31c4c43552ef822a3e62976c6f110e2221c97392ed24863cc4415872d1e8936666cf8d98a5db21bc0d58eef00d61c4c43552e9910a21fc3bf924d25d24012828c7df10de15dc2b892db11da)) (q (ReplayFast.packedGroup 6 0x3c944398f2d0c761f7c07291bb1e2a474c438914d1e8214a443651bb90de21d49ad887d237621b43d1887e9e5b21bc31d87df10ea03947968e6300d221a42989200a6bf21d4072934300d64d7c31d8f2d1baa4dac9068407075e21fc443809d0efe4d5e79f915f0ade21ec88186cb1e794dae43a80e500d63cb46ea863b0fbe3c94439936b1e2a474c38a88710b824534436852920a239342ff84eb1fc945366ea863b229a21fc3bf935725df0bac921d1cd10f54d5e04e86cb22be21ea9b5c87501ca01ac796935b10fa46ec9b5886ca3773c944398dd50c7621fc3bf91bb10e24d5c97f85c10cea490a8ddc87f0f26474c110821f0e2a46ea796c8752436483c792840710e6221c81f935b1fb21c54389887d208221b29afc06b10ea03949a1935f0fc2205c40687db0fba20647368f2d1baa4bbc43692eb0ade3cfc04e82eb1e7621ea977cf991032205c977811910d215bc9aec4411e7e21ec983c2eb01393cb6035887501ca486c9078407075e221c8ac80a321f63cb47529328a6bf01ac43a80e526864d7c90d920d1baa0e9c20383af10fe3e5c7778887013a1dfc79f9307239a21ec8ec88690a7215bc3178871033e4c34439530790ea03949a1806b26be48341d780a3074e3bbc686921b26b63f6443e886d260e4d744388e7926ce1c4c7f25367860a0c2c708535f80d621d4072935f241e37549b3884f0e2a474c9b0887126c64c14785809d07564bac38990511fc93c2e6ea8f3f1e161dec3c38f271e623d7c43d4f0b9e164db2982c83310564c129b1c71501ca4c1c3898fe4a6cf21d4072806b26be483c9ad887d0e2a4d9a9aec62f1baa21fc3bf935ca6cf4d9c9b1886d0f4621fa9b6cf110aee0eac975536b8f4621fa9b1cdd500d603949b1804f10fe3f94069877f11824da49ae8870a6d3474c1109208a6cf375403580e5103a204c317887123a6084c110821f1cf23f7470391bb10da1eb49b2936707560b8c7778713208648229b3c0a3013a075c79f8e970a5e15d29b2d1e1228146ee027887f1fca1e6c27191ba9e17153c78553639dde3a5c1d58119013a3cfc8a753618c5e374c438535f81ca0e9c20383af1dde221c43f9159014643ec3bf88710c5e1fe47968f2b10514d7697f8f110aee0eac96d8f96a6b71e8443f53438e2a4d0a9acc5330a3e385a9abc7930f36385c28f91c8a60700b4981515f9e7e008c8af856ea6ab30041488bfea6a744744345351a3aa028a73acf3f1cea3eba9a7c9e10962278a9a6cd4120ad4d2e43891d520060e34708531d832e21b43d1887ea0b7068c82d4ea5905e20ac72d88729e5b3cb4438503b9ce638cc7b45325a64a257a974cfb30de2028c7098e2d23a94d0e38993429bc335948fa5343a68621d46f092e9110a21ac072921b21ea065c43f87a3207621bc3ef8f152616221c387887d26923f948198e6300da01a4434853b24de3a94900864f0c4a21cc43880b320ae432498e5349a0a2011c9a3c53b10d14c2e43f87a310de3c543ef886b1de640fc4158f1710e649bc8288fe52066398c03680b31d4a48048648db70c4a42d470b887102d2059c71791d5261540ee43f87a3032e43d443580e5110a01ac7f28e591e761c3c77e887b10fa427402382db05c221a4970887320a249a408885411f323d0c3b5908f1bfa40ea79dc87f0d963cea9a1cde125d222149a1887f0e263e8279dc77d1e754d167158e12a62f38c48c54eeb822204347758e4c9f431e8c3ef886f0fb621d443580e500d63e6473691ff1fca041408881f11cb221cc726926b0b6e15fc7a1920f119e221c87d882f1f414d0e43a8de125d221fc9a18713262d46067179180a6871e8c6e98871110a21bc7928625109e21cc7a088331e2e1dac3fe900ea62f21fc43a931710d601ac7f28e5923fe1e8c6e98871110a3bf49a18887119e0864907887321ea065c427870f1c9a49a4419887d1b56011c76f8869122a150481d876b1e854d0e43587a3110a1fe4986903b10e61df4840d0810166425c43d5341a00a2454925533f805e3dcc04e533d8082010c444530d905e213a97ccc770e5231e284bcf732139378697488851bc21f843ef886f10fe425c3d185af0e264be2975c52b25d643ca7f6cfed049e35fe6bf91f4a5f321d443580e500d6486c7f290f320a1378684b887f25d221d498b921b0e2622143bf87a30b5e423c79d931710d6213c7058de120a23f94731806b10de18ec74450519cb205ec7264de1910a1dfc3d185af211e3c346fe873920754c5e072871310d5425e442887f0efe4ba43d185af10ea425c3f087df0fb621bc98b88710c5e423c6f09051223a21a403890f3207b15dc978d13524dd41463ed92ef20a221a489a852b08b6168a6f0c7df10de1f6c3f0886b01ca01ac7f28f9921e639640be8577226a49b298bc875110a425c3ef886f0fb61f843bf87a30b5e474c1098221043e21cc443908f228a3bcc3d88fd1254e3d0c8dd92ef24924c5c0d28e6710d5425e442877f0f4616bc43a8dd310e218bc802873922a1374e8e9884e9dd7116c43453299e6e3d12780c7990f5a385a921c7fd24854cee3fa924aa1131e1c43d5323a1f6221a974c88510ea21b497480ef2646065c907921b119e221c87d887f21121f7c7928873267621ac7809329207e21c48c185c1020a3baa844c87525d203bc4369323032e) (ReplayFast.packedGroup 6 0x18c434911d1f9221f49cd87eb0fd24c544388621218617042e285c310e6086410d938f110e38ac709882d1bb641b49bf9128a62b21b47268e5923a6084c110821f10e6221c38a92a720664dfc8688f36a73721bc6e993911d114e660729388a6ff4dfc83452ef90da1e8c43f537f9bfa3d126eacf41268637549bf92ef26fe4d0c9af8f411baa21d40728caf10fe2cac4378cc521be2e7c66793990fda1fac3f4939b1cc601a44348531262a4e7c90d920d0332065420684071906221c70e8e45105620bc97c90e1217643dc43992f3259a2da48e68beb10f601a4434853114fe01b47318c5b194a21fc9928aa714ae27ec4388d5f22ae4c7c90a8e2726ee0e141c3905724ea3fe40b7817102d6057c82581df03ba2b6470a856913c2027c5478f551f2a09a4138825310fa30545e88c351782426c724845d145d357e4388873239a21ec036887f22a239d436786c91fc6415c43e830524ea013c0b7815d1a5647ec04f8d5f050a48d29cfc86f23a64c1443890f78c42472486185c3263d4c56437806910d214c40368e631baa21d4072887f0e2a1c3c77d8fa3241a101c98a90f710e2188486185c10b8a4e344395315910e398c43f886f211e4c54310912ca1ef221c06191cd10f601a40368e6310fe455c90a8f1f070a0e1c7f190571aca02dc87b91271fa242fe3979072a1ef21cc43e886f10d214c471385c92186497c2b48db921fa0944808835921ed4c56443806910d214c4036887f211e3f443d88e751fc6415c05b88732726172433b931524bd3e8e43780e51df63e8c203915d06fa42fc9cec0b71fc54e6e43a80e523754e669bf93431e8221d4072886f109e46ec77d8e6300da01a443485312402480c310887123a648342038887105e21cc0599057219247549c5c38720054c7e3b787791c2d40d65488e73151d4dfe423937ea46b48d49814e759cea21c29adc8730f6a3f4496e85c924913f5e8898f8ca6ff4d0c43a80e510fe1e4c3cd8f411baa21bc9bf82eb10f61e043658f3d2376398c03488690a6211047eb85751bfe385c6d99202a6ff3d0443793431baa4dfc03488690a62018c0368e6310ea03949ad887d009e21fc3c987a50f364804901862110e24e5c90d920d0332065420390350ede1e0470b887b0b9217444398ff9018a415c98f9009870e402281ac88710de14c43c9879b01ca40d4417887321924e2c8ba503590de14c43c9879b01ca1c4c81a887327164e3a81ac70d110e1e4c3cd886f206a17247b28f371c2e3f444019072a72f039410991d30442087c38693931df54e565e9825f17a14e2e8e48871042639d61c380831cea027a9bfc87501ca46ea695c6cf0d9634ac43d4dd590ea039443f886f1baa486c907840726fe4e2c3f587e923763e8e44390fb10de398c03488690a623e8c8e9882d10e2188489690c30b8a384c79b880724a53e8e437806910d214c40368e63110e43ec0728efb2726084c7d1938ca727221c43990d11eca3cdc71590691fc63f4405b85c91f194e2e43a80e51baa486c437938b1cc601a44348531109e48048e993918c4221c29c7d36720ae48129c6cefb1eca38ac82b538b90ea03948dd537f908e4dfa9c2c40f11154dfe437887501ca21fc6ea91830a6a1f149078407243646ec731806926fe21a27d1c8710c423e8a9bfc88721f621bc900862110e2474c109906910e61c3481a8f369e8321d4072806b1e824dfc9c2886d0a524e1c72693899cb21c549b953878b5e21fa9c2c06b10ea03948dd5383a3b221ea9bfd37f1fb221b29c0c8f90af144be310912ea6ff21d4072806b23754de65ec8bee9cc312c47304f41a68621d40728f4124363754035937910da3f648e6887b05d64764434852b0e2a4dd29bec72f20d94dee1b892d8a6f321d4072806b23754dde72084191d4d4dc682b92ba9e2b4b6c297886c9e8321d47a08f151baa0394387887d0e2a01ac9b8886d26ea14ac43480470e263f929bac86d20a239349b9c4f11fc94dc603591baa6df15d4483856e9e2b21d403580e510fe1e8c8dd886ca2273f9446080d29aaf355c7fe536da6ce3f9295dd00b115247fa7a0c06b10ea03949a1887f1e820dcc7cb8eef25764db42d792eb0e2a1c4c8dd91131fc94db643a80e500d646ec436536ba2ae425490a52bb90ea483c203888721f621fc41d935b1fb21e6c3d2887d10da013c08b913d03de21cc77a92ba9e8321d49a180e5241e101c44390fb10fe01ac7a0936b26da374c2d78871239a21ec17591d9013a21a479f852b0af24d842a393050f623c54893536d90ea039403591bb10d93c2e290853726c7385c7e8876f211d4d862bc856f0ef23cc29b5c87501ca01ac7ec91bb10d94cf62bc890b0ae53d0643a934301ca483c43f8407110e01ac7a087a31ba616bc389930d10e24734439890710f6085c10a82eb2612476404e88691e7e33bc295857522ae1dbc3bc870f109e21f438a91bb260a4cf470b4f158e5e41a299ec87b1fca47fc72c933d03e249b41528eef1b720dc490392e104a23c527a0c87501ca01ac8dd886ca29b3f448474f159aaa3b7270fc7271c3d46ee38a870f0e264c46820887c9e5b0bac43d535f90ea03949a1935f10de1f7c31d8f2d1baa4c449068407075e21fc443877f26ae0274731806910d214c49005357a6ae21fa988c86f0c761f7c988886f10ea)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec74553b78a5621a29dac30f10f94ece991879326c94ec62ea90d2a647411499153af8e4e222a9d6c7b51bae3e129d5c44123d141061879040a7530e1474553a7820648960d09224a74b116c29d8e4ca5df0d0497753a390da0d640af913ca74307bc74b4f4190de042c7a08fb8a46b20ec9af4e49a39a16bc43f4f95880e221a7d1c86d02b203fc90f5325834e040c74b5381a70215da9b5d203120a48f28efc86d0096477a9c2c1691c294a268c38ef69e6714dc34f9226a7234e44799532190e20c5c18a9320a3bb18842e08f32a62721b419d833f262647727d0cbe317ee3ac497c8c8317be3e845f98c0117fe303c1488e651c2a30f496592889bb71dec6ed5365a3a6084c9b24fa199063e829a1d3430e2621aa6edc62f0ff21f6c4144d979faa09449134e6197a6234c5e85031977e09645e04fa590ea101c9c9c21f241942e6109920ca1ef43dc43752e58c764802944cbd925122fbc8728c0b25c943ee79b906c9b7b28542688a12a5f746d456492fb23793cee548903b151d4bee97d8b34a6172b0477a8abe9c9f455c3bf91369f7749647b381591c294ace2bc8575103a4aca897c531225d40fe63b8c7923c30c5c18a8e10a6cb4d948f08fdd1c0a385a7d0d2f925394e6e4f0808513c542be857887e9bab300446b8bfea15b21fc6f587b1215a449a9afc8871c2e3f44402908ca68721d49a180e526be3754436939b1fb23e84035806d00d2018c43788690a7640fc0ce93491c9a49bc43f845b1f760b74175938f10f61b2c439916d0b0e15fc7274fbba6864d7c6ea8715273621d481f819d1f4201ac437886d01ca3f649a4806910d214ec726845b2066114c22b926f00c601b47318fbb26164e3c05a8e2b203e383443f8f3b1e361b2c7b2916d0eda1ddc70b8db71b72480c86192391eb620f490a8f1f070e0df44388601095e12b46de530b90da01ac437806910d214ec93788730afe393422d887501ca3cec78d930b21f644dc32890b89f774d0c9af8dd50e2a4e6c43a903f033a3e84035886f10da03947ec934900d221a429d8e4d08b640cc031806d10f639d41a18fe3271e02dc87dc86d00d621bc03488690a7649bc439857f1c9a116c43f8e6310ea0394985920d21f6087c43885c11f7620f490150fb910e43ec9c9530b90fe1c54437886d080e08bc443930b105e4c347ad87e9242a3f4478f90bf20d540fe9a1935f1baa3e84035886f10da01a4434853b00c601b4731887501ca3f649cd921b241e101c443887f0e261c3487d903f05ba0bac43d86cb1f4a4e3c72c90311c9a49ac7308d970b5616d46ed883d0fd23f4483487270e4a4e1479b503fa6864d7c6ea8fa100d621bc436806910d214ec43a80e5241e21fc2038887243643ec7318fd9207e1b2c7d28f25042621c49b585c30c42430a730d0311b7249aa9b5c88721f621fc6ed8f5b107a1fa49b54ddb90fe460442793051bb53e9643f86cb0e26221c38a806b10de21b403488690a7621cc9c98fa5240a3964935503f90ea03949a1921b241e101c44390fb26be3754389887f1f4201ac437886d00d221a429d806300da3f649cd887b1cea0d0c81f938f1cb24e1c726503f8e26221c38a806b10de21b403488690a7621cc9c9882f261a40fc9028f5b0fd2485472c909524d61ed47a14fa190ea03944368fd9260e21ec38a93891f42067480f887f0d964dd4934916d1b563834727c76d0eee385a7d0c87501ca4e2438a930710f621b47ec939b2436483c203888710fe1c4c36590fb1fca011c4348fa105ba0b8c1d292e110e620bc727853b1f4a49aa727d2e110e621bc93c904323c63e327d0c87501ca4e6c38a87131fca011c434921b2576483c9c4886d1fb23e8429d93871c993e96986857f0b0e1fa46ed4fa190ea039404e871310fe101c44387070e2a3e840f8814b1d2d3a9e72084171d4d3e86437887501ca027400e80a31a16345487d8fd910e620bc9868f0f1f423e5c93c915901fa052474d91e310e23e940da8f8d1c9e02dc73080889d1321bc0868f96a7371c3c43e4dd5a6be21d40729343032e486c907887f080e221c87d8dd52736398c035806d00d2018c43788691d12013c389870d1df64e4c109938d1e4a4e3c43885c505ba39d436593251eb61fa441e8fa2a6d73f449b592669eab455c90a4d5f8f624252992c86f109e480c98285270a8a376a9cfcbbf0d3a2f029c9c70d00d621bc4438873105e213c3f493929bb721fc70b8fd10eda499a804c7770d36489a73ac87b068600bc04f8d55262b495c4688f749d131c3c43e539b90ea03948dd539998022ffc149828711114bbe19e8e14a72f21bc0828f96a60f00bc9834dd590ea03949af8197243621fc6ea8847272d375643a80e523754e5e731819723060414437810b0f363cd49019397121e21c27a0c90f24054d7e9a1935f1e823754436938725de4e6417591cd10f54e66437886d0a5221d4072938725de393472c926f27324834203887f110e4e6c731806d00d2018c434911d1f9221f474487ed0fd61fa498a8621218644b42e285c3211e3cdc98f882b20d94c5643f8871262a423c3da87b11e8639d48045315a2ae1dbc90a8f43070e40269c788729d1321bc2948e8924064c34310887310e24e3c0419008a73721b429493891c994e66437886d0a52393472c926f01ca4e64731806d00d2) (ReplayFast.packedGroup 6 0x3d462dc92838c663b82838c10710d1436681890d910f9523ea4790710b5e21fa838c2e510f60ba4a47886d20e23d649419493063a3d42a4bcf5907ae405c427538d8e264e344354f59a84a3d62a4ac8750a0221d43309270a92722143c386412009524638991fea91f0b9443d82e9110a1f84941948f0f0e4012a47d48f05ca473443d548f85d2221418f863b10de5224389886aa91b21d428086431dc1522e3148694a91347dc67f4eed910e411477654878e1e21f2a42d18d24d9520e58891e316254dc69b8886aa90302746a580a4a8b721c40cf945aa8ff0b8c1b891f8a5874b0c438534790de398c03493472401463e5f48e61231d4f7e68793dea8fb39640278e4ca58b21c43fc92c5257d44866cd9120a8f737fc8f64da7a6fe3d147a187f71b4d397e0568e5ea8f3482ca3bce31231951d676b919718763b567648ed51baa3012967d2cf254d36c60868111020a3f244344da99b5236c493754299c9a232c2d154218b2a508482e91e3033e51ca95fd2bf10e1369e92e8da7285151ce439882f249141de83b886aa8e321a40868047004e093c03b91ee9a9f35446a74f019e02385c415884ea8df21fc36591509cab509472a546d9a163842701cdff1c064232a35cdf91bda385aa34caaf15622a9c8e291aca8cf065c90754658e2621aaa31d1d51ee6027aa30ce59009e011c726854110d1517e79f809e9a9349546a49212a8bb1e8c43f51f78f4621fa7adcf5b0fbe484a9f4d3e923ed3ad643580e51d6950e64f0807d13c53b167629438a8b747548015459a3d24cdca2bc25910d143960948e1499ef2b042c48abea32f30f48cb8cf721c9515637586f11c253a7e43d887d04a23a7aa29c86f021a4f9a97ad04f03423a2a818d03125ea21a28ccd1972332439664290e4a8a3221c41793289e73008479c501b96222c4c80d85cd10e5513e2e4923ea6834d04442524590e2491448b9240a2534dfc8949068a89b3da454752af86be4abc43f544b84260922a24c8690a563932a23ce631e2a17bc7cb54418cc2199ca2051cba396221aa22c6cb10fd510e367887ea883221c8e58870a87f1984333887106fe221aa1ece631e2a17bc74b543b90e2068474b8d191d153b1e43a86411dc13fc63228ff099e701c405351bf905e3d12a0ac7a31fa21f6c9864d21a43e348490e4fa1813a3cfc8a5541990de04549f3541ba83650647d0529da832506c94e4da1a83650646d05199a8364662a0bd417282a46fa8cad417282a465275fcebf19e53eae75f8faaa38750548e14eb3a82a3aca848d4152121439ea0a90e69d83505c7604e4b9c963b1a949d41525253ab6a0b94151d59465ea0d9196a35b505c8d650e5a832439267bd41b19ed50e6a0b8a86a86f505c5444e579cae2a8aa1acf2524194f9e9f3886e9a4336046908e14a86713bc7f252f18c8a15dc7f992f0a86315bc833d0670a5221baa17c7df24014d969918f3126ca21c2a16c641229550ae298914aa853377470954278c86478c0cf906310e21fe483d90d2a84b1f841b98884a8473c7c1cf924ca843150c0898868a83f21fc3bf8e6e9e474114443866d0cce21c47918872a29b21fc3d1914ca83b3cc47398e86a75721ec34b93aa99eb48749108cf51a52222275ac06b23fd4e764359205273a444a734c86d009639a27cfc5850afa222a67dc047061e3f929dace5908c24ed47f2533790f6110499b4f098a523c2274ac48f0a6217fa927c55d249d49469288e9519f62222769c0fb021238528e0d1c11da637547cf4d1b9a363852728ce631cb213ac8f94e559cc617cc9cb51e38356478c4394ebf9cae3afc5538e55151e23245484e4ba82a392c5178a2d1ca23ad26eacc151baa305aa0dcc5b283621ec7618c5ca837316c37b8c5ca83321fc65287a51945395e72b941794fa3c5453f541592c2505443d844b12bd50564b0803312bd39565508e549d6b4a4c75a539f9522155454752f5a5ea4e7c43d541399fe1e8c43f53739cb24dcaa08c43d0a5615baa07d18325fe4b6c2b9530ba5e64c2c439540d816e134c7088e2b1ec9502e7e88f3ca813199c34a4cff80d646ec4364d43810201fc8ea8d4319fd501e46a9212a7eb068c9fa54058f2a45049584db59b6a15d2a01ceef22264822a00cdf51c2d4ffe22d9204a0cf14ac83390f2a7fb2efc12a8bc0a7f715dc2b893011e2a4fea8bad17510e54fee434804727b94fe6308903b1d1536d66da92c0a7ef0bac92a53f580f6400a9f9d3231cf54fc63308694a7df1f848868f3f013a3ecc1d590049e5b22148ab87731e5a49529f6c09d014a352c6868e109e23381478853eb96d2081c5b353e984a2426a9f3c0771f2d4406027843d22024f729f2c7a310da1e8443e804f25fe18b42b88ff327b94f8e43e8e1126ce0a248fd53dd888e4f7443d53e18e6641ca9eec43d27b94f7e6859002a7bb21a403b93daa4af355492b53db889210f49ecc86927af093c8f752b581fe4ad29eace730aed4f4e80888d123f54f3e0cc93cea7a34cbc9845207a40e367484d53cf809e4cba6c9cd93111540be9258857205d4f3650a84d314254f2e7a18da7a4ba369c92452b990f61b1495c53c58f464f129e4c88523124f1e16e8ffca78b21b40829182a7873ecc04e53c181fa4ad29dfc7ad1f0a149478053bd90da04148bd53bb8f023cb472753b9872e)) (q (ReplayFast.packedGroup 6 0x21ec6e280e51af2543c80c9503110e22143fc900f0efe21fa7c5c7091f1544ee2f2913aaa1f396422d8eaf9d5e4f62a81cddd220a540aa86d50b06d6221476d90050efe21faa85c36b0c762212817d02f0e85541e43a888510fe1dfc80780e50ff2541aa84c8850efe404c7b4550790e25416109921aaa07384c265887304320f0c7fc5501910a479e37c9004a78735e42608f3f278549267068e0b249150ae4388f89119a3f3a7b4c8711d16413c7b485769c133934704920aa9ff0dac44286371db653fc802877f10fd441e72c93b508ca21a488391eea9ff0dac4428637038e21fca7f86f310f650ac2dc94f123cd53fe1b586f9110953f69da886ca8573ecca15546d8f4e33fa6a8cd611aa251b2a7dd00f0c1a15da96acd7921ea4b52a15c09d23b200bc79f942b10d153e644287f91e9d53de113904510e219fc44354f590e2475480154f3804202729dfc047009e21a472c93bf28c23d0c93454f181ca3b8aa77d4ab0a523a5a791c23121ea3c8c74954eda8de21eaa32c04f28c950be320886f0a6250ba872c12d21c947461bf819f23a153ae2d686411d2553a6436852b1f91388643f87b51fa238843ba9150a9cf22141a18ffca2a700bc0504e458f46213a70ec8871c3a39148a954e590de067c86e93d3a2c644426c5c87d1b02362c9e952afa95e4abaa71d46710e95386436879f24dd537e7ac9200a9bb039490754dba1ea065c77054d99e06487a7d6d2771b123fe27e1cf0329ab42d46b392769cc32fac7308be8a9a72404a6954d1a01a485283ad07510e5534ea6994af0be21c3c43e94d129aa21d27fac04f1fea51f2a6ac86b00d621fc2dc94d4a9a317c438794d3295e21ac43e94d100d653529adc38705b2485277fd03b2679534643f886b270e43d46bc87df110a1a2490d932329a2101c44387e90e1e21f4436804f107a3bec8dd8731038641a477f935b243d534ea69870f10fa21ac87a8d79270e21b4027921d038646eaa61c887105e15fc3989128a9a721fc2f8870f29a621f4a6194d590d635e4a3e87151fc9530e035886aa9a721ac6bc87a319fd535e435806b05c64b82a12d07d10e55346389886b1af221fca6887a319fd53463ef94d110ea5094a6b92131e3e352492a871310d635e490790f5299a39ec43f94d30e1e21f42f885e70bd651f483e94c31a7e4aec902806726cd34fe43580ad016e4d9c7088d3f1fc9530ea619272a9af1c4ca688d790fbe221490790f510fe534c387887d0be2179c2f5942529ae53040a2814f10da21ac6bc8885241e43d43d1947d00d64aec0ea8d0f29aa3f0c7f2915d05ba4d9aa6ac86b29024d9c7f287a328f9535e435856f29ae01ac95d935d10d24bc483b54d7887a21a438a9076a9a321fca6885b929a61c4c3ef85f10bd65094a6b856f10d635e4442806b1e7e130c9ae809d10d2235443d94d51f5a21b2a6bc87f29a2534c389886b0e1e21f46bc87df110a509419e8343068221ec035850129aa4aec436804f020a3f940ea8305061634840a794b0a9a350943ef871329a221ec43f94d310d635e467f94d590fe1b2c8b554d38fbe2214a1293baa9a322141759254a99f51f47f2507d90d641f49b3830b00ce4dc28e4d3bb239153366bc868729974c8c9064d3ba77621faa61c7e910e64c8c7c691d3211e44d47f04ff58b6621b283ac82f0cce3e327d6c1151af2221427e85011f5a41d48058d5d03aa343c978915724aa35247fa52f19aba4bc4a618d3b0139532643d94c785d648527e1cf1f22ae21d46bc920d2646483c87a84b70986434c2b781d9298205147e181d4a98b15bc87a85b9241d530e97894b0a98321d40779466a97f462416e915c9c8f3c141e58f8d07820f2c7234fa19d563e82971ce1123aa021c95f517d8042421284bc06b2612343484b5085a10a45f287ad0f525c552f68e48870a9770b8403a830925b152e6790923aa76b116c9da539388064e4aa5bc403081239f444353dba7b621eaa5ac87f0d923e3aa59c77d22a14abe95791509f8701ac7e1886b274a21a2a58c0a5290251b2844c02321124bc2a57c7a510fd4bc60108f3f0add369e6d388729e2b3c549784d2b8d9234aa9bac71526e9395e72b8ab8a86f395c55b4e4b9c9650daa56c1af033e480aa55c54310d2048429f886e9af303a443584ff01de21d2974c6eb25d14eb69d6886ca7f33c7c9fc53bfa77e21b2a02c79d28094e3e9c7886a9f773eec4364f0b9e1621fa6becd7d1af145164819144a93f527c43f543ba87621baa06c0ad28194ed69da886a9e8304147a04eeb820a3baa9a4d0f526914b7e33692dea5334a6444252a7a54e21b2956d2ad10fd4d1e03593469e3b3c744374fbf9f7e21d27e2cfc510e94f069e0886e99f733ec4354f2d8ee23cb295ad2b510dd50ae31b942aa74f4e9c4375325a64a21ba724cfd91c914dee16f937aa2bf00bc8af535d887a4d729d2d3a510d940ae303902aa95314a49114fc99f9221b2755c6431d553be63d18ef8a8ff01d4a3f5051a1ea414295dd2bb10d54ac6958887ea6ef4ddc43454a7878e0fa2a52d0c92169528e3d891c8a9431dfc9084e218f3a3882a4fc6c9224e1e743ca8fd1263e4ac2a4ec82f1f19463e5f78bf1231e2faaa4dc6671dd952661bf922aa3bb4774438522b8fbe3d648ae5231a46223349154f519ea221d27a3c71f1e8d) (ReplayFast.packedGroup 6 0x506e74a941a9b433a546d05417a0364ff486c9416a32b4ff48ca4eb9a7fa3ae271ad0d91c693ab680d93fd1d5938de86c8e369c73436471c50f1a03643c27d5cfab20363aa2874d01b1f5643a2a95d01b163554a686c8bc8aa4f3a5461c4e579cae2b42725ce4b153d549672b8ad2aa47406c58f5521a0362c8aa8fd0d91795547686c8bccaa373a5461d55199d2a30f2a8bce4b153954566578e1ca42f0b6490b5405a2a24434a028570a80f501c8ae4f89942a4b347c45513a2ae433a821d0f526e939862a085251c2d4a7674a8be317be2fe46068e651c46465c94e8c3b1cc2410aa88d04f1d45477e0cf917990de01ac74b5493a9261bcc44253d3a7a63bbaa87d04724c537760cf8e66a04f1e7c8134ea39d463a2a7f3c6f31fcd540e0358873033e3a2c801945b22ee356c05991f2a89b513454852519af2140473c907ca5a32f645f794759d2a51d289ec86d009e44f2689c4fd0d29509698687132849470643a8197243543ae87591c0a23f21c444391bf0ce6447c79b50879c964ff480d90d91d2a2a745598acd1ec22c7c59b919d1d663aec7628a99155e2b247658b1b166a46f48d18e3d179621cc5b492cd236a470c71d8eb9179246b45ef919b17e643c460791b91c4646bc71b8bef28eb302ca3a503190e606a4a1b51c590da4a9c4198f0ca86f21cc0558ff89d7f3964230907d10f944469659395231644447cb5221a44221b298ad31510f5520e7a186ab1f3d3eae72b8fab290621cc75f8cf715b1520e72b8fab1d7e4bcc56b4e579c96395c54e948310e250dc8e28aa6a907392c72b90a11539406e80d948310dd436686c887b2062421c43e4fab95a23eaa7bac53d0fc64802849cdeb1bca3cc499e4e998e423a6281bd03710e9392e72593fd94b235e452b5087a10e4ff443450b190f6093c19d90b121263dd4152801b111152764398673293944ae437851f22553d1e63b8f4718f13e2626a88729a3f0dec443521786fa485a964cf611d9e2b5c9798ac8a81f4bfca0790f50ae154261ae8f029e331e042d785291e3140263f485452011444603c9110a20b21fc36387a122a14a269448886a8af1a74a2b501990da52bc1aa8e4d08c221f26d7c87310de4174a72916320ae462c1e98ff89b7336e46d7926e9b5739346d592689d2b30dca218c349a4705a485a52ef809e21b297ac34110e24bd4977513ba646474c7a24dc58aee36cc86153d183324f42704cf1f0ff23ff29f4c34327d153f63548e16a0cb49347cd860d25b615da954c5ad27e1453e7d08868a7d34fa443f51bf910e19cc8df512fa07615d2681c5b90c4e1a529f4c6cb10f534a678f91571022484aa7cc8850c5653e26bfcd7f204533d6170830b25b14886a5588f1254d52ae9348e4d1be63d0a96dd2db295621b268bc921109d3e2e0728efc99df534c34a4fa18a563e82a85c6411f41481e87a85b3241d52ee1bb94ba9e5f396422d8f2f1fc9410e5ec8ec917ea30228bdd157102e49527d9c86b00d23f9276dc6671fdd42e685c88749f631bdc7d851658b661a52683c09d1a0e027aa7fc88505d6539a97dc87316ce33dc97d550d86d6221431d950d10d653fc43a80e506d622140e3916521ea3b6c43f86f90de621ec3bf8fb325d3457c04e550799fe21aa76dc36b110a3b6c43f877f20094596a8694ff06d622140e28377038e3b6c907887f07be0f748b2877f242145964358875110a21fc90794131fca396420188870df21bcc803887b0efe4594a838fb323b2403c439809d10d21fe479f915f10e216bc041808525d245ec8218485240e172c43e92390d3e1b2420a8fd1215d5436a7f887506d622140df81c506ee071c76d871110fa5434a85863b0df23ecc04e80a31e7e33bc7c5920f243621fc1ef83dd0806345c44386f310f61dfc8ec802d22be403c43485af0ff2123c2989221243a33d44388d291cb20a9475b93e89f17221443a86f91f66027479f80a30c7643d47c58d03225e21c48a7886d29de15bc3bf887ea29f21f48ea830310ea43d4442835f032a453c43f8eb70a6214cc28f877f10d24aa43679064a25f22147d9809d225e1bcc43d512f9e7e43d4011915f10d21dec298912f229e53f47044f8b9dfa2212a85c36b110a18ec1b588851db640143bf887eaa1b5434a85836b110a3b6c802877f10fd5436a86950b0e2253fc1b581bf038a0ddc0e383751db621d444286eb1f161bcc43d80e51af221f46e2913b1cb2348c22d886900464f62691c8850de621ec43e886d06be21fc90e877f21ea348c9808e950c12403a691cf4b10f944ee89d85ff1d2a14a47a5886c9b8b22143758f8b1b8a1c54379887b01ca35e443e8d23227640642ff8e95220a14a4434886d00965422691c7150de621ec43e8e591a46116c434802327b1348e438887d10da0d7c92c921d1b1608b46828d23265e4b2468f8f88aa1321f4436835f24b248746918d05045a43d46c5887f10e654247dd8531259221a4689824f25a20a94928550daa1635e4388887d29fe21d41b58885037e07141bb81c706ea3b6ca8680e50de6371443d86eb1f16540c6ee90191cb2543c436819722f137764388ddd220a384c4398e250996084c7fc83c90796413c7088ea31d0d540e43a88850dd603946bc950310da065c1af91df10d221b40cb921d1cb244ec74a550390ea22143758f8b0de6))) (q (q (ReplayFast.packedGroup 6 0x1f7c8af8533105221ec3658f4c9d0321cc2dc8e63110a1dfc3208e81200a53c44378f590fb6211c94c944723764a9aad3c73d22d554f64438e632a7a1004201888510ea19042dc8ee31dfa21cca9e88870802100c43a88850efe19042dc90051eb2221474087db10923c74437929925b60414953553d90e6398ca9e8d7901ca039c07188750b723d447638ee324ca21bc44285610ada15ac313855b287e21c4ad38f5906e20dbc387910525ee34ac3d1886d020a3a5c8f181a31d6d34ae39c91509d6f21f402785b9295e1e6c8c18ef90276064c77a8f9d1d6e020c8ea93671c5a4cbc695901110f63cf4a2b8fe923d636746ff923b1c2d569e442939710da1e8c8e6955529914416313856d10de16e4882886d2b4e1e8c92151058e1e21f44388887287e411c43785b91cc6013c9cb810507460e941b8836f28763a5c0d191050d9621ec0179153010647540ed936702aa064c69594af1d06525c8c384ef245a35848f9510586de0dc4082887d009e21c4a1f90470b72221c38991511e7a1d0ca579183230e1c54990813b032648b48f98f9d1ace350aa9ec8871cc654f47d89105080e4c1c43a887b013a16e48e681510296460a882c8851cc63bf2a9ec873110e398ca9e8407260e21d443d85b90f0244148e686cb10fa1e8c3cd87930e263cf4436804f2af621bc31990711bfe385c423944ea6eb21c495d8fe527be4d9c185830523830b749a8507190f647b479f844120e247baabdc7a310da013c9e2815125763f94a40957b014954f64438e63110a1dfca9e88cf23823d643ef939710de21b42d78f991cda051cac5921aa3832214802863b0aca1584320886f2912486c8e09374aa7b22143bf8e6310ea16e43208ec7200a3a047ac939710da1e8c39e8f8ea83738ec71e95292a3e506a817c87f110a1b2c3be902ea79b4f34a9e55b9a68221c2adbc87501ca46ea95bc87501ca4adc8ff81ff016607e474b921b0286027469e94b0ab6b1f6c7799220ab671c54728554584725512ad8d47110f55656437882f1e1e4e24aca8f96ab5f3a4c47e9264a73321f460b939925394086436804f262a3d9c81055ad8f423be443e81fd257556ae983887aab530f3c8ba55a790da1e8c3878e4510fa5644a3855a58eda3cf29b8ce7926e1568e437836f06e2437c5968667218243846d095291c7646d48de8b352a563b2c5648ac12616192c3cd8f0e9b43305c7589319217621f481f8da0ab433aec9fe559f8d963644acecdff2b3748a447791ecab231a0c3259590ab33557443f5597821e462c827838b1d1538a681f8e291e8d3af67598ebcab2b4b6c726531782d24c5aac9d1e320c651caac8d269084249baac7cd7924c9563611f91baa3ef21c431587f90cda4afc6cc84a91ec947868f0922c9dbf39143d1871526e636ac9348e0f1dbd425e43694f1212e0c1479791f71c99562e6d8887d25b621fcaae87a31fea21ec7758fe5060a425aac4c873044a3fe4a1b80b32695368686c8da11c29561e6aa9314a6570a249955585a7c63852950d2a125394216983887b0d960ebc77e877d2109432e4f180872195560e829887ca373402c7f28307237156061478888a3df21ec8f691ef245155fe75c8a15238555f643687a110fa013c3c9879b2746460c9e292db02123b4c91f8e311c2e170c438904f070a40aaa6cc86d067a0d0476994d8aaf7342c9b34fe79fce2212abcc41b247547be477945723dd55deab9821321ea486aabacfe506160c1480590f126a155ce38a870f1fca51f443e55718d961e8c8b58e450e1e41ac38a876d1c1621f47f28f171fe955be8c2900aaadb221cab2cf372ac955ae984807b267d464e1c39192aad344847b255679dfa4012ab2c88720d2494c41688071c2536f67f292e1277e21caa67c30f299d46e69848d0b267d43c616e82e320ad53cea79802105c652c274cce990e8546be41787311e89432e4f089e3269e50e48654e25a07e38947a34e3790e633dc5b388711682406c71d952921b22f7c71b944d235e46b487891b89d7b3aec75e8a2f1b7a470a842d4f3210a0272ab1c5af1d8955860138e70aabf35e4280920ea68b13549a28e5ea94b5294439555d8efa1b2c8b5501590664052a9cd53910e9556e38a91f2aab315bc2bc8db3263d42c60b290b11c29552eaa5848b10d21c3c43e80470912398c07287151fc9555e6b093df1c2155569f49196aaa7484c69e8ffcaa9b553443a5515aa2a21faaa8c5012811553e820886caa9b14047e350d9982e21f46b6935526324362a9fd53f10e93e4e7c98874aa9721d42808f5110fd552682b902caa8f43fc3a15545a0a23f927c4cd51200554c68de9530a1b34a7485d4e379c6e2fd486c8c0f1c4651d2a9eca132a7a3e249a252fba5f621c2aa1d19d23522d0459a90a12a5646b48d98ecaaa8338f4a8f52dd95824b7455f553f8a023b827adc7df110a0dfc7ad55398b5a54e2a9eca151cbe284aa9dc64b1d2554e643a85011dc154de765952aa89f147ca274d17905e345aa9acd611ace3bb2a99c37f1ff954c68da952f9c7654a2a96c4b5248143c68cd90f09d530dfc7ad5197a2ae4542762c86d21ae14a43bc876f254d463e798857aa5f7384c83d92fa9ff73fec43652fb900e434aa80c8850efe54027fdc5af1ff5406e80d92faa1b343648c753fda7fa3b1274ace95232d) (ReplayFast.packedGroup 6 0x1e4c3cd903515322abc5678f612a462cdc8ce91b71c7a547c5f1919f0f42305c43e886f06e20dbc9ef8e2526324c2c5f490bb15923b2ca958b35237a46d471d952921b24a746008bff26720a4c14391d51f3a02848729302a2472d9c5968fab21de38e455389fb10e64e6c75e93fd1c962acca928fa92a422ce48d891911c7e547481a8a99155e2b3c7b09523166e46748db8e3d2a3e2f8c8cf887d295e198c731886f256a22147d892151f2e511c6b78575261639cc5648f9d1d96020ca959367166a46f48da8e3b2a52448c5f18bdf17f221f49b3886f288e15d479e8e63256a221c7cb8d6f230e399c8f18c83195e371c43d8be90dd2368473b947f28ae47ac6e088411b3545063d0887d295e4ad44fd887327363af49fe8cc5110a3ec479f80a101064d9c97b93df17d61acc5f452f790fa21bc95a8885242a3e5ca0c8d6f10d2110443d9123a6f60cec89191d505123852998ce63237539de4378e67288e50648f1857510d244d473b9330a80b16e4a0292f7110a101c39d8ee09c0f454479e910d0ae2381c3cd9140a5ef16e4a788e6325ee398cac652f78efe16e47d88ec70e823e3c79e8e070f36027479f910d228215c2a02c5b9280a2214203873b1dc150163bf886d0f4616e469550d7910e1004201888510ea16e43208ee30efe3ec47318ee11ef21d0486b886d208221f47ef9404a1af16e4320877f1f62398ca0f887d061e435c4379077229d435e7d88fdf21ad3a0643988871cc63a042008403110a21d43bf86410b72401477192f710da507c7bc887d061e21247f29299277d4bde4438e81080621d42dc8401110a1dfc32090051dc6398c7bc904110fa2124a5a4e8190e6221c7318e8110ea039420388cf110a1dfc97b886d0b5e1e8c73791cd10fa21ecaa2900525324e24a5555458f4621d40728e630c7618bc984886f10e201ec04193672686486ca4b8713288e551297bc87501ca398c8dd4e81999e54f455390df218221cc44389fb1cc616e4740840711ce441466290e125ee21b456b87a3239a21ec17590e929e23dc4438939b013a3cfc0118ec510d2370c2959513242943a656b887310da33dc72b8fa92a4243a420285b90f46473443d82eb17d6320c6578407173a239c5b389fb1cc6189c3198871168221bc596939b21de2ce475e8e3923624ff48c88e4b1c7e2acca8e8acd250a3d84a918b37233a46dc71e951f17c62fdc6e1921522ae0cfc737916b10fa510c67a91fd1af24994823871327ea28bc81f95911c8a373c9e691c31d723b04a348e37217650ec98c55919cc65644325886924de008c02392db27b147f643e82eb10da16e48ec809d26a221a413983050a5644747fa8de123f9370e20285b90f4647345f58407173a2d9c5a0887319ee395c7d49521165a2ce48d891911c7e547475e93fd1c962acc5668f612a462cdc8ce91b71c7a547c5f18bf721d243bc71c928510de21c46418caf11ce398c1b8836f0e1e1c4c6e593cd1c4a28bc8e18eb91d8251a471b90bb19524c641f7943aa64345ac91dc73d24c94bde97b85b929e2398c8dd54c9a2ae1e04a6452f7aa7a21cc7408887080a44146628c83195e101c5ce88e70b72333c5538b6713f6398c313863310e22d044378b2d27363eac75e92b521de4ff471c8e4b1566549497b91570abe1dbc3c087790ab24b7443d8beb15222b341758a991da24854557952123762b2459c870f1af23b3c8d8887d24ca548c8c88f4b208e2cdc71f93f5233a54749ef91b7250a3c3c71e88330c961924a8f931f17c648ec5fb841b2b46168c56c52f7a1be4304667953d1d02221c2029105198a43842038b9d11ce16e497b8d7901c6037c93293210e1e18cc437941910d2398c77791e31f2e045ca238627208e4fd4439866310e24ad45a085b910fa013c6e194430d9621ec1758cf5242a0cec70a835927c6020c7ce80a11e7e09cc1368cf10aea496c919812f1a5a56026e1c87d154e27ec439939b1d7a4ff47258ab32a4a2d9c5968fab21de38e46418caf0b72221c731916b0e26454479e874315b21e6c3c991870e2a372c4208dc31f524c2c79d9521159a2a6459c8f61155e46c4a918ac923222cdc7658e3f233a54aca8e91b7166a38f48de951f236a2f8c71d919f2a522f7c5fc8d9b0aea110443d8beb05d64b646d04d9b9c0244d43df925f0f82366c946927ca643221c74088e70c4e18cc43788730b72101ca9e840525ee35e4932904727ea2a9c4fd887127363af49fe8e4b156654945ce8b4116ce2cb47d590ef1c72398c95a90df2182333c8828cc521c2320c65783a506e20dbc387887d009e4c84365887b17d64f7ca4b8f0f211e1c546e584ef0c96461c8f993cd145e2b0491691c3159a3544aab8eb91da2028471593951d8251a4a9080231eca438c5648b391b3a3b3c8d88e412a4646448ca8b371c7e466c8ce951d1d9a46dc5f0952b1c7a2fdc59a951f2a6236829efc86f06de392c559952516ce2cb47d590ef1c7221cc66787a30f362b649858f3b1f522b3454c95211ec22abc59c952323622cdc8c8919d1c7e46dca8e8e3d250a547c5f18bf72b454fd69fa8870a64321c4443916b0e26454479e8743295e1e6c8c3871510824c848f9922d27be50346b3934b03764ccc98d52f79cc646ea882c5b91cc60e9c1d7877f0c8253c404e8f3f2296443496d8f970efe)) (q (ReplayFast.packedGroup 6 0x452c8f181a921ea486c99181f125c60c3475a5007a9d6553c0728e6322e24a0c437887f0812084c6ee819f1eb20f7c1bb92e1200e47548c4862f20054a0e740954f10fe1dfc204928310e21fe4742528389de553c07294eb04264a0c90d90f50c7621fc3bf84091cc645c47c3887b0fbe3f9a7c3d15f2612027417091d4a507553c31d887f0efe10240728e630b721f7ca0bd493200a21ec7d89416aa9f3a04a758e6310ea1904aa783a7075e21fc2dc877f250621bc7c08eef1bba511c831887124c635e404e8f3f02964dba941c87510fe16e43208e8125063e1c7b78870a50721d427292829f0f21fc43a85b90c823b8caa7887f0efe21d42dc83af0c823a04a758e6322e202749a88f3f26ae457c1868f87210a3bf443d887d0d965162aa7ce8129d60f84aa792b1299f377443752b1a56213947a8887eaa9f21d443886411ede16e443f52b1a56235e47a8887ea5633a0473188750fbe190443f85b90efe3a4c80788592562423c43e87a32a9d401e8b891d5200d4a466ad8d671d6951360b1944ca4fb16e4867936122ae1e04438887b05d64c240ef9214a8073ec47ef54eba9d6398ca0180e52375500e4398e8110ea199ca758e63224216e443f5121a4ca35e48dd54eb90da21fc2d788731d02398c3d194eb26a62214890887501ca473443d82eb013a008c434852b27123932890c87f10da1e8c4398e81105e53ac4278f5909de372c38a93530b5e398c3339121280649f424d92911d42378c3bc94ab22d63964a67823f1fc9533e333873d24c9500e43687a30b5e398c3198ffb29e24e22a75c87f10da1e8c740882f0b5e398ca7583e307c2102443a8f930cce189c319926521e621c44378d791c9a3964a01520ba93e21f2a75ce8129d621b443f85af1cc622143bf920b10ea0394a0f887d061e533c3cf84ef26e633ec434852b275a3e1479e87f50e5e41cc48c9252a99f21b443f85af1cc6451472684ed299d482e43f88850efe21b42d78e811cc6199c320869529e239bc272887d19f60c3c4348fe5276a14aca3e920b0f3e15fc39e9028a9d721b443f85af07da53ac41787a3109e3d649a98885080e21d433391cd24ca21ec39e82eb1eab3d548a8535390fe21b43d185af228a42a470d9414a9d71004201888510ea199ca7554a98f0211049b74f5f90de21c40cf82251bba400c74593f506e245dc1e7934aa21b423c980936f221a382c70085371c2d3a064438e811ebe221420388e7295221d443f85b91cc64d4c43792a11af23b8c9328627208e21c40cf8ddd20060dc4041870f23aa415c43e8305009e13bc8f952a19cc646ea865c86f1bba0dc4387937110f94d4e4438e811ebe221420388e7295221d443f85b91cc618cca7891baa95321d443f85b9110a398c43687a3239a21ec17594a910de38a48ec9353219538a6437886d10ea398c6bc8ee324ca189c8238871033e3774a77900306e2393404190572b65432e442886f05d64764434852b2ae552a643a887f0b7221b43d18e630c663d4429494f109ca55ca7afc8871d02398c7af887501ca100ca5491bb10d952a643f8875268603942d7941f0f461c4c43e92bb03fe525ca5495729e671dec3d58f32a8733cfc04e534f93c2278c9a79439219612cc7148e1319ea21f460a92a09f6b107c2bd4f5f9d023d7c8828fb49cab1e8497f955d10f94416379887b10fe16e43bf86411cc61c3ca78887d1dfa5574756887125fe1ce47c74ead9f6219040cf943d1fbe452a7dac87f0efe19047318fb51d5a40141d38f97075e21fc2dc86411cc653c4882814b01393ab67408f5f1f6a3d646ee887110fe16e43208e63108e52d48e6887d10f63ab472a947124f2511c84b4ead90fe16e48e6887b296a21f47c7877f0c82398c882955d249a183439e8694aafb3544916555d8aee4c042b892db10d23cfc02393d89b67147c91f8db301393d7e7af86f310f63ec443786411cc621fc3bf85b922be53c404e4f5f9f6a21ba6d9cdb31ebd3ed632088871d02398c43f877f0b721f7c7da94f1080e44141d78e93260e027443d8151239a5574abe4e819d0221fa76bce651dae37546045417a2be0272a8cd519282e3ab45f88c0b1daa43aca8d952723314f5e01193d6aa7b35948ea4e81910e398c740953d10ea039420388850efe501486b863b1a565224437540590ea03942d791bb10d9435e442877f0de621ec0728fb11cc602748af886f291234aaa9ec8732a7a3a0486b85b9199e3ec455390df21822d9c44389fb1cc6501432086270c6622146628871168221bc5968407080a239c870939b1f562e746578c8321d23af487793fd1c724ad47258ab32a4a4cc48ab855f0ede1e043bc8559242a4b7443d8beb15222b3454c870f1da22abc43e952115923d2c59c8ecf2362548c8c88b371c7e4674a8e91b7250a38f4a8f8be317ee371c6bc9265208e4fd49ef95a31e1e2b6441986490c96168cabc931e9b8f398c8dd533190e221bc5ce8b410b724cc46bc80df24ca411c9fa8d2b1cc621bc95a8c83195e437c8608ccf198a438444285b91f62371c5538873110e52bc3d087a30f361e4c43e8ad9009e450481a92151f2e511c8918d6f0aea510c3658e7310f63e7467a833b0106561281acb67165a3eac8778e3913f621cc9cd8ebd27fa392c55995250f462b647d49521167246c48c88e3f2a3a) (ReplayFast.packedGroup 6 0x10342048f151c52552c4378e6310da39247ec887b23ee3d641cb83a507460dc49868dd30e261c1c4398f63033e4b6c752876f0ef2507474c886921b638ac82b955b24ee3964a424e99a5b604342bc84bd1d3150760cf836f072e21fc203941d207620ac3d890ad26fa4ee274cc87f0ef21dbc25d8445087215740148e710e8642bc8938e990e4e367c6ce94b9239d3a9696d887b10fe552c4378e6f211e454443e87b128863a9447594110af6052c6cb941c9d4b21a4a388e71005215ba8fbd54b10de398c777819f10e60394aca5353a18e55dc43f84071e2a38a4aa5886f1cc619141d386f90efe511c77791e326a621c43fc8ddb1052373c8fb911f10e63a949918e8121ea3ed2740c8710ff221fc3bf86451cc63a04436914d1bd6151ca96918ea6a738a4aa5886f218e398cabb83a71dde191443f8409080e3c540cf887326a63a04a75886908fa123479b95010fee3d92a80c5b921ea44ec7da52bf90de486c777932323c64afaabbc87f1c5255dc78a88850efe552c32295011eb25064434847d110a1be492687f71ec955deabb886d0b5e21faabbce29110a1be4abb8e292a96398c43788850c8a48443bf887ea42322148028ff31f3155de71488850df2221478a957710e238a473f877f10fd55de71488850df255dc714954b10de398c439819f110a191473692110efe21faabbc8851c521be4714954b10de22143228f1510fe21b4442877f0f46493480287f51eb21f6ca2392a69e2b431c44388cf1e2a43d443f85b91f6b039490d4f15910e431c203888510fe1dfc71486450df240143ed8f592a9621bc731870f1f36211ca23887d1fe642a48e6887b24de3c5472691351f6a51c2963d2c71eca21f4715804f20ae556a917c86d0f463b8c72690938e2a4dcaabad2db26793a0643783a70efe3fcc7cb54eb874e5062799c7db1e6554e643a863f2a71431e863887ea82f041478e50c79c5221d42dc8f5c9c5313bc71490c7110a505c43f840901ca53ac7318e812aea21c4310886f291256dc43685af1c9221ec17591d910d2398c436852b2ae53a0607286270c66432c4384e2989de38a4740886d1cc656da740ce8129d6431c4429417081238a4aba88712686405c43f840701ca398c2d78e491fb221ec98382eb013a3cfc01188690a56424c9b091270f621cbc8365575a68621fc0728e63042655d490d90f5239a21ec175809d004621a491785312aed48be072886f1bba4a441b89350aaef0394abb4e2989de505c714886d1cc603948dd5479a1e255ba714d0c7110a505c43f85b901ca398c7248fd910f60bac04e802310d214acab9541790fe3a0443a941710e219b431385b91d2545e64378e63288e4e5c9b05417a82e431c442886f1d0253ac7318f631bba0e5c8bc8e291af20dc42779037833e21d481b862712124994a7b86671ca140de0cf8875206e49c4a7b866d1ca3516ca6a81732a0538a66bc886f1bba0dc47318f631aea4b6c0cf887510da16b47b7870f24ca38a4313887d29ee199c96f87ad200650eca2d94d522ee02cc1828d891c2a3944a3c4d17a08e356e932890924e14dc673c9057033e4dc4970900b10fa356c0b98d17245d45e64378ddd06e2398c2778e790e2a4b82a0bd4171af23d4443f54658c6616b4a7854179cc646eca0b554fa02e0f5442751c19a5e4702a0bc8751cc621b4a0b87a310fd505e9c490ccaaeb1e843d1887d10da013caba50c789de431ca0b80e52a9e51944378e8129d62cb466792cd21be398c8bc8b9f26860fac38a8fe523fe4adc054820727d607fc10181f91dde3a5ca1e8abf24360e9c6ba90f5215621fc6578cc315ae1dfc70e94030c5e2d044388e57252628bc75d93fd1c962a9c5598acd1da2548459c8f612a462cdc8d391911c7e54747d591ab1c720394a44887f0efe45b487a8d0113f64e6c8e18eb91d8251a4aa18ac9236e3b2c71e952b2a3e2cd45f1919f237a46d471d952927361c5451780e529124be438791cd0e7e21f45f58c8320ee4e644345403a00a500c2b75179a18e505c740864122f221c43fc866d1b3253e4203887f1e561dfc41454f990e21fe4320866d1b3253e43839454a2f31904863946510de3a04a758ddd074e45e43fc900f0efe21fa8bcd46510de505ca75819f22f237741d390c701ca3ab443f4e5b8b5a55ca756c19f0c821dfc80990051d0e04e475650c7a82e0394a32886f1d025224a758e631eb2373c3ed8e6d1f323774a2388710c5e3a94a7b866d243643d40a3887f21521dfc3d890c69d4b21c431787f91d4a396c6cc8f3720f21ec443f539997c62fdc8438a91151e3cec098812f1e664e627b7c5ad29e1505e43a94170b7221faa0bd41710ea190474094eb28ca21bc7b788711bba0e9c43a864110fe4414a50541790ea505c2dc887ea82f3a04a75946510de3d646ee887110ea19047b7546589de5194a7594171e4a039487a921b0b7221faa32d41701ca398c8dd886d0a523f64ab954178c763a0443a941710e23dbc2dc887ea82f505c6bc8f5110fd505e43f954f10ea1f7c31d8e811cc61dfc2dc8e93282e0ebc051809d00f6020c8af887b0fbe1c3c379887d10524d9c4298fe51c8a519443654178b72505aaa7c4ef2a9e4a0c437887f0efe10240728e8129d6398c8b8900710e21fe431794b7201e3ec47c58fdf1eb2028ca238eef26de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dbc7d88f3f223540ae6ea806b219a3d648158f9725b63774439840310fe102444280e510da507c43e830f1bea378c3cf9373295537d6443948926c540ae86684090fbe22126ead0cd081222143ef886eaad734c4017956b00c6518a970c06d23a9433643688750b5a4332969c871033e01ac80193f525a6020c9b392e09c4703f40d38e969d633ac47118dd518194cfe72c846123b621f2698cd311a6601b499f5511895212847b250cda19a21d431f90cd10da553443f4d8190e242d48ba8d812a214186439886d209649bc78ad18d216943368668f1520c240ac6fa8f5710d9471643f92db00d64c1c43d901f0f621ed46eb8f1710d23c4c1d28f969eaf21fc296851d0a563f448378869211e21ec2af82eb1dc647629d3c87f0d961ddc8a850cda0c23c548158df510ea393472c90cd274e35e493290470cda199c43888731bba0e5c1b887132a054e9e8158e4d28ca4182990ce6f10f94d8e937887f10da386c2c39362a8cb01ac95650cd90da4334a328874a19b4184035902b219a21d2837c87f1fa2407a830cdf520563c547149060a55b396438a84f11fc943369c490cca0c321b443a886f203a1fa4830852924de18cc8618db71dc23d6443f914d255a41bc7e8931f0e6e3c7c473882b20e53c5643a88850c823c52a77d2db276a393278ac86d10ea3c54035902b1bea3b8c7499063271253bc7264f15910a21d44368e2920c13fb64388daf070e400c6a59214a05721b43d1887e9edb21d430f8f6cab4f0e0c90a55a590fe1b2cad24df590ea37d431f8df5110e569c200886d205621fc72288e71fda3c5443a862726423d7c439532190da21d443f87a329d2383c7e2864b263e4c8278ac8872b4e100478a887f10da1e8c81588751c8a553c387887d1bea3fb4434804700d621b443f87a311ce19048e68627274e21ec43883a507460dc40118e7127b245ac7ab81bb0ef24714ac44fed8c6621d26fac8872b4e1004436887f0f4621d481587150e1e21f472287131e2a3b84771873d00d645ac8358df51c1641dc4348e61245d40ae78a88872b4e21d44738e29205618fc7f654e990da49a4478926e9fdb17ac40c8f5910da21fc3d188751fda53a4aaa921505d60b7443d901f0d9645ac3898ded1bea48848a388731d7e35e47af91fd92264992a74c06b0bd620647ac886d10fe1e8c43a852b29d2473431393a724de393443e887b10e2115c67a82eb1bba48544399157213e45aca2186c323fa35e493286651f3e10dc6c6857521fa37c489a4fed80d617ac40c8f5910da21d443493a790fe1e8c8e6862710f621c41758023274e028490a808300f6455c19d833f22d639bc70a944310fa4d9c0238feca0573d64436887f0f4621d47708ee309fa534c0358f9725b655ca78ac86d10ea38a480e886f110e569c436887511ce38a47ac87df0fd23c5429d863320df21b443f87a310ea49bc7708e93218641bc6db88732056555490a82eb10f6407c3658e0d280245aa815d0c310fe473443d82eb205621c487b8e0d0e7a42ba815d02b242a455c84f8e0d27a93c56437887510d218cc43a8ee11dc63c529a9d0f120153c5603484fd10de21b443f87a30a5255ca837d06f24dd55de3db8f0cab4f221443a86412b4e21fa8fbc86d0ed61dd4863ce61254d3f1643685251c35567eacf887aab4f21b443a95a71f894e0e7d886f32705569e442877f2b4e21b2714ce29097e431c43f91f70b5e21b473180e5237547de8fb8871218e55dc43f840d080e3c54714954b10de398c9a98dcb090e23ac23e848d1e6e5214383911f21b63c2c8bc86ed100e0dc48df8873258e35e4ab954859c52372c475935323ee21c443f954b10de521497f92db020a4cf26e5ce292a9621bc78a957723ee4d4c7318869022a506474b9485074a0e8c8f191cd10f6372c383886910e221fc83d92450a8e449c0118e70a6a721b4863957708123f6478a8407081a47dc4388e2926a639246e7911f214a398c3838e1d21b6123423e954b10de21fc389941d10e638ac47593612ad20dc482b955b1cb23932ab4c86f1f2e3bbc0a391e32ad24bec9918fb49c3b372c70e50a590fe14b4786851d0ede453270ed0c72aee38a4aa5886f1cc63c544368409081a101c9a991f71c923f646e7941d10e621a4438911f16d22fac43d8ad7199e21fc65790df198a38748528397074a0e8ca238e97287a3a9408693610aba3a6288fc87f10561ec49be90aca88f21c4383907b10d221fcaa5886f23c649142a39127004639c2852d54b10de398c77790a52ad22e7a6e7cbeb10f62b5c667887f195e437c6628e1d2a9621bc7318f591b9e511c777911f2b662da4ab48b9f214a121c0729572aa934aec0f8921aa14b4b34aa5886f1cc63bbc8f18f971a3a2cb44349453023e2a9c852871509de1c3c7b2887d1c564decaa450a590e24284a8b8ab32a4a3ea4a908b391f562cfc8d891a5232238d471f951d250a4a4c852847b09423674517924521da3aec2a390e727fa527c75c8a9910fa305c8d68aaf23662b3c9648ecb2a4654ac59b8b35233a46f48db91b5283555a628090630d2956ce10095b31c99447e4388873105e447c33988072ad147de863887f23ee16bc4368e6301ca46ea8fbd1f7218e398c07291baa90b431c43f8e292a9621bca448239230550762048fd9261947de863957710fe) (ReplayFast.packedGroup 6 0x4544a11887d0d9621ec706941127f6419c4348f310ade01dc99293e70052093c02380e51c661ecc736811f1c2a1c4c95d907d03fe09749168d451efd3c86790926c9c1b1f7c43790cd110e21fc43687a322a21b2c43d8e6f10fa51c4a0f86310df2508c84787db244221cc4678f5929d2451c7068e5908b6385c71392231d7e34bc0358f1d005e0b6c736900b021e029c0ff91872af9488e07290cca57f4334873888710fe233c43692bf21ea16cc7da52bf8fbe21bca0f86f910da21fc3d187db1eb24afc31892992442377443952bfa19a1f7c437941f21ce221c37c886d10fe1e8c46787db1eb24afc94c922110e6067c8248e6d2446227c4348ff12b2e35ac1e68daf216a0e346a78d85245948867ac9221254e21a496d93e6a57f1914a0f542790e21f7483d86310fbe21bc7ac8e6d284e4afa84cc7db01ca486c9919099258a4cb2873d41f0df2439aa2ecda910e253a47218db72482129425391cea1cf21fca0f90e710e21dfc73f526d88a649b28e2c66d0d29439e3ef886f1eb2439c6ee88729fe31dfc7f85317a4de21cc0cf8213288a4c5c85a50e7a83e1be443f886d0b5e439a744d40d26d1439e43f886d0f461f7c43787db1eb2507c873886900ee3a249f392db0c8a4b3a873c86d0f4656d2aa4c87310de039403595491ddd363e03b810d210542468488d8f21cd3e2e83b887ca88b4a9c4398213033e3c52a50c64529414ebe4368dd70f92393422b8e430f761ee49d784f711153c56436926f254e3c527d3c7c91f4e3f429d7c7c90f8e1ee43dd8e43275e1d0a815c5b32aa1507ea0f902b219a0394436944500d63e2c4428409080e3f64443887f2a9e1c3c3898715268621f47f285b3238a51f27c5d44500d64334a0f902b01ca21b47c584091fb24c1c43d954f2b324d0a7c5cf8b20564334072886d288a507ca2e87152a9e4d0c7c1806b0e1e1c4cacc887d21024aea7c5d44500d64334a0f902b10da100c7c5887f110e4cec9b991450e2a39829b9c86d219a0394815941f288a01ac7c192ad10fe3e2c9b98e4d21ea16cc90d821310e21dfc9a05373a19a0394a4494449f0740ac866886d10e63e0c203941d110d3e0ea22806b219a507c81580e510da3e0ca2e954f26861c549b9887f0b663bf472685611dbd3e0ea22806b219a507c815886d08063e2c43f888726763e0c7c292db1e3a0f7c8a28e61a19a21fca0f806b1f1640ac072886d28da1e5c43e8e6128e221a443d902f20ed3e1681590cd10fe100c4439445283e01ac7c5933b10e603944368f850b5e01ac4368e4d254e39649da93a710d221ec0868021220f441c8dc4f8590da1c54486879f26e63e127c1c86d0a5240aca22941f219a01ac7c58403110e21cc43f933b10da16bc86680e5288a01ac43f8f831c364a9c3ba90269f0721b438a890d0f2e1e7c9b98f171f055116866941f205603944368e2910de51149728885080e3f64443954f0e2650744399343046e55c49a3806900da187c43488710a7652b48ba938b81064e2aab8c87f0b664c1cab8887aa5cb40ac4368e2925c940be8668403110e102c204886d09d240baa22d0cd08122214815886d1c524b92813c86d219a21fc81584090806221ca0f888501ca3bf499d902722a2423c73793412886511482687b11fa221f4438887b1cb24ed478b9227061e55ac069886904aa378299dc8850ed64ceaa0fd02b219a0394436941f110a10242038fd9110e21fc2d787131c52213caa7882b2686429480e806b1cb5507e81590cd01ca21b471492e500d6507ca2e954f109e4d0c38a93730b5a19049348dab1c9a383c79390671e1a0e9c94d900f1f623c42a0fce2910da40ac972806b219a0394204840310fe221c2d7941f10fa0c3c81488731baa45148e68e4d28fa21ec79780d3297621a4059802329613756866902b1c5221b497280e5282540a6436887f0b5e507c43e830f0efe01ac0729029228a4734726915126c651f443d8f2f2886489c06994bb10d2095401191f51aca52c2814c87f0efe21b42d787970f3e4dcc8148f0d1f0940a66f487f520521ce492552e590de14a4972502ba05621b42d7887ea0573d6486680e510da40ac035945d1baa3e5c96d93891c99375686680e510da40aca2e806b0be24e24726502ba0564334072886d10de1f7c3f48885080e3f644438dd50a76148c434906f00d256aa6eacdd5219a21bc3ef888510da3f64203902b0fd23d64072926f1c9a3964698857f10e642b4034806300da21a423093a510fa4e3c16e8e491ce942b607293889a632214aaa887f110e21b47e8906f20a621ec43e82eb005e34c49838f39242a39d403188691e3e341c9b393a5240a4e3c6b388731fb64d0a815cf59219a0394436902b00d6517497593891c9940ae6ea8f59219a21b4714886f0fbe14a43f48885080e3f64443887f205621c487b90ad0f6252de415906d8e5e41b2815d0cd110a101c443886d10de14a47ec936310e6392443d82eb10fe3fec72c80e51c52084c81586210c664d0c38a87132712481403681ff016647549c59056a05721b4437852926c649bc43f90c31b6e3f448a69127213e1dbc90a90610e5e4032947d28f0fe1375686684091baa01ac7ac902b10e252dc072886d1bea3e5ca2992db10d24ed4a448e4c9beb1f7c44254b7a19a21fc204888510da4bac3bf862f296e)) (q (ReplayFast.packedGroup 6 0x45446f48525275e129c7175049a9d2221c436882f0ce63f142c3935e9fdb433495f88851eb221bca298869295621b47ec955510fe101c4438fed10e6084c82490dd033e4b6c6d8806700f2393443e8e591b9237b49d3908f22a221ec3de944326b653946d7917526ce358c1c290b7024a471c13391f49b9343347ac8e29283e4afc442840710da3f642069555295621bca2988691fda21cc82492db033e084ca7488870e0e372483d8e2f10f64d6ca728daf28ee5352717c86910fe1bd4365906f203e10fc8a88de91b5236e49d790fd0d5a38627f6d4e9110e3d6443f888510da20bc3398fc50b0e4d7c6f693a722a221ec39791bf1e3e0bac90a54aba19a21b495f88851fb2555443f8407110e102471494ab1fda213c4158e2f228a0e94743929f10f652b429d8f1710d21ed40138e7120d552b695f88851c5e45141cb94ab219a1024436870f10fa3f6438a954f080e221ca0e887310e2374c43f8e29295a49bca3e8f15216a3b940b481670f6a38548358d731ae24092743d2bf110a38bc8a2839729564334204886d1fda1c3c43e8fd92a9e101c443941d10e621c46e9819f06de42d47438ef1209e41bc69195b09c5f52ac86692bf110a10244368fed0e1e21f47ec87152a9e101c443941d10e621c46e9887f1c5238bc29e93a729c25184a56887b216a362c0b393a8a28b21b47f68529257e221443890cd10da3f64aaa8e29080e221ca558fed081250746e9954f0e2a1c3c43e9145283e18e4900529f90fe21b4365906f203e45442918fa724054516439819f216a3bc492b887b274e41ba92bc873033e22149ad937b22e94ea6438904f275238527f6d0cd257e2214203888710da52aca0e887108123f644398dd32aaa21bc7f6819f072e0dc41b78e87209e3eb4059945a9a4721ccaa78d2329d152ae866886d257e221443f8407110e52ac6f48de71bc64c7c8a654aba9563d6443890cd10da4afc4428fd92aaa21fc20388871c52495c3f491452b0e4a7c806852920c34afc44290cd10da3f6480f887b26b641ac4398213080e221c714926f209641848c6927720ae1cbc16f94d0a01b21b43d88f171f4e430a94fd0cd10da4afc4428fd92aaa21c47ac94ab24ae1fa42038887228a561c43982130fd621fc0cf85f129a6179ca228e4d24de4634387907f29aa49dc43e80b5253e1b2c3e3872f10f6403490a82df29e94a7e38a90cd257e221443f8407110e10344368fd9283e38a48358fd11b724a7c37a90ff10f648e4a38849d093e115c790529f90e21d0c79b92390946127c80193af070e21a4708825728fd561e866887304264afc442886d10fe101c4438fd91c524544737914d0d9621f42918ef110f649bc825935b1b6e49dc86180ab20ae4d9c9bdc07926f545163f4886d0a524a9aa55d0cd10da4afc442840710fe221ca558de91bce378c98f914ca17f221c41790bea957507c31c92579eb2514c434887124ae4334437886d1fb208cc109887329561c547975257a19a4afc4428f5910de514c434886d1fb255547f694ab0e2a03947974fed90de21c44428873033e3fb41c28ee4a57f507c866886d257e101c7ec83ad075e221c43f92570c8a39242d7877f228a21eca0891510ade21a40148e70a4af433495f887f283e1be492b8407110e561c31887f90efe20a2790c86d1bae3c848e75587a19a4afc203888710da495ca0e941f0df221fc1d3839f1fb210244388dd32b0e4a7c779863d0c8643d494c921aab0f433443692bf1fb2102492b88711ba621fcac390f50b66039490d529990e221cc437904921ba067c07e810f017a3b9494c5587a19a21b495f8fd90812495c4388dd3080e221ca0e8873283e21fc1d383af073e0eb471495871eea067c8018ee51d16048c7da90e72a9e38bc29e94e1270a42d27dad1631b5e34d48ea558790e221cc43f863d103a21bc82491511cde067c365887d20063b947458daf026e561a92bd41f219a4afc43f8407110e21b47ec87df0fba2064406886f24ae3bcc3da90f50b663ed4a10921b26463f749d88ddf10e601aca134fb5a19a4afc43f8407110e495c3da886d1fb23bcc40688711fba3ed292bd0cd257e203440c87dd283e21fc203888710da495ca109221244643d42d9921b26464ec443992c5095212847b252c58fb64b147e89098a7631c1ca28907b2761488e91090cd257e1f7c1d3945310d2203440b88190fb6507c43f8407110e21b47ec908f22a24534366945c9e433c844365221a842433443f886d2442488c87a85b32a0a21caa10c0e52199488e86692bf0fbe0e9c437925724421f6c203888710da3f643398f4324465084a32926aa4434afc3ef886f0fb60e9c4368fd9244237744395257a57e203440b90cd0fb61f743ef8407110e0e9c1d7839f075a21b47ec887124ae3ed499182132276474c43993cb1e6d3ed6866887f10da16cc87a8fb4a59702f47d6525790e221bc43f91512442510c36588730426067c82490031dca3a2c6d7813724ad43665f18bf71d624c6485d8bdf21b22fcc70a8c0f25964b427bac86d10de3dd487352bfa83e1be495f94a110fd4a667d68e14a1cf21b4986954f1e02148c83052bf90da21fc2d7941f257e21c431890e70df221b443f87a3253221c443f877f0fbe1f6c866886f10da221c43f87a3244221cca0f86310df2233c7ac8e6f211e) (ReplayFast.packedGroup 6 0x455caaa90cea6c7363411f886f219a01ac8dd541d80d603948dd4d938e86211c42d90ae9b1b21d4866886f00d603948dd52ab9e6e4aaa84dd0fd213636346c94dcd9af203949314fd99fb237342dc887e9b9b21bc866806b1fb21904a7891ba9c9321bc8318e66a82f505c43754ab90de045403b8f969fb321bc43a90cd00d603948dd4f29910e128483d8f371e5150462d79410a57f38fca8e55a7910a0cf4ad3541f86864852690c04f243a0d7469051c58b664712753cea710d152ce43f86cb29654336714886d219a507c95f88850812101c7ec888710fe52ac72485af10f63734a0e88730e1e21f49b185290c725094937954f109e51f42ff920110e21c5441591d3219255646db94a526f610f49ee931f02d245d4434811f070e3da29b1c86d283e433495f88851fb2101c443887f295616bc387887d26c6447c31690a526c210f4434804710de01dc389871501ca3f929b1d0cd257e2214203888710da3734a0e887310de21c47ec84091ba6507c387887d0e264d8c1cb837125a54d8e86692bf110a101c443886d1b9a5074439886f1bba21c26e6c86d1eb2419c7ac886d219a4afc442887f295616bc20388871fb237343f4936310e246348ab94a3213d4d8e866886d257e22147ec94ab080e221c43f85af26c621cc937941f0c72392443d8e292096084c8a68ef11b5236dc93b85772186455c387935b10fa1c549bd9056a29b433443692bf110a3f64203888710fe16bc9b1941f0c7245347e891570ede418274fd2bb10f93736866886f10da21fc2d78fd91c9a039403593889be337c46e654ab90fe21b42d794aa9b9b3d646e68e9f251e3a82a55d0cd257e2214203888710da3f64a0f94ab275e3e9c311870f10fa509496d853b0a7a148c434906f008e21ec9a38eaea84b433495f88850812101c443886d1fb21c1ca0f870d0e1e21f43118e29240251f42ff85c51c2638ac07294249f4f21b47ec886f1f4e4e9c43d8de50a8237bca3893209bcb21b495f88851fb23e9c9d3887b275e555443f8de528861b2443e8779244e0944175802f1fa9379686692bf110a21b47ec8407110e3e9c6f291269f4f21bc43690cd257e221420388871fb2555443f8fa7074a545497c887b1bae558429588689baf21fc8358dd728e24dda97cce4910d95456437886d219a3f6438980e500d655ca9bbc70f10f93e9e86692bf110a21fc2068fa70d92305c43e86c30d9a52ac204886d1fb24ebc2038887283a21cc5b4937717d621ec966941f21be331466795151906553c39c872f20ce221c383870d20f647145cf945310d253a44368713145e4be443f8e4d1b2a3c046f487b5100a45349298dfb1bf219ec33e923711163d9421a840f1c313c064378ad710da3c0496b9445167e4e7a7d3d0cd257e2214204886d1fb24ebc203888728a621a4437941f10fe41ac8a88dd71fa21ed4aa7884f1f4e36a4a22885110aa417a9bbce4910d94e7e5968fab1cae3ea4a908b39235638e48d891911c7e547494292931d764ff4725886f28a64e7c9bb8a9921222ad475c8acd235a3d84558952315922cdc765919d2a5646dc59a8e3d237a547c8da8be31c762fdca948eb117be4a745f993552672303ca3a911126f14ebe95f888510da3f64a5593af2aaa14a48c6d0cd257e22144368fd9080e221c383941f0fd641ec31187e910fe46346f48de70f6a2014837914d28d641ac829906d217e21ec6fd887d202e49148998e131e6e1bb491b524590e63d6444285e7248a084c9ad925720624d9a8c6d0cd10da4afc4428fd924de103420388870e0e507c3f5907b0c461fa47ac887f1c5246347a188732b0e41ac8a88fd1226a40347d38db9248a534c109819f24ee02d491c8f372a8d561e86692bf110a21fc20388872b0e170c7e894b6ab0f21b486692bf110a3f649378f43283e188c20388872b0e41848369245105636a470b5587a19a4afc442887f080e221c3e391352b0e49129d7d0cd257e22144368fd9080e221c3838f592956555443f941f1c5221bca298869275e378c6f98ded274e1f9c7218e4d1f92423c8a8887b08b6115c43e9443237e21cc76e8ebf01ca433276ed07b10d238ac76e8e13081e36948e784f70cfa387a8dfcf59110a1cbc8df8f1f05d648529d7c86d1eb2419c86692bf110a101c443886d10fe4ebc6f48de7263e45329d7d0cd257e22147ac886f28a621a44368fd91c9a116c7e4887d1cb238a4a0f840d080e221ca5593af10f621fc82488732aaa3fb4119907d05b248546a9802f26294716280862923893fb67f690cd257e22147ac9453295621b47ec9555080e221c93a945d20fe52dea5b8e16a0ff433443692bf110a3f64206955529563d6443794531fda49d4a21840710fe21a482494e9231a41fc7e4887d1c9a116c72c8e29283e221c9d7887b10e636e4aa48edd90f6221416c92151aa64c5476e803125f9517643690cd257e22142038fd910fe21a482488731c9a116c22b8e29283e103444393af10f621bc7e8945d01ca3afa93ad0cd257e2214203886d1fb221fc434904910de53a48c6907f10e6393422d8fc910fa115c72c8e29283e103444393af10f63d648358fd128ba55269b3937b20ae49dcaa49274a8bb221416c92151e3e18b4a2e554990e643347ac81ff0e2a481411c823f2a914ebe434887f10da1bd4365906f203e))) (q (q (ReplayFast.packedGroup 6 0x545c5594eb99d723b02768ced12a413ea67d495209d9f3b3ca914f619ec2548a6d3cda7110d4b3e967886caae71c4cab95503aa0621c2ab7d56f10d556b6ad6886aa4a313f49284e079c0e21faa64c77f29913486690886cab2f565c4384ea9880e3aa29e9d3d310dd535e16e94d6a7671e6c9d95177a2ee21fa765cecb10e9388e711886ea107420c43753838df24e0a99fc45b267d4d6e9ad8884ab1b420c4375533aa66221280cc357203133be2f58ceea7274e4c43a4f499eb23d226adcd5b10e94dee185937aab5f56bc43a50098f364022a03d407110948c69188886a2f73d648bd4cf580da33d282dd05b10dd4106820886aaab321bc03590cd2376556443f85b92b1a21c431394f0a2ef1dd43ce9150ab1b1c4cac64f5f9ebe21caac6d55910fe16e4437806b2b1a433471491771bba10044728f81110e52ac724941725b621a46ad8e931af2140c27c864124fa4d749604ddd9bba21cc8bb958d2ab21c3c43e927d1af2437c3338d5aa4fb4334027886f24fa01ac73c8fe5060a0c2c9b39351074a416a86fd559219a21bcac6927d00d621fc2dc8ddd10e645dc387887d009e221c47393750c4e2d0486f90c1199e40dc66290e1195e2d9c51792b51c5235e46ad904727ea4f7ca558f97282e21a496d8117263242eca648ebb10f6110436591cd0aea3cf4a57879b0f2640ec89f8f9d21fa020ca2b936728fe40cca9e90109d7749f44fd939b1d663aec9fe8e4b219a505c5538ab32a4a21bc0358f97022e56345ce8b2d1f5643bc71c84051906239c43e804f182e4ad443f8d8d05d633d490a903f067638541ac8d7b26aa2b347689521167246c48c88e3f2a3a4e545f0957f233e548c9438b37233a46dc71e951f17ba2fe46068e651d2a546c7648c0917e62fac13b82750142020c9f1557f9d663aec9fe8e4b15662b347b08ecf15b22b247228aaf0c9a55fc760539597a24e5413593e2a7bf21bc93e8ddd10e645dc44388e72ab24334ac6806b10fe16e4387887d009e4dd43138d791ab6411c9fa80e3256a0dbc1d283a306e24f7c553856d22a621ec36591cd1e7a4f148c3813b1f3a020c8ea93672066359cabe515390de49f403590cd020a3a5c443887d009e4ad443f802f22a6020c8ea81db26ce055481981931ace3544997922d230e3a0a9efc88710de49f46ee887322ee239caac90cd2b1a01ac43f85b91b1a1c3c43e804f26ea189c6bc8d5b208e4fd41b8903f074a0dbc06f8b9d16ce2cb47d58b4121de38e486f90c1199e40dc66290e1080a320c65789fb27363acc5178ebb27fa392c95a8ab32a4a4f7c7a593632006213c8e6870d0c962fac9e68ac123862b3475c8ed11d8251a48d995211d9e2ce4a9191b1166e46448ce8e3f236e547471e92852a3e2f8c86c8bf72a52568c71d8ad9236a14ac2d191bd166a54ac766919b235a46545488f3b1c82156420e9226a0071c3481a536390de49f48bb8371074a0dbc44388e727ea433443e804f00d64ad443f93630046093c050808323aa4d9c8198d672aae35949169011230e52bc85753df995e16e443d8be927be47329bace9329e23b2c8239374a06f433443f95590e1e21f4027886f24fa377443991770b7201acac68641074e0ebca788ecb22b24dd28bbd55910fe16e4ac68d8d110a1dfc3208ec70e7640126eec86f10fe01acac695591b1a433484591df1bba4b6c8bb88e510de49f46ee8d8d2ab25634035887f219a422c8ef92db22ee0dc41cb85b90e1e21f402790372196221c77182250c4e516c0598305206545de2dc88850efe1904763914b278640126bdcac102c62afa96fc19f208e199c8ba90b525be3a8c6bd8f02a06f1c4c81b52dfa08e4b7c8bb9002a06f21bc93e8ddd06e20e941cb90cd23be01acac68d8d206e35e49b893509d97198474951a796d2395c7d49521167221cc96692931d764ff47258a99156a2b347b09523166e469c8c88e3f2a3a2abc5648ecb2a562cd48d491b71c7a547c5f18bf7237a46d471d952917be2fcc6078ed71f5646ac71c92851d62421ca8c8ea71e8d477e8ef886e9be321bc082807906e23e5a97bc6612b5d49f643f95592b1a16e47ae536385d643340119419074639c2728c873033e39427ecc793263d47863bc85370add3bfe96d81151fe621a43bc843d1dfd407e43f86cb203e1d0c1b291e0ab1b5564866886f00d65632aacd0cd10de01acadb544d8ef240ea8d9cac923662b0455f944d235936366c695590b7221faaacc87f2ab221bc866806b1eb23f64442941910d24d8ca78935ca6c75564437936300d63d648668fd9110a3e5c96d8eef282e36342b791570f0221ec175921511ce221c7248dcd24fa20ac6af555990fe4d8c866886f1eb23634313887120b601ac7ec88851f2e045ca0c88691dde3474aac85691e7e110443d82eb0142020c0ef92150676385497b915128861b2443e804f19ea0d649f152f7910a21bc0358eef03be020ca0c8869088221ec175905b295e1e8443e936725ed556643790cd00d655646bc91baaab33634313887110de3d640358fd9110a37744399559219a3e5c96d9419282e38a493286650cc650fc42391cd10f60bac90a915725da454436486c31be2426a960c87d293e4b0420884131b6a45fc8e791570f021c94929887b1e3e531aaacd0cd047e46ea9b1cd8d26c621fc2dc8f5ca84b) (ReplayFast.packedGroup 6 0x39746ba879b27f139763bf86410b724b6c2bb887310e2067c0358e5d022e04548ff88692a163da49fc8fad1e6602fc9d1887c9b9b535c99e887f110a55d42dc86412ab237346828ee1267a221443794d710fe55d4035924d1af246ea6e6c86f10fe535c99e88852aea16e4035924d0c82411c6e691baa0cb2214320955910de557c37c806b20ca522aabad55910ea0394907533da9ae21fc4378873267a01aca48957510e2067ca928e6723be0dbc1b88f5f295e1e843d1887d10da013c89e92511ab63c0ca7b83850e2639427afc86f10e64cf4aba887123be4b6c0cf8e6706e20dbc7af888710fe01aca4885b92a0621b4865949725bd432e439887f267a21bc03594912aea21c486585b929ae549493250cb90de01ac6bc84fd219555d643f8873267a21bc03594910b7255d43d1886d237603948fe5575a67a55d479f887310de01aca48862710fe16e4a6b9559214e34147b794791dc14a068ab877f24a93dbe4368f6f013a4a0477054799af213f4a3c809ca14f21fc439886f00d652442dc90471b9a4d7443491ff214d55d6aac886f10e6535c99e887f00d652443139575274234142dc8e5d1dc221bc0358d79237555d68c192ff2ae94e8643f8873267a21bc03594910b72189c8238dcd23fe46ec436533d90de01ac439887f2ab221bca6b933d10e244e42dc955f0c7e543c0cf8f631dde4b6c6ba837127423bfc68c944d10da48bc21e84470f46396c434887b292e3edc937870f01d6038438a91751ff242d443e82d9015e362c858533d90fe4cf42dc862d29ae55647bc953f1a0b03941244f7990fe4cf4a6b95592abe411c68152bda63e4af299ed4d72ab221d4072920ea9af21bc035887310de535c438819f21ea21fc74b8eef25b63d646ba933d110a1dfc8f394910c82452c8098577200a403c79f8ec32786028488d809d2a1e48bc7bc8d051ed23a2c9fc816b022a05e40bb8e511f5a34943cd922729aa21a46a0869f1a85479e442864523cd4cf6437887329ae21c40cf8e971dde35d443f8371267a345c3d1886d02d64844439887f0f4621b443787a110fa013c92890f50426411c9324d17a67a21cca6b887110de067c77783711d2e35d496d90f52a0621b40b591bb1af2345c908cd1b29aa516a68bd4d710e621c487a8213208e4992a81ce5b2a0635e40728d16a67b535c438887310ea556407290b89dff21cc438819f0a023bfc9d0950f8426543aa26c56f289a4cf2a6bc86f00d643d443f94d7110a1dfc317921125fe39542bb887b25b63e647f3521190de21cc43f90f529ae221490894910c5e1dfc8ff8ad925e64b6c7cc8fe7201e21ec8508dcd0c1a5574387887ca143535c442887f10de21cc908949123764932979c87310de21fc87a94d7110a4844a48924d25e627ec317877f198642845538ccf2ab23b6459685770ade151ca4080e51b9a039c5ce8f790cda4194a7d860f190628bc44390c10de61bc47ac87db167e4384a0c8fbd259a32bc85d54819e7e2214317877f21ea0274a408ec31f36419408a817710d2110443d82e120ae344c805524d8c5e21b43d191fea423535c442862f10fe1dfc87a886f0df248449a0924d10da3d6487985770c1a39fc2808d029cff21bca6b888510e621fc3bf86f90c5e43d4908886d1cfe221ca8b955901ca3efaa6bc87329ae524431392d527c94c96944908ea7cb4f94439886f10fe43d4a6b94910c4e46ec72e51ff9ede47fa72ec86d245e3dbc7c553e590de21cca6b9491047652248ff91bb10d95246aac88752686039473d81f90e2a5242a6bd0f50c5a535ca9f50d9a1b24382a6bd4d710de08eca4491ff237621b28ffce5b1f171c4c29587150e1e3e2c4344e5b8e26396aa6bc8752ab2535c0728e7aa9af21cca6b8875045a3a5c0f887130e2a47faa6bc62d21ea21fc43788732ab24b6ca6b91571ade4f942b78577222a47348b68e5d0a8e153c434887b28861b249928029067621f470a8047049e38cc6bf8f7d1c2e512c73d80c11f5a06a40dd93671aa63534a038d830df2376aa25d0f510fe21bca6b915727ca4b6c31691cd10e64454434887b10ea45b4364887d008e093ca21856f005239747be822d289635546794d5f843253dc9828d5f110d535e96d88750c5a43d443f886f10e65564072948921723efc73d888729ee535c21e8f3f088e12e4434887b05d639c4704924f22a1535ea7b888726c24c143d887150e264234a6b8e08a897512c389900aa89721bc05981f120ae0dc49e952cb90e621bc0cf955904264b2ca255191826a4e82a92d55901ca512a9d0c8711a363a2a949d55901ca4a4a8fec8751af247f4a785517aa2e21d2853c86d10de429c08a93a09a3721cc1c3838520ae3eb468d9276aa2f16b47ae52819af213f487892bb0e1e21f2761cec3250146d6437811706de3e5a949c21904913c1e38a870f1e0e21f2966cbeb10f62da443992cd2526568454c8aaf159254dc59a91bd236a54bca8b8acd2a4a2ce48d89191257e3eac8778e351d9e2cdc8ce91b72a822f8c8cf934f234d4d36805934d1fc93ea61c58e149da30b8c1b8915caa071c3c43e837110e621c40cf8713292e51f4a81838722e94f5e9eb8868a76f410c83b93b6a4ff484c93f915c9ebf21c41bf8f5eab5b13f4ad65567910a1dfcab35525aa4a3b4272bce571f51392e7258ab2aa2f)) (q (ReplayFast.packedGroup 6 0x501c9098f1b10f53e2e82e887f10da1e8c76c85b910de08ec8338e4d00d64e2276cd05d278621fc2dc8dcd10de21c45a08aa7199e556476c83710e1e21f47c5804f1fd641145ce8f5d00d64ad438a87130e1a44848dd90330cce50fc8238d7901ce037ca9a888721824fd47638c83195e516c7088cc505ba40d48705045847652227f5c04f10de0dc41b78dcd10e255647879497105e1c54389888706fe3fac7ae806b20664ad48909375208a526c32092892aae427c9e34feb90e2221c1bf87130e2a0dc4118823b1fd63f9477d81bd1f113e2e7ac85b91b9a21c4aac886d0f464c343898e45292e221c419837f239a21ec7c582eb1ffe4544847873d24ca41143258ef72aee49ba7c5c871110e0dfc43687150f461c3c43e886f06e25564118823b1fd63e2c9db9051037a3e24902505d90de21d482e80e529114dee437887d26f60e1c1c28e151cf24d9c9f1932b1c2139e64378d3903464f4a82ec86f10ea4f0c4388dcd2ab241749a180e51cf639e47d28887261a3d648ac905b05c638443899290a0bb21d4aac905d01ca483a82ed3c310e24174aca887521ea0394aac8645239a21eca038e7b03b2399a82ed3c310e221d482e80e51f4941766e68f59110e20bc427559590ea5564aca80e5241d565643a80e5278621c4aca90f510fe417443795591fe64eec0e091baa0bb21bc43a8dcd2ab239ec8e98f0f1f2e417477d80791d11565687a8875278621c407295949ec721c4443837f1db24304437836f16822cb47b1943b20364cf4a978caf239a331443d8beb21b156566e6886f1f4a221c0359594a7874f0cadb85b910fd56de9e190f52ab221d4072920ea787373443793c30c4e198434a8d7900d646ec31386610d2a01ac6bc948910da56dc9c48e4cab6f14ac7838868a787556443a93c301ca483a9e1c86f10ea4f0c0729488a78721bc9e1806b2b6d4f0e43a886f00d621bc387887d0e2603949dbc715276e21b26e6cdcd2786535c3208884a9af21bca6b887f21164f149e18dcd23221594439887123be21bc43988711b1e21a40cf92db020a043c4368db11c9a21f472c925125964994a7b90b5299d4b2e437810f01fa041443988711b1e21a40cf8213216a4ea496590dca3234f0c3138dcca1174f0c6e6908b0c822212845d3c329ae21fc439908b10e2477c43890f510e621bc96d810510da1e8c6d8905110fa49448c89047042649928c8c86f021e041443988711b1e21a40cf90f5232242d48b1508ba786189c6e654919e063be2a92c4fd24c94f0e6e68873278654943228884aa4b21bca6b952500d65242a92c8731b9a18b49e14dcda9ae21fc43788731b9a21c4a9287a310da04148ef552590de535c6e6887110fe21cca9293c300d6477c84592db10da16cca789572aa4b373443894d710fe21bca928e2300d6563644286f910de21cc0cf90dd2b1a422c73692db10da5534a4b90050b661dd498b4e23aa4a21bca6b88731b9a21c46c7886910fe388c035886ea16b21cca4b94e9216a059c81c4e2390de21c4439819f1c4643748458f5906de21b4aa694970b66374c85a94e9207305a49d455259b9a21c4439955910ea039485c549190e221cc43a82132ab221bc89c819f21ba56341b7837123213736a6b887f10de21cc6e6806b292254949e287a3229643d4436810520723b846bc95acaa4b21cc4378dcd00d6524443f85b910e621bca6b8dcd00d65244a9294e722d221b40828f9b0e7245428b4c88510de01aca788efd26823e6cac58e6ca9cf21cc43794d71b9a01aca48952510fe5564a738ee10d2a53c4a7b9307049221ec3659168a9cf535c4378dcd00d6549443f8d79260e21ec36591509b9b535c43f886f10e655646e68ec30df21bd447f888510f60d0ca73925506de355c74f94af0f424f143d1914b10fa43d44369263009e04143368d1f1f753a7e6ab887f0b7254946e6873922a1355e437887329ae21d46e686f9110a556476186f510f60d0c92a837100d603940178d5720ae1c4c3878e9e9b9b535c43f8dcd223a35d47ac85b3282e21b26bad11d21ea556443a80e5241d4476a6b887f10de44748a5953ea23b37347ac94d7282e447443788731b9a3d6443f886d238a5534443806b1aea3c7288ed4d70e1e21f443a886f10e637347ac945310d201ac072911c9b9b21fc6e685b91cba54fc43794d710da0414a92934110fe21cc8a581972aaa1c3c43e804f243a3e8c8a8835d0d9621ec01782eb2042055272ecdcd10de21fc3d18e5d23fd3736a6b886f10e621d4387887d2ab201ac0728e7b241e051c3898dccaa4b535c2b395249aeb4b6ca78904325253976035886ea78721bc03594909aaf0b746ab80a6a0271c3c43e552590de01aca9294d710de21fc809914b1dc1404ea928ee1202621bc07291ff237621b2809d4d710de21fc43a914b00d6404a8a5d31d2789404e43a887f0f0221eca6b887310de1c3c43e947101ca4476aac920f29c639ec0a3911d1b99549643f878110f61dfc44294d710de35e4a9282eb0a024272a92cd7929ae21bc43f878110f621ccaac8875241e530473d931d028e1c3c43e9471223a01ac6e6ce972aeb07c495d5217a42e221299ed2892151535e43f886f10e6535c99e88850efe55d42dc86411b9a21c40cf806b2a4a399c8ef8e6d25b6404c802900f229615dc76193c32a1e) (ReplayFast.packedGroup 6 0x4f0c3d1941710d94e1e43f93871af251249db80e50b723b1a9c3c86f270e21b403591ba9ea718ac76555678c82559a9c3d3b70b5a4e1a9f4c5010c8649c29c3d3871af251240728ec6a70f4e1c3d1887e9b4f1cc46d3538790de4edc7ac8dcd28924e1c9f48f5300d646ec9e1884f0e1e21f4a49947129d21904a9d5493a92621ea7a9cdcd261a221c9db87150e261c3c43e94492ab221bc7a9907710e221a431593f10e7601ac7979341253646ec6f7ce4d24d237bc7a153e9a7d21e8c43f53e99eb24e1ca2493e910fe56646bc8ec6ab3321bc9e18dcd276e5124035884f10661c3c43e959910f651c48dd91f729d24544325923aa7d337349db8f59109e20cc38a8713261a525c387887d28924f0caac886f032e08c411d93e910fe3dac83b8ec31a7a21a48fb908f249637f40358dbca70f4e1c9db85b910fd4e1e9c3948d1e2621b2a46c86f10da039403591baa70f4e1c3d1887ea70f37349db9449270e1c3c43e83ab10de4f0c787948d0c96566443d94711e2653a29c3d3870f4621fa9c3c86f0e1e21f4389806b01ca46ec9c34f1390de512403591bb1af23b1aa46c86f1b9a4edca24948d00d64f0c9328e931af213e4281873d0e7620748dd8f1322324274434803110f653a48f491ed0d36520c3538f42a7d343d40cb823b2b3241dc43d8869213a53a428086430c961a52a24d3b727862214a24915727d245ac436941710de51248ab93b7278622149f4916b10da21fcaa993c5028a3be487a8f3d029e4c746e6955907320ea497b958f25ea411c93295af1be14bd61a092f51ada3624944558f8cce563c86352f78cc24bdc9328df19af24462a24d553278621bca2493c510fd51269e1944910da505ca24886d10de4f0c082955310fe3be40b687a110fa22146f8931d21ea37349db955906de41746bc92d524ca244c333943f208e21c47fe8d4b00d64edc6e68667287e21bcaac8e9703464d9c70895350e2647ca6a5cf6b1a963624961505da89221b4437806b2375431e03591baa893554c3d1887eaaa74f0c44293b72aa655542dc887eaaa74f0caa9886d282e21bc9e1955310da0414a2490c720ba22146e693b72ab20dbc387887d009e21fc90e83590b7235e444292651dc6244ca1f90471ffa025c9615553a89235e482e88851b9a4edcaac9553242650fc6ad5553a76e16b4442886f06e237349db949706de5564aa98887289235e482e93c324ca3b8c489943f208e3bb47fe831b1d860bac9fa5553a89235e482e8dcd276e199c6ad544990de01ac9db91bb10da16b4437806b23761c4c3879448a18f41749e1886f110a37349db955921ea55548638d7925aa49944898667287e411c44392132aa63ff41b794971d86523ca7f93f5a7ea025c43d901f2585431e43790f500d646ec387871328914606436887b2b3e4604863544990fa21bc0359448ab3f21ec3b6959ea0bb039482e886d10de01ac8dd4edf8b5a555282ec86f0e1e1c4c43e806b01ca46ec9c3d38728914ede43a80e510de4f0caac94e3241e01ac43794890e261c3c9db887ca7874f0c442905d0c823b7c8a78ee30b7221fa8a7c0e51dbf21bc03591bb10de522403593c3110a41743208dcd10da21fc76f8ec32706453a76fc8850efe21b42d686411dbe3e6c3ed92db259d417643a80e520ba21bc03591baa0bb21fc437887527862214aac886d0f464174322934300d60394a4b920f25d6410a82ec87501ca21b443f87a310de556482e934300d6525c90790672085417643f886d0b5e37343d193c3110a1dfc43786f92822479c4348f590fb601dc96792db1f2d4f0e6e6955910de4f0c438905d10fe16e476c92a31eba01ac67b91b5256a52bc3d087a30f3621f4027913d1dea391438a87131082448481993750cce411ca9a8641110e4fd4768940d26364d2a722c86f236a37341bf83851c8a221c78195931ddd4ad643793c310e2417443f85b91b9a4a8c0358cf7236a4ad4aac91af0e2a1c4c3879121237621f433390471af2013c9fa8ec720663b44a9a8e1105ba45747ff9497264933de6e693c310e24174951886d10fe1e8c8d78b41165a2b5c67b8e57167246c42dc8f5d273627ec759886f00d62e745538ccf2ab21c4c387870d145e21f4ad08e4b159a3d8459b919d23424afca248d7901ce49947638c830cce411c768888727ea4f3481f91c31d722abc5649537166a46f48d195411f56501c8e6887a9f572cb456b886d19ee395c59c8fab168246c48d28e3917c6467c4378f0f292e192c7b192db24dd512638a886d271241dca2452a390de4a8c03580e523754a8e951886f20ba21fc2dc886d0f46419c7268e590e261c5403580e51fc94a8e43792a301ca5222951c86f278621c476c95591e1e474c6824e459eb21c3c43e804f06de3c7ca1f837f110e3f6c4178f0f1c8a52bc3cd91830e2a1c4c386913d1fa207048f99451040a17749514ed9a0ba4f0c43f85b91b9a21bc43895591db23e2c7f58f5d00d6399c82d8f9702ee41143d0887d23a21c54389912123e64dd433390472a6a190493f51d1a87e0e1c8e88d5b2a4a48249b38d79273941162dc8dcd1eba21bc03595590e1e1c4c43e91af26ea190478d4feb90de08ec03591ba9f173b6482e93c310fe16e46e688712ab221b43d18f8b235e3c6c763873d1f1d46be78f943f06fe356c8d788869e37)))) (q (q (q (ReplayFast.packedGroup 6 0x21fc3bf886f270e55646bc956709f65044434807719f621f4a3690f52abd5046ab393bd10fe1dfc43786451af2504467f55679af221fc3bf886f270e5564ab38869296a483c87a946d10fa0c3c2749076a96b559c434886f00d635e443f938709fa33ec43e87a12969559e437806b1af221fc3bf93872ab2559c43a920f1cf6533487a946d10fa0c3c89c93cf1f2e3bbc78292db23c607cc80993b5009e444c7c6501390de1e8c67f546d90fe1b24a369150a79f4e1c6bc955910de483c87a806b10fe0c3c89c83e91f2e522477492db276944e69c3830f1af255644378875241e39ec69390f500d621fc7ac836b06ee504c8e6915110f61d043649309268221c40eb8e9725b644e40bc93ceaacf13f4437806b1af221fc9c3956710fa1e84a5a5567861e4104ab38fe510da14ac7fa5567a0821e8c43653bd90fe55649de9567202603949075013aace4ef487a80e5202655648f3886f0f465254a6088731cf601ac4378f971dd655d2ab3d56723ce4ef4a60887327864714443929323ce16cc9c3949510de1e8c9de945310d2065c11d806b29df53bc7cb5253a4a61cdc8355575aaea49e28f3d495282e21b29ded567278618c49de88750a023f1c43f53bda92a505c436549590de559c9e193870c621be48b9877f10fd5306ab393c30c625304a4a945310d203949de887f23ce1e9c3649567278618c4aac84611ff24fc4a71920722ee39bc829876b228d3fe68f393bd08c221fc3d386c92ace556428094e3240e45dc73790530ed6451a8f3d4c1282e21b2a60c87f2ace4f0c31886f910de4e1c3bf9172a77b559c9e18631292a03949e195670c6221fc437938710fa52549de94c127e25564907814723ce3c72a60c86f270e559c9e1863110fa52548f3945310d2556443f93bd0f4635e428094c11ff24b6c03593b49ff33c748f3c86f270e559c9e1863110fe1be43bf9172a7e316cc9f853c3a78621d4aac91e701ca483a8f3c14723ce3c729dec86d032e4ef28f3d1e707ae4e1a89cc86f2ab2504c9da51e7a78621d44378871270e55648f38873217244e40cf82131ff250dc05e80b31d2e3bbc09a83771d4638428f3d1e710de4a24082886d278621d49c3887f06261e8c072886f020a21b443f810d10d24b6c9e188712ace1be49c39559241e4e4c90393b50286051482888871dd652cc7798fc523024a9c0dc92052b6a21f43ba922722a20944a2191f51a8e35949e94e218e7a45428f3c86f270e0dac7ac956710fe1dfc8f353b590da4ed49038e4ca51321bc944806b1f2d4a2643f886f270e559c37c92890efe45ca944c6452acd3ea64438fa925113f1643f886d0d921e9c8298fc51c414f0e4389567270e21bc32193c31db621cc1e583c923be03f4087904f208e084c9f4504f90e2413c437819f27523a2c75190551eb253928efd1df10e13b6e43f886f270e559c9e18edb020a21b4086886925b6190c28085b32a9a40ac34a888726464a543d19597037251c276dcf1d27860f5c9c353c3a78621fa682cee10d2a4c8c68253c3aace190c280886f10e21be49c3955906264f0c082810f10da16cc76d8873033e543cac683e922c63602ac6c87110de041443693870f460dac0e0958c9db7041443687a30b660434434810f01fa4b6c76d8ee10d2a49bc44393230b0e47dc8b983e92032462c847838b251151c64368e4d29e24ed29e1d5670df24e1c321886f00d61dfc8b75567aace039443a8d7910de4f0c082947110d94f0eab380e510de01ac9e18873210621c48fe887f01ca16e443a556790de01ac9c395592ace21d490794e321ea21b443f914b10de4e1caac93c310e6559c85c88711f7e221c3fc88751cf64c8ca71920f21ea01ac77e8f811e3a504c7ac8ef324961dec95692691b56451c70b8e0f2119559e9c3956710fe21bc082886d00d6043443493b525b616cc3d18e4caacf21bc03593871f023c747ac956710fd4f0e437806b270e55649e1887501ca483ca7190f510da21fc6f7914ba5b6043443493b5229639326f7c86f270e4f0c43a80e510fe5564a71886d241e43d40358efd1cf63e0478e8e9728263d64a59887b005e4c240eb887126821dac6f78e59220d37be6f7886ca78721bc03593c31dfa35e4072887f0b723b1a9e1d3c31f3621bc072948900d64e1c7cc92db021a041443493b51f8239327ccc87f10de4e1c0358f991f024f0c07295669f3721bc072806b237621b29e1d3c328e24f0c437806b270e21b40828f810c823b842b38f9a9ea721348a853c3a7863f0432093c309fa35e4437806b1ea63a4c7c98871208e4f047a78f1d2b163bba7a7c86f270e55647ac836b06ea0f5c1f38f4f25363f9478f93bf2512560a9e1c86f00d621b46bc91baa70f4e1c43793c328924edca49806b282e039478e886d25b64e242d9887ea7134e247265449a76e4e1ca2493c3282e21b4a9c8d7928e154e69e19387282e21b4a9c887f27864e1ca0b886d1b9a5124a49870d276e16cc7a98871299e48944438667105e4c3493287db1b4d48969e1938710de01ac6e693b72892505c43685b31ea621c49128efd29265564a9d92db021a043c775926f1c9a386c43485871cb247dc8c0956b1ab2394c8479187282a48c28c0c86d24de161cacf91810fb64a9aa9dd3871e3951c62d68ec6a927524c43f522590de03f49125493a70e) (ReplayFast.packedGroup 6 0x52a66ff91ee9ddf3bbca5490f50b5a5372a54c86f00d63bbca54886f270e559c442836b1f2e445c6b7955922ae52bc990833b24854c869908e14aab321bc9c39567110a0dac77795592832501c9cb887aa8333bbca0c955910de4e1cab3888506d60fa4a548f971ade445c8338d771c2a361c8ab887f1cde4e5c3d1887d10f651f4885539790fe1e8c8e6532186aa4c82a0cd3871dde52a48ab830f1cde21f2777c86f00d63bbc87a94dd0b7221faa6ed55929ba21d2777c86f270e559c442836b1f2e4b6c4368eef283221a4a549157272e35e40cf887126de4d7407291fc9af321bc9c39567110a0dac7cb92db10da506443494a922ae4e5c38a8d791fe6445431f8871236a3b0c46a887b25724abc43e804f20464cdc365887ea047455c81194431ea546d643793872ace22141b58eef034621d4a0c8869087a46d488b8f97295255648ae83871aee076470a921906ae529c0bb83e91c2247e49bd86f5229221ea9bdd4a91aee3854aac886f270e559c442836b07d2361c8ab870f10fa4dec8fd944328b135e638a886f270e559c442836b1f2e4b6c777941910d252a48ab93971af25564a5f8e9b1ab634cc69c8d0c9d374e1cab388852952235443d884d2399356e4398885236a21bc1b591171dde55648ae8d771c2a0d5c1f483bf1ab63a6c74e928b036d356e0ef80a301ca21d4a1f8d5a9a1b2214aac886f297e38440d18d0d10e24dbc2208f3f10f60bac05054bf910a0b74a5f915d01ca0e1c43a8ee30c4e21c2a54c87f2ab221bc9c39567110a0daca5492552ace22143d185af05d6473443d54a990de21b403594a8a94f0d5ca5354a9aab252a487a85b9241e039443a54a990de4e1cab3888506d63e5c96d91b5222e3bbca0c88692ab249541898d4924264e5c761836b05d60b8c43d94a90d961e0443893ab03460e1443e8f1d1c214e5e437806b10de4e1cab3888506d64e5c4368fc129dd3c7670a8355294d53bea7780e510fe21d443793872ace22141b58f1d25b6505c436945310d235e4aac87a32aaa484c92a8e4d267e43c4439943f24c953be43f9567110a21bc035938706d6514c434941710da1e8ca774d7990de4e1cab3888506d655646bc8f05216614049de88751cf655644378885299a43d403584c5096e3e5c777814723c650c48ab8d292426076486950b3a16621f443793871e0a35e4ab388851f820dacaac8d3aa16735e4aac886f2ace22148598e7b270e483c43a8f051f820dac035911725d60c3c82894af06aa0d6c70a91cd1e3621ec6bb93f6a16721bc9c39567110a0dac0358f971e0a35e4aac94bf1dde13f4859817d1cb23f049758ff510fa1ebc7264ff590de0dac0358d791dde42cc975887f0f463fd2782c86d1e0a1c3c43e4d3b9a7651b2859cfe520160c1c18690b2a97f52fc4424f05a70e0d7caac886f2ace22141b5830f07d23c140278d7900d63bbc820911301a6478c27e81ff1f1a4fcc43a53bd9af214049075431898650c2828c86f1dde478c991955907d23c140f994891f1a41448895567aace21d407293bd21ea559caac920ea77b559c43a80e52ace4ef443f877f282221bc9c386f9062601aca369013239a454443d944310fa21d43bf864510de45ccaac8e7b22de3bbc96d8d1d1fe253144348029008e093c88980d323e247d468a81f11a1e33e46b280b901763dec9b48e9aaacf4ef443f85b90efe5044322886f270e1be48b99567062601acaac916f1dde4b6c7f98d1d1d5650b482c857710da21a421c844510f639bc3d1811f004621f47c790a9008e093ca2186c31b7e47c46bf91f51c2a33f47f79077205a3444a8b80eb046a08ec7cf8873033e07f44388d7d20ca3dfc1d88f769f3f21b434a926f0cca3e7a7f7c86d1fde393482390631f9619ac8928fa910e15046ab3887f2822039443a85b91d8d5046a08886910de01ac43f877f270e55648448875241e39ec9c190f526460c4ca36887d008e444c06993411dde404c8f181f1239a21ec7c6930923b20bac41f81d72b714d06437887f0efe422443a93872ab2483c87a946d10fa504443493831eb20dac9a0941310e2473485c939310f621cc4438f4b20514226320887f0b725044434886f00d61dfc9c39383062645cc8b78eef28324b6c43690891cde1e8c88c80a510fa3e3c8e68d0d008e510c43d80d3049e37847b95411aace21fca0880e510ea16e4763541190fe1dfcaac886f282221f4976946d21ea483a976c87f282221f4437877f0b7251b2a08c86f00d64ef443f877f270e55641879411241e43d4a3692ed20263e5c77791cd25b621eca5d8d2710e218bc9b78f3f26ba44649f68ec31cfa221c1e083e91dd24ed2976c86f277a21fc3bf941110ea4e1caac920f21ea51b473d93231eb20dac1bb941325da42a48e6915110f61b0c69388710c5e4d04980900f1d861fe43049119110e3cfc10c856f23c24434439852b226a541c7e692609a4f21bc43a806b261255649078e7b1a4e0c3c0eb8e9725b64ed4027835f27a150469de864110fe16e49c3886f00d65564a0890a9239a21ec98493ef1f2e3bbc96d91e31a1a542c7b99471061e013c1af91131c8e0fa29f7d3bd0c821dfc2dc93011c024e1c187886f00d645cc9f78ec31f42542c43692db0a6e013c1af8e971c2e44d488980d324b2478c0fe8e0b24bd5046809887eaacf)) (q (ReplayFast.packedGroup 6 0x40cc2d994f110e60b8c16e90f10e2655bc0319185271e521a819ceef0a5240ca87cd0f922f653b2819c87320664e0477787a30b6649bc3ef87e91eb244dc8bd95550aee44d484f53818b661e8c7268e5901ca0b748788713240a402c7f18305290d40ce2d98eef0f46393472c926f0fbe3d647718ee11d26534c27390332aaa4e046d4857722ae49ea9c0c5b30f463bbc3f4938110f6411c43987df1eb252f494b858d10e219b444395731cc601b486190c90c0649dc2bb905722ae485a9c0d3810f023642aaad55524a952f63ef87e91eb24a5c98f94bca06721cc87887152065364689a8d90a4ab3d6492a4e5f9dde18d42dc84470f02381a92ac7df24a952ce7778f9710da52cc72f8fb11ffa3f3c31985b922a2455ca6f8e6300d601a403688690a624c0468392011b8a1e4c3cd940b0f8620ec97f8e1710e23814a4c93e0a9bf3bbc31985b91ffa45448ab915f1cbe3ec404e51519dde397c7d894b322a2398c035806910d2537c89b5151a37621b27e7cffd29663f3c7cb4ffd90f61b2c7fe91510b72465a8a8ceef10f6397c7d886cb22a201a4434806b1cc652cc92a94df8c6614c4a6f4ffd9dde21ec365915100d221a48678ffd029a054c8c14ffd9f2e3bbc43d8e5f1f621b2c8a8806910d2433c036806b1cc652cc43692551ffa3d6480488710c3e3d2491e91830b8e170487a81971e4621cc7b6888706fa56a2804ceef1cbe21ec7d886cb22a2398c035806910d240243c98f97219e52cc92a8f591b763ff478f8f9d2a660e147f188871c5a3f6a6ddc8690d5e1ac43b68e1722b6480c6dd90fc9fb721b43d0887d009e3f6c439959d1e7938b671688690f6a3cd47f4515190f61e0443d85b922a23bbc3cd8d0f0b7218cc72f8fb122aa381a889c86d009e0d6490e4d0f9cbe3ec47cb809d29663bbc43694af0f42343c43e9255009e3d6488988710c3e4f2487a9183262244f47dc94b120154f2677788710c3e3e5ca598e5f1f62027468792551eb221b43d0887d009e3ff49e480a326ce21cc9a691671e82460c27e94daa6cf3bbc438861f1e3e1e8443e943f0b823b2c869819700fa4d9c9885113a966397c7d8809d1a1e3ff478f886d0f4221f402793c924aa52bc01580a31dde54cc03d888726ce034c8898d4310e641d42e48fd11fb5350e436887d009e02cc6a1819302ae44f272fd4b31dde3e5c4368e5f05d636ccab38e6300d601a403688691a1618cc2dc8531240245ec683c53124021fa4a6f90c305d6457c9808dc5252e21c487b86030b8e17047498873226e48ac683833b067e357c7e152978fd20bac93d9499252e427aab3d1bb10d936ce6d98f971cbe0baca598eef10da52bc3d087930f36559c3e587cd0f8621f4731806b00d201b40278d0b10d214c4319920129be43dc2bb8dc522be21c470b949924f638c4702922b013e3f6c19f81e303be21cc68d8fba9b673e5c72f82eb29663bbca0586330b7236cc731806b00d221a429894df22a2455c93d55a9ab523f8a6d9d1bb10d93f3e1758eef260e0d0c84e8f391cc649544348f590c6614c4900540b9f2e0baca598eef0f261e6c68586330b72559c731806b00d221a429890f72402537c43894992502221c6e2940aaacf3e5c1758eef296616e431987932ace4c7c7e78f5919fe36ca7e7d157226d559eab38eee9a170bac77793070686427479c8e6324aa21a47ac86330a62480272fc87b0d96397c7cb8eef1a1601a4434806d00c621b47e78f590fd61c5441e946f05ba1c4c7f191851df64e7482b8d671ac221cc85e949b10e24344a7e91571a523d6ca2854fd9dde21ec804959b29fa499aa37cfcf107a3bbc3f58f591cbe3e5c43d8d0b00d221a4867900900da018ca59886d24aa45ec915959b24ce51bca7ecd350e2a3bbc389870f230a3bec9ce887d20ae359c6b094fd217a1ec43d99230a8df3c7c436946f1f2e01b47778fe31a0e0e1c1be8d2122fa0524443861f10fa19b48c292e71ece53627e7ceef1a1601a4434806b1cc63f3c2989200a46348c44384fcf8c663bba690c2dd10e20e1c8ea8ffd013e0cf48be813d029221f46908fce9cbf21ec3658f972966342c72f886ca9fb34d47169033271e4e746b38d6110e6526ca7e559da1ea460c9d18ed29e6b456c70b85cf2405566eacd887a9cbf1e4c777887b00d221a4867806b1cc6397c42392011e6a456c8c1876d21ea567479e4e5f8f4221f4027887b00da01a443487150e2640cc3c994af1dde433c804861f10e23e747f190571cbe38b46b28d671ac221cc808945710821c34a4d8f8d29fa1724914876d1c2d53f64398f8d21a21724a7e8e12a19f18cc2988441219d3e7616e8083070e027c7fe8d0f829e05248c14d0b90da4eac38a8d0aa75721ec3c0804f008a21f49d588689a171c4c7f254b182123bbc6ae830b2962052409b93c926ce415c72f8d0b1a1e21cc7ce8ef524e649742e0882f2856221a95dc713257552cea598e6300d601a4a178868a93750fca4d54b38efe3bbc31b8f9729660bac2dc915f013952ce2dc887b296621b43d0887d009e1c543898fe4a5e3402c9788fe49f2f2214777863b1f2e398c3ef8cff00d221a42989200a22f43244394f97a37621b2a37d0f528dd559e8af809ca6231e848c18fb926214e1e2e0923ca9bb3db444350cf8f02433a9d5c6c7275552468cb833d2921) (ReplayFast.packedGroup 6 0x1f7c44293bb080e221c387887d19ea1a543368871285221b4aa8887326b6415c77d53bb9dde1f7c4428e5f10f60bac2dc85010d2a411c7ae954b285221b4aa888731eb20924a0393bb24aa3c7c6bb833f1e06450c1bf8387110e427c82594d51fc646ea8a1ceef22be1f7c44282eb0fd221c48a1953f10d2011403480a71caa12ac8b692410d923cc443e8e3327ae040408d8e14a4173bbc96d851f2a12482aa9fc5e30c0615da84fceef25b6440c77c909e9cbf1b2c72f5551aaa216e4a7855519dde1f7c44287eb0fd23d64aa8953f2812221c333882f25564eac1758343213a4c1c79c92151cc621a484a90c30a4e3f429d5ceef0fd21faca0488870cce20bc95595512a7e50a443693ab1d86374479c886926fe536ca598e291d963d948c287130e2a55ca9bfcec3110e3bbca6987351e8a4dfc8348f1f0f6248ac8ad8e2921854eae43d86cb1dde1fa43f59409110e199c41792ab2a7e55443ef8885285221b49d594db24e252cc714840d1d961c4c3a191850e2a55cc79b53ab90f61b2c77787e90fd650244438667105e4aacaa887df2a7e3d64a6993ab1c52430c7468f3910d2149c7e89095242a455cacd92671c061e4c70b4e8d9dde1fa43f59409110e199c41792ab29a61b2c9d58e2921861f7c4428f59073a16e4a6491031e794eaea9f94292965502677787df110a54fca1c8f511dde55443ef88852a7e50247618f592756239c90a8e291e7221a4a6985b90a62050490e8e8d21854eaea9f94292965502677787df110a54fca1c94091ea1507e03591baa8133bbc3ef88852812239ca9f94392aa23d64a0f93ab0b723a4aa0fc88505d6507a9d5c87b0d961a1433090471dde534c3ef88852812239c71495510fd23d64a14886d29924eac7c88e211e7a21f4a3d90c30b9240047488e17028204fc6ff9215012204e48f7547b8a3e158ca3d8e16a81354fca1494b2aa7f1404a9f88870b725022765d2db020a430aa9fceef0fbe2214aa885b90a0250a4436953f0d2a101c952d0472549554677787eb0fd250a42dc95511d96221c333882f281233bca598e292556430c88194a90e6a41a2955c8870b92172c95554a9910e3bbc3ef88851eb2440ca54909529913b2eaa885b91dde1f7c442942928723b2c43893d51c5252caa1cd429080e52ca9ead551285252cc77787df110a0dfcaa88f59299216e43f48407243a3d44a698e2127aa14c4a5488691d861d0403494391c0d4f5686193d51d2138863c98e20a95316e477787df110a1fa4a14886d25b614c428f8869008a01a4a5482eb25d152a62dc887b0d9647347c88e071e7a1e4c43e8f3f2952385aaa8c5b91dde1f7c442953f2aa23e542dc8eef0fbe22147ac85010d2a50fca03887b1dc71b2c8875573a43e481410290d0a21f1e042238e06aa135424436521da08e08dc7495509809e487ca84921ca8533bbc2948eef2852221431b85b329e2443c3d185b32ae5443e7779429110a18dc3ef9346a8533bbc2949428aadf170c2e29564a85350a4ab790cd221e08fc8dd510fa21e16ccab79429219a3b8c8dd510f8c663bbaa14d56f1c523bbc0359429221e4ffc438510f8c3e443a9ffd42900da22dcab790cd0f463bbc9ff84070812221c9868667105e1fa477d940d24a63db492e8e59298645929ffd42900d655bc71487a30b663bbc9ff8e4d0cce50fc4438401272e3d6476f87df21863f1c80080910e7a3d5276fc6331ddd4e5e42786492405393677785b30c663a4a72cc6331ddd3db682b81fb04024e2aa14d4291eda21c2a14c06b00da22dca1455659fa25592a14c8732ade43347778e290c3e430c2e2938c9edb21cc035956f1c5216cc7778f6d110e089420393ff0e2a50a29ffc61f1d26181c8614f6d9eda55bc11b8715285219b4929d56f080e01ac71487a30b663bbc30f934721861a543f4860b0b863f449294f6d8b663bbc7b693ff208e1c54a14c873116e55bc71490cd0f4616cc77794290c66412a9ffceef0b6618cc7495429a8524e2e9c58870a85301a4434806d10e63f8c82b94d5285205d49ff556f9dde18cc2d994f12ade3bbc9a385290e2a39643898fe49cb31e8c2d98e5923763932ab7c5b329e255bc77787df0fd23d643d185b3272e3b7c87c85291cde44dc7279441284a15dc67791551e7e21ec04e8e6300d201b484f88691c02341c9534e6f9dde16cc3d187df272e3b7c87c85290fd23d6492a9157213e39bc81e4edfa72e55bc7ac85b31dde3b7c2948f1905d64eec43d90cf0e2621a47db806925e13c662808f1920564aa443d888710e223547544edf9dde14a4777956f272e1e8c76f8f590fbe484c78f943f29e616cc34a82eb0a0233bc6898d491d861fa49c08d5d10d2521cacf947d1e86430c9398e631a7e402aa79c7eb0b82172c4388ea928a135767db806920163f946ae94f2a7033bbc7ac87df272e1e8c76f82e31a92415c77d9380a72f55bc77785b31d2650fc91585b305d64e5c43d556f8b6653c4ab790331dde1f7c7ac87a30b663b8487c8529220244dc72794251e7e455488d809d10f6398c034806d1a0e21a2880ceef0b661e8c3ef956f1dc243e481987e91eb24954737ceef0a024594aa585290b66455c84f94250aee39bc43e9101218637143018fd1239621c287ccf5921f13b86ab78eef0fbe3d642d98ee124f6455c39e916aaadf))) (q (q (ReplayFast.packedGroup 6 0x4774777887110e6170485794cb247d42be857887f28523f6444291dd1dde21c443985c12912483c84e887b223743d48e6509d9dde50a490790f529120bac84e911b1e7e457cab194b31c9d532ea14887510e621c4a658eef0fd23d6443f8fd9110a50a443a91dd10e2483c87a92e7263a1e4c8e452e79dde50a47ec920f241a1fac7ac90af1e363c7c97383f110964d0a857d42910ea3f648ee8eef10e221cc2e08623215e211c7ac87eb241e532c78d8f1f21a61c1c83d511ba85221d488d90c5013942be311954b0bfd3f667a8887ea3bb477443f8f519ea250a443a4f3d90fe147c79e8fd9215d47764428eef0a3e14cc96d887110e617048ee8f09080e21fc9b08887202a487c77c91269e1321cc7848eef0a5221b48ee9429110a14c44348045120a21c48e0920f241a532c87a887f26c2492479e87810aae21ec7f0910f23ad492643888730b8249246fe510f9dde50a49b0887f0a3e14cc4828873221e3d3443d8df71a51470607291dc9e134774a148eef0a5221b40729466a9971984a655267832e3f4a79ec53110d23cf493390f5295e3c229b0c87f0d961b2443d936110fa21b4777853110d2008c777853110d2013c96d806927b14d862948eeeab4b569443f4f1ba1ea3c6a887d10f10fd3d767ae9360a3c347849b0556faade21aa95dd2bb10dd4d162699344a327464c4424d359a6a47029a4d3491ddd44c68988eeea3bb50a443a521fa19a3bbc2988869008a147c29988710a524b6c43985c121ea487c7a88885202b21cc20388870ce651cc417859326bd34a6777954b10e2170491e8f590aae1dfc442920d1a523f826fbceef0bd237dc2ab8fe11e3e17c43bf9359280e543480a4df79bf637dc7f04dfd8a664d646fe91dca54b1e0443f4f518e263d42ab1d56310d94bbe9018e6320854d269a492ee9ea33d444358eef0fbe4a947fd80e50e1e21f4435804f0e0e1c3438a8eef0fbe50d490291bb10e621c47318625270d3fee43580e510d63bbc43687a31ff621ac777863b21254816435943528523bbc90692052646474c10f9326a127424c4355435a85250d4777509390da3bbc3ef934721253d464358eef0fbe3d4443687a30c763fec072930f21253d46a0e886aa54b4a94389886a9b5b48046d6923ca64f434499352a5a19a3bbc072863b261e46eaaa5c4892a9621aaaa8c7930f36385a8ebc06923ad536e2ba88f70aed4c9e9938886a7b7111c9ed50a3a14621b295ec6cb0f023cf28f0d1e10a424af27aec51f0a664af2970c09d25c2027a955d2ab10e553c6a86923ca85350a443f53d7a5b614c49eb538f9cc601ac90051d785d6475a987ceef1cc601ac9874e8f9e3e172c2e08e8f28a150a67778633285156963da95a4aadf55bc9c75429a85216e4a785429a8523e5c7ae806b285246ec43654b39dde071c8dd4f5da85221b47ae8eef2966536caa892a51c5248f490092db2306553c7a88407081208dc443870f109e20bc43e91bb10e65294889806d219254240ac938d1ad217149d44f519dde3d747a852a5a96650a44368f5d1dde16e47a892a50d2952cea14886d283e50a44368eef2aa252cc71492010a6221a403491baa9673bbc2dc942910da5544a59954b1dce48044348ee325b60114034887b27ae1c3c43e4f5da85221b47ae8e292aa23bbc78388690a62507c9004f5d8a0250a4a595551aaa216e4a785551a85221b4aa888731dde1f7c4428f591eba341490e94db21e2013c9d18ed329b23ca485b921510e2239c443866d1a053ca6a14886d009e0b8c16e8713271d43c6387887ca43b3d7477787df110a4874682942910da55444398f5909fa43c4794804f2ade4e3c73a95a70d963b4c87a823d118e524490a919311ce5374438549186825242ab7c06d06163f92794c70f10f94aee2e18527218543c6a14886d2aa221cc77787df110a43c477d521d9a0a3d74a14886d2aa221cc77787df110a1fac3f48f590a02536c90e804f2746536495d92151e3e239c4438ed3216e21c43368f292ade434a769c86d009e4e8c76952bba1e2026c95d521d8e1e21f2769ced32a113416a14886d1eba52cc28094db0b7234127aed42910da55444398eef0fbe22147ac85b91eba52cc90e94d31ea21a54a1c823d081a221c387866d10fa21c402793a31c0e21ec8ab886d19ea21cc9ad90571df5381e36587811c0e364c7619154a9a73bbc2dc942910da55447ae94b3243a38a43ef87eb0fd23d6427e94d3219e21ec78188871a6e3a4c11e9313225a44acab6949f0b8a21f4861804f25b614c4434806927ad4c4e4368873110a21c4387887d009e33d49c7938b26b606b49894d379e06221c867887b1dde13f42dc942910da55444398f5d0fbe22147ac866d10e21c3c43e804f19ea4e3c69a8d37070e518ca64915e9e073bbc3ef88851eba433c43d82eb29a616e4a14886d2aa221cca59921d1c523d64a1c88e71d26532490a915f06760cfc04e8f0300c601b40348869260214c486190c90c0653549a5538fa71e415c031900aa19f50a4436955110e63d742dc8eef0fbe221436590cf0f0221a403494791e7e381a7aec5b9285221b4aa888731dde1f7c44285011eba1a548238e5f10f64eec203823d110e1c3c336887d10e2013c9d1925522af455c1cd833b067e4c4c90581ad1ed1495672f887b1eb23bbc2dc85011eba) (ReplayFast.packedGroup 6 0x368c87a8f97032e21fc8e6887b1ea222147d28eef2686475c204915f10d2474c982853110e218848f0938f26b948fea1488751f4a3e5c42787130e1e21f491f8e6301ca410291fceef285221d46d190f51f2e21fc8e6887b1f4a1c54427870f10fa0d7c91f916d221221a42989349204a0944913870d1ea22214204941d0c4221c4072941f22be4e4c85c936b26464aaaa0eceef285221d46d190f51f2e21fc8e6887b1f4a1c54427870f10fa0d7c91f916d221221a4298941d240148fea14887501ca50a443a8da310fe1de47cb8fa50e1e21f49a487130e1a3d44442884f081243d48e6887b1dde48fc77d920d26464a0416c82df1a7e415c9558f8ca50350a443a887f1ea222147d28f97109e102490693232376398c91f88870ef21c3477792811ffe3c3c78f909526d64ca42e78fd09b4750a443a80e50e1a50a443a8fa51f2e3bbc9078da3243638a4aa78887264642744428fd310fe213c9a1870f1df620bc8e9887d10e621c40fa8623283e480486a8dad25b6559429e90a29f4b20f4a1488751f4a519c11c8eef0fbe221443f8407110e433471487e90fd63bec8dd80c31a1221c431090fb2236430c896937d1e79446e7d2942910ea519c11c941f219943ee31088870bce171489690fa9a1350a443a8fa5219a519c11c8eef0fbe22142048f971df646ec0618d09080e221c387887d0e26446c43d822f10fe1fa43f58f5925c2445c8ea8cf5271655bc70888731ace17242e593431fa23cdc049933520e547562e285c30c0e5592970d42910ea3bbc3ef88851f4a3e5c204870f10fa4334a33823923763bec88d887b032e08bc87a887f1c521fa47ac82eb19ea507c03488690a62430c31c86212686359c9708fe323aa3cfc1c391931f5e532419f912ea8cf3bbca1488751f4a43343f5946724364c8c8ee8fd90426474c43993451f193f66a148eef1f4a4334a33921b23ba38a443886210e261c54a0f8fd922c14776777887f23ba21c42e185c5280d4776a14887526463bbc3ef88851f4a21fc20387e90fd6084c8e992aaa8cf50a40728874a80f3bbc3f487eb285221d499190af2ac94ca699488869f4b50a47d290f5280e483a7d2d42910ea03947d25565aaca221aa03d42901ca21d27d2c87f1dde1f7c7ac942910ea3e9443d94071e3e519c8ee88710fd21fac7cb920d264642bc6af888727223f4470b932f2ada423c80b883f0b8a37ec9a19511248d4e4643a920d2646501c78f88711dde170c9c84fa5a85221d47cb80e52236483aa33ceef0fbe2214a14887528ce03947d25467a85221d40728887285221d477787df110a1fa43f590b9241a21cc99191d328ce3c7c84a8e8f28a251cc86894890afe3bec43654899fa221faa33d4291dde1f7c9078f591e363e5e7778f970c7250a443a946710fe03943d1886d0f4221f40279489293a46ea7cbcf970f4621fa7cbc8471f2d5226a1488752912519c0728fa5110e21fc7778531220621a479e91d70d9621ea7cbd42910ea21b4a4494671f2e3bbc0728cff1f4a48046d6887f110e4b6caa887a123063be443e90f502da569443d930f27ad519e4428f5110fd3e5e7cb87a310fd3e5ea14887529123bbc0728e291cc621b47cb946721724834907887f2646474c9d990f51fee1e4c43e804f1a6a3cfcaa585df0e2a3f5aaa5ceef2a9638a42bc85710bda1784a4b8f2d26b134d67318eef2a9634d4052807b09de4db2a44d42910ea0394a44942910ea3c94a658e2901ca4832a65d4cb110a3d4443f54cba85221d40728f2510e23bbca65921b219a101c43f90f5263a3fdc443879b0f2643dc43e92db120a44ac298931f225a013c9ab92bd27b221ea792c87f1dde4774a1488751e4a221443887a30f421e4c436887d009e52bc7318e292a960394a33920f21ea18847ae8f3f013a13bc9a954af8f4621b43d0887d009e1e4c3cd942910ea42bc99191dd10e252bc77780e51cd2188491a912b25b644c4298931f26be07dc434940f10864d0c03493da9cd31e8443e87a310da3bbc8ee942910ea3c944428871295e4c747349267227a3b4c43481f71c624d0caa88623257548d63c9879b0c4244ac91a9200a1ef50a443a94890f261e6ca65921b1c5243daa4ed42910ea039443f94890f261e6c7778e63293a21c4310912b271e20ec997921b21ef43d498e90f6a65f4c8c857935ea93b01a4434942910ea039443f94890f261e843cd94af293a519c906920f265e4d9487a887b0f0239aaa4ece63285221d407294891dde1024423949d271e480c9a18621222e405c77d8d671fc638ac9c58f652646084c868532f85d650a443a80e510fa013c43f8eef28ce483490790b926ca087487a819910e64cbc7ac922b22f64acc0f194db28bd4cbe0368e631dde527490187150b924cbc98f945f0ae9527631c949ca92f3bbca14887501ca14c4434804700d2525c9a18cfb09de53c2a4bd49729121c54a19923ca2bf0394a65536ba6d621ba84ecf5110fd53c67ac94f0a47f42bc90654cba41a50a4389886aa22f173488b549d90de552c90050af843e08648ee4fd9808a01a47f253d990d201a49ec51dda3ba3bbc43888730b8250a443a8fd9110a42bc8668e290812101c443882f293a532c91f87eb268948fe9019489109d4d1677d91bb00da4d12a65d42901ca21d2857d42910ea03944388eef0c42)) (q (ReplayFast.packedGroup 3 0x566a987d30f1f4a3e5ca149343202e213a84ed0f5285221d491f90cd213a039490690af2646483c7cb88450e623d1478f8f1aa1eb43d4a14930f202e21149a154e9a8524c3c80b8845268543d6a148875247e433484e888501ca3e9490690af110e4c8c90790f510da3e5c777884f0e1e21f438a870d0e264d248ed8fb31fca21a49a3806b0a7653a4977890f1b6e21c4109887321a23a3c7b28f371c5637448948fe31aca3c6c1f291fb288647943a1530fa8523e947778639247e21b429490cd1f2e4c3c907938f20854c3ea1480e510e948fea1488751f4a3bbc072923f0c724c3c8dd523fa85221d4072923f202e) (ReplayFast.packedGroup 2 0x1c4c435942910ea039491f90cd10da3e947cb8eef241e483499190af21ea4c3c84e87152a1a0f94a74870f10fa1c4c39d873d0e624d248ed8fb31fca3d144348e63268e14ec901890f10e2084c8688f651c5637647f18d6523f64044468887b254a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12000000220000000100002000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000220000000100002000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12000000220000000100002000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 188, 221, 225, 253, 256] 0x12000000220000000100002000000000000010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ false
    have hv : Q7.OrbitH7.ext p d 110 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
