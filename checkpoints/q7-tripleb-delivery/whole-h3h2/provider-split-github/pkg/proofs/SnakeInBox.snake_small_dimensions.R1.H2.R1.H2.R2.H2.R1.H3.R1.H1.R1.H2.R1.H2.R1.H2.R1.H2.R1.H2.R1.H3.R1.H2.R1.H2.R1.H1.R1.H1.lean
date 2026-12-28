import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xe9dcc252)) (.fork (leaf 0x17a2d45683d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13a8c4)) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1318b2)) (leaf 0x5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1458da)) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf95eb25a)) (leaf 0x3d0760e81ca38862064)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13766727e)) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x13583a)) (leaf 0x13e25c0f817)) (.fork (.fork (leaf 0x14227c48821) (leaf 0x14e86c)) (leaf 0xdedb624c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 44 1 (by decide))⟩,(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 20 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 38 5 (by decide))⟩,(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 28 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩,(inc h 13 3 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xf15db256)) (leaf 0x3d06e0d81aa34862054)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12de54278)) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1338b6)) (leaf 0x79072)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1498e2)) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xff5f725e)) (leaf 0x3e87b0f41e638859072)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13f6774ec)) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11b62f26e)) (leaf 0x20238440861)) (.fork (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4)) (leaf 0xe45c124e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 18 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 35 7 (by decide))⟩,(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 26 1 (by decide))⟩,(filled h 56 (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 22 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 40 7 (by decide))⟩,(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 30 5 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩,⟨⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩,(inc h 14 7 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xeddd4254)) (.fork (leaf 0x1aa33462845) (leaf 0x2b5))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12964b276)) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x108e0a264)) (leaf 0x5a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1478de)) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xfc5f13e0)) (leaf 0x1d239454869)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13b66f280)) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1368bc)) (leaf 0x7e0ec1b833)) (.fork (.fork (leaf 0x1d22e454889) (leaf 0x150870)) (leaf 0x12789e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 25 3 (by decide))⟩,(filled h 25 (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 21 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 6 (by decide))⟩,(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 29 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩,⟨⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩,(pinD h 14 1 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xf55e3258)) (leaf 0x1e6394718c3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f27c)) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1348b8)) (leaf 0x12620c09803)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1626bd296)) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1025fd260)) (leaf 0x1ea3545a875)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x146685286)) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11fe38270)) (leaf 0x1ea3945a8a5)) (.fork (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1548f8)) (leaf 0xe6dc638a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 19 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 4 (by decide))⟩,(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 27 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩,(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 23 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 42 7 (by decide))⟩,(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 31 7 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩,⟨⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(prev h 15 5 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12a824)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x126e46274)) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x106605262)) (leaf 0x4e01c)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1468dc)) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xfb5ef25c)) (leaf 0x1d239c728c9)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1386694d0)) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x114e22442)) (leaf 0x14227c1081f)) (.fork (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e)) (leaf 0xe05b924c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 7 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 24 5 (by decide))⟩,(filled h 13 (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 21 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 38 7 (by decide))⟩,(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 28 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩,⟨⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩,(inc h 13 6 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12c8a8)) (leaf 0x1b235c6a899)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13065927a)) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10d613266)) (leaf 0x640a813024043084)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5294)) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1005f93f0)) (leaf 0x1ea3cc6a8b5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x142e7e284)) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1388c0)) (leaf 0x2023f44087d)) (.fork (.fork (leaf 0x1762d459893) (leaf 0x1538f6)) (leaf 0xe5dc4250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 36 5 (by decide))⟩,(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 26 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩,(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 22 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 7 (by decide))⟩,(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 31 1 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩,⟨⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 1 (by decide))⟩,(inc h 15 3 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12b826)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13c8c8)) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x109e0c416)) (leaf 0x6a054)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1488e0)) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12f8ae)) (leaf 0x3e87b0f31c434859072)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1418d2)) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x118e2a26c)) (leaf 0xea1942a845)) (.fork (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x151872)) (leaf 0xe35bf24e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 25 5 (by decide))⟩,(filled h 41 (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 1 (by decide))⟩,(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 40 1 (by decide))⟩,(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 29 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩,⟨⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(inc h 14 5 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf75e725a)) (leaf 0x3d0760e51c431052064)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x134e6227c)) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x11161b268)) (leaf 0x1322240c809)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4298)) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1035ff3fc)) (leaf 0x1ee39c6b8b7)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14968b288)) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12263d272)) (leaf 0x1ee3cc6b8d3)) (.fork (.fork (leaf 0x1f62fc5d8ab) (leaf 0x184f022aa)) (leaf 0xe7dc838e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 20 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 37 7 (by decide))⟩,(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 27 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 7 (by decide))⟩,(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 23 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(cycle h [105, 107, 121, 123] (by decide))⟩,⟨⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 6 (by decide))⟩,(prev h 15 7 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xeadce252)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x125e44274)) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x105e04262)) (leaf 0x7)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14d69328a)) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12e8ac)) (leaf 0x1ee3a473867)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x137e6827e)) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11462126a)) (leaf 0xba16c0e81b)) (.fork (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)) (leaf 0xdf5b736c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 33 5 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 24 4 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩,(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 38 6 (by decide))⟩,(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 28 5 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩,⟨⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩,(prev h 13 4 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xf25dd256)) (leaf 0x1b235c6a8c9)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13d8ca)) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10ce12266)) (leaf 0x610a212422843084)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15b6af292)) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xffdf825e)) (leaf 0x1ea3cc728d5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x141e7c284)) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11c63126e)) (leaf 0x2023c440871)) (.fork (.fork (leaf 0x16e2d459833) (leaf 0x17aeee2a4)) (leaf 0x128820)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 18 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 4 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩,(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 22 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩,(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 30 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩,⟨⟨(up h 89 [90, 91, 25] (by decide)),(inc h 57 7 (by decide))⟩,(pinD h 15 0 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xee5d53a8)) (.fork (leaf 0x1d232462889) (leaf 0x2b9))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a64d276)) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10960b414)) (leaf 0x5d03a)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1546a128e)) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xfcdf23e2)) (leaf 0x1da394668ad)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13be704de)) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x117e2826c)) (leaf 0x1722dc1c837)) (.fork (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)) (leaf 0xe2dbe24e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 34 7 (by decide))⟩,(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 25 4 (by decide))⟩,(filled h 28 (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩,(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 39 7 (by decide))⟩,(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 29 5 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩,⟨⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩,(inc h 14 4 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12d82a)) (leaf 0x1e639471863)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13466127c)) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x110e1a268)) (leaf 0x18620c21803)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x14c8e8)) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x102dfe260)) (leaf 0x1ee3cc738b7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x144858)) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x1398c2)) (leaf 0x1da394668c5)) (.fork (.fork (leaf 0x1722d454839) (leaf 0x181efc2a8)) (leaf 0xe75c738c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 37 6 (by decide))⟩,(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 27 5 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 1 (by decide))⟩,(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 32 1 (by decide))⟩,(cycle h [98, 102, 114, 118] (by decide))⟩,⟨⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 7 (by decide))⟩,(prev h 15 6 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xecdd2254)) (.fork (leaf 0x1ca334648c5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13b8c6)) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x107607262)) (leaf 0x5602c)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x150e9a28c)) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xfbdf025c)) (leaf 0x1d239c72869)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1408d0)) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x115623444)) (leaf 0xda1ac1682b)) (.fork (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)) (leaf 0xe0dba24c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 24 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩,(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 39 1 (by decide))⟩,(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 28 7 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩,⟨⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩,(inc h 13 7 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xf45e1258)) (leaf 0x1e639c728e3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13165b27a)) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10e615428)) (leaf 0x7f0fc1f03c0700c0)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b866)) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1308b0)) (leaf 0x1ea3946a8b5)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x145683286)) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11ee36270)) (leaf 0x1da3345688d)) (.fork (.fork (leaf 0x1762d459833) (leaf 0x17e6f52a6)) (leaf 0xe65c5388)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 19 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 7 (by decide))⟩,(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 26 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩,(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 42 5 (by decide))⟩,(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 31 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩,⟨⟨(up h 89 [90, 93, 25] (by decide)),(inc h 58 7 (by decide))⟩,(prev h 15 4 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xf05d9256)) (.fork (leaf 0x1e635c69893) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12ce52278)) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10ae0e41a)) (leaf 0x73066)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x157ea8290)) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xfedf625e)) (leaf 0x3d87a0f31c434859072)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13ee76282)) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1378be)) (leaf 0xba16c2a853)) (.fork (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e72a2)) (leaf 0xe3dc024e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 18 3 (by decide))⟩,⟨(up h 105 [107, 121, 73] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 35 5 (by decide))⟩,(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 25 7 (by decide))⟩,(filled h 50 (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩,(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 22 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 40 6 (by decide))⟩,(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 30 1 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩,⟨⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩,(inc h 14 6 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf85e925a)) (leaf 0x3b0740e51c431052064)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13f8ce)) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x111e1c268)) (leaf 0x19222424809)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca29a)) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x103e003fe)) (leaf 0x1fa3ec798bb)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c288)) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12363f272)) (leaf 0x1ee3cc738e3)) (.fork (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15687c)) (leaf 0x1298a2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 20 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 38 1 (by decide))⟩,(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 27 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩,(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩,(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(cycle h [113, 115, 121, 123] (by decide))⟩,⟨⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(pinD h 16 1 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xea5cd252)) (.fork (leaf 0x1822fc5d89f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x125643274)) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x105603262)) (leaf 0x85)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14ce9228a)) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12e82c)) (leaf 0x3d0760e81ca388620a4)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1376674cc)) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x113e2026a)) (leaf 0x4207c0e81b)) (.fork (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec)) (leaf 0xdf5b724c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 33 4 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 24 3 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 6 (by decide))⟩,(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 38 5 (by decide))⟩,(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 28 4 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩,(inc h 13 4 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf1ddc256)) (leaf 0x1c23646b8d5)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13d84a)) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10c611266)) (leaf 0x2102202402803004)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15aeae292)) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xff5f73ec)) (leaf 0x3e87b0f41e638869072)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x142854)) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x11be3026e)) (leaf 0xda1ac32863)) (.fork (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17a6ed2a4)) (leaf 0xe45c1380)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 26 3 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩,(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 22 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 30 6 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩,⟨⟨(up h 89 [90, 91, 121] (by decide)),(inc h 57 6 (by decide))⟩,(prev h 14 7 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee5d5254)) (.fork (leaf 0x1ca33462845) (leaf 0x2b7))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x129e4c276)) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10960b264)) (leaf 0x5b036)) (.fork (.fork (leaf 0x15224444809) (leaf 0x153ea028e)) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xfcdf225c)) (leaf 0x1e23b4728cd)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b66f4dc)) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11762726c)) (leaf 0xee1cc1b833)) (.fork (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)) (leaf 0xe25bd24e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 25 4 (by decide))⟩,(filled h 26 (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩,(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 21 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 39 6 (by decide))⟩,(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 4 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩,⟨⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩,(inc h 14 3 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf5de4258)) (leaf 0x1e6394718a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x133e6027c)) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x110619430)) (leaf 0x14620c11803)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x14c868)) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1025fd3f8)) (leaf 0x1ee3cc738d7)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x146685508)) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x139842)) (leaf 0x1f63cc5d8b3)) (.fork (.fork (leaf 0x1722dc5a839) (leaf 0x1816fb2a8)) (leaf 0xe75c7250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 19 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 5 (by decide))⟩,(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 27 4 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 51 0 (by decide))⟩,(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩,(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(cycle h [89, 93, 121, 125] (by decide))⟩,⟨⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 6 (by decide))⟩,(inc h 15 6 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12a8a4)) (.fork (leaf 0x1ca334628c3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13b846)) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x106e06262)) (leaf 0x4f01e)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x15069928c)) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xfb5ef3dc)) (leaf 0x1d239c728a9)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x140850)) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11562326a)) (leaf 0x15a29416825)) (.fork (.fork (leaf 0x1ce2dc53827) (leaf 0x14f8ee)) (leaf 0xe05b9370)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 24 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 6 (by decide))⟩,(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 28 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩,(prev h 13 6 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xf3de0258)) (leaf 0x1ba3546685d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x130e5a27a)) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10de14266)) (leaf 0x3f07c0f01c030040)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294)) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x130830)) (leaf 0x1ea3cc6a875)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1438d6)) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x11e635270)) (leaf 0x2023fc4087f)) (.fork (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17def42a6)) (leaf 0xe65c5250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 19 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 36 6 (by decide))⟩,(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 26 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩,(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩,(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 31 4 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩,⟨⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 6 (by decide))⟩,(inc h 15 4 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12b8a6)) (.fork (leaf 0x1e635c698c3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c651278)) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10a60d418)) (leaf 0x72064)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1576a7290)) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xfe5f525e)) (leaf 0x3e87a0f31c434859072)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13e675282)) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13783e)) (leaf 0xbe16c2784b)) (.fork (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x176ee62a2)) (leaf 0xe35bf37c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 105 [107, 97, 121] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 35 4 (by decide))⟩,(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 25 6 (by decide))⟩,(filled h 49 (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩,(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 22 3 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 40 5 (by decide))⟩,(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩,⟨⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩,(prev h 14 5 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf7de825a)) (leaf 0x3d0740e51c431052064)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134e624c2)) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11161b434)) (leaf 0x15222414809)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d8ea)) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x103e00260)) (leaf 0x1ee39c5b877)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14968b514)) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122e3e272)) (leaf 0x1d239c728e3)) (.fork (.fork (leaf 0x1f62ec5589b) (leaf 0x1857032aa)) (leaf 0x129822)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 20 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 37 7 (by decide))⟩,(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 27 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩,(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 6 (by decide))⟩,(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(cycle h [113, 114, 115, 116] (by decide))⟩,⟨⟨(up h 93 [85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩,(pinD h 16 0 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xeb5cf252)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x126645274)) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x105e04406)) (leaf 0x87)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14685c)) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xfadee25c)) (leaf 0x1e23a4738e5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x137e684ce)) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114e2226a)) (leaf 0x13e26c0f81b)) (.fork (.fork (leaf 0x16a2b452825) (leaf 0x16ced229c)) (leaf 0xdfdb824c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 24 4 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 21 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩,(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 28 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩,⟨⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 7 (by decide))⟩,(inc h 13 5 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12c828)) (leaf 0x1f23646b8d5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12fe5827a)) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x10ce12422)) (leaf 0x2402803004003004)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14a864)) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xffdf83ee)) (leaf 0x1ea3cc728b5)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14267d284)) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x138840)) (leaf 0x2023e440879)) (.fork (.fork (leaf 0x1762d4598a3) (leaf 0x153876)) (leaf 0x1288a0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 36 4 (by decide))⟩,(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 26 4 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 22 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 6 (by decide))⟩,(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 31 0 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩,⟨⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 0 (by decide))⟩,(pinD h 15 1 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xeedd63aa)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x2bb))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13c848)) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x109e0c264)) (leaf 0x6704e)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x148860)) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12f82e)) (leaf 0x1da3946686d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x141852)) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11862926c)) (leaf 0x20230440841)) (.fork (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)) (leaf 0xe2dbe37a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 17 7 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 25 5 (by decide))⟩,(filled h 38 (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 40 0 (by decide))⟩,(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 29 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩,⟨⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩,(prev h 14 4 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12d8aa)) (leaf 0x3d0760e81ca31052064)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1346614c0)) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x110e1a432)) (leaf 0x12222408809)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298)) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x102dfe3fa)) (leaf 0x1ee3cc6b8b7)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1448d8)) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121e3c272)) (leaf 0x1ea3cc6a8d3)) (.fork (.fork (leaf 0x1722d44c839) (leaf 0x15587a)) (leaf 0xe7dc8250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 37 6 (by decide))⟩,(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 27 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩,(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(cycle h [105, 106, 121, 122] (by decide))⟩,⟨⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(inc h 15 7 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xed5d3254)) (.fork (leaf 0x1ca354668c5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x128e4a276)) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x132834)) (leaf 0x5702e)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14785e)) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xfbdf03de)) (leaf 0x1d239464869)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13ae6e4da)) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13683c)) (leaf 0xde1ac1782b)) (.fork (.fork (leaf 0x1722c454889) (leaf 0x1706d929e)) (leaf 0x12781e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 4 (by decide))⟩,(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(filled h 22 (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 39 5 (by decide))⟩,(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 29 0 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩,⟨⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩,(pinD h 14 0 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xf4de2258)) (leaf 0x1ce39471863)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e84c)) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x134838)) (leaf 0x11620c05803)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc296)) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x101dfc260)) (leaf 0x1ea3945a875)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x145e84286)) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x11f637270)) (leaf 0x1da394568a5)) (.fork (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878)) (leaf 0xe6dc6250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 19 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 37 0 (by decide))⟩,(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 6 (by decide))⟩,(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 23 3 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩,(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 31 6 (by decide))⟩,(cycle h [82, 86, 114, 118] (by decide))⟩,⟨⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(inc h 15 5 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xf0dda256)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d653278)) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x133836)) (leaf 0x7506a)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x149862)) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xfedf63ea)) (leaf 0x3e87b0f41e634859072)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13f677282)) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x11ae2e26e)) (leaf 0xbe16c2b853)) (.fork (.fork (leaf 0x1622b448831) (leaf 0x152874)) (leaf 0xe3dc037e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 18 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 35 6 (by decide))⟩,(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(filled h 52 (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩,(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 22 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 7 (by decide))⟩,(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 30 4 (by decide))⟩,(cycle h [41, 43, 45, 47] (by decide))⟩,⟨⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩,(prev h 14 6 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf8dea25a)) (leaf 0x3d0760e81ca38852064)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x136e6627e)) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x111e1c436)) (leaf 0xba1540e815)) (.fork (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x131832)) (leaf 0x1fe3ec798bb)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x149e8c516)) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a844)) (leaf 0xb0d5a2b2)) (.fork (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)) (leaf 0xe95cb252)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 20 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 38 4 (by decide))⟩,(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 27 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩,(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩,(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(prev h 0 2 (by decide))⟩,⟨⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(inc h 16 3 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x1a8e0b682968d4b01a40a5467f81ba045a33dc22704460ab2331c6630cf602dc147467b840e0a2a331c295015a02c41498209051519de0938129051606b40dd470982de1c22390c7210cee198c33d86ad082e19fc35286a30d221a34347866107ee0f941fc83a9077e1a2c1d483e506f60144144468b87060e5c34583ab07520f9c1f2838b071a01540db828a8d170e941c983a307720f2434583dc8d471a8c1d983bf078d1a961df86a507920f7c34883f88cef1c64220472188aa114c39084430cee1112390c6ad08261ad435e86898e3210fa356c6ad0d121a1c1ef87210d4a0f2a344c3f50d0e0f641e783d107e60f9c16483e48d0f1c841df83c68e471a841d747218d421a8c1da46a18d421c8439186870d121c7c31b47238d0a0e02390c71307211c7e14b828f06a2008c1a7466789ce199c274471d8a2e199428c469d852e148c06885248e37163c36f85908e171c2c14d85c304ae1702385c5c10dfa170a36cc6d90bc21c1c2ef46d985361b642f0870b0bbd1b6636c82a08cdf17f433785fe8ce3181433886068d4b1a8c1dc86a50e261a3c1ca46a38d461c6c342869c8e371c4c1c9468586f60a441be86cf05111c6621a8719086a1a1414a81d7086d1c66146843700f20a7a38bc09905251c561488267038a07ba389c38b0d060e32388c0c1019602ea387c1f105211c36150825905ee098234bc0eb0d2d1c2e0c0870705351c2606281468d031a040eb82948e0f09bc1484705828204fc327470382fe04bc0be470184720a6a37fc5b3049a16d237ec161053d1b2636481548ceb09cc13b829d0cea0a4a37dc5e7031a17a236cc5df0bc21b6413582988df311c424246f7853e04dc0b386ee8deb0a7c09b86f382d21bba378c29f02a60b8c0ab46ef82a60a7a335c5d10cd6174a376c2d1013d1bae2ba810b0aed1ba612e82f304c51b9e08a82dd02211a0e019868305151b962af85688cd3165c33485988dc317ac37046e3826e05da336c66d0be91b8633685f28db71b6c14c46df82560a5a36ec0bf04260a6a36dc0fb05b203f236cc5df03061782336c5ef0cda17c236ac21d0da91b5e16f81128dab086c32846d3841e099411c46d181420a52367c02903520a6233ac28f00d205a433a46cb844a1b2a366c0f301ea193a365c2290ca91b2609a823505351b1e07380e30c9d1b16306861c8cf319e427e46c38cf213ea360c67909f11afe33c84f68cc7198c21946bd8cc610c235dc663085d1ae6331842c8d6f198c215467b8cf6109235ac67b08451ace33d84208d6319ec20f46af8cf6107233fc67f080d1ab633f84048d5719fc20146a98cfe1002353c67f07fd1a9633083a48d4719841d146a18cc20e8234fc661073d1a7634683828d0f1a1c1b9469b8d0e0dc2344c68906c919f634483628c6f0d5431b867d068d1a6631b83428d2f03bc3274695852e059c349c0c501b118e6285850d018e0a5a33cc4f30cba13d2339c409038e102a33ac087051d1a0e0d78035052519fe1fd865b07f919ee20c841b051e01ac036829303960a7233bc4090596102a342c435086e1a0603f828e8cc7109c33184288d170f3c02b83d08d231a441f083cf07a21a2c348868f0cc20f843408395074a0edc34883e3077e0f22345c3a9058e0eaa340c3d1079e0e2c160838c8d231a443408661074e1a3c1cc868b07121a1c1bc86850cee19ec33f86830cea19cc30d8619061119ce33983168ceb19d419246838d060cba33fc67f067919ee33d834c8cef19dc1ae46858d0a0daa340c6610d1e1a34343868907760ef41d483ab074a0e541cb838b071a0e141b983650d0219f433c8345068e0d0419a863906651a061aa834f06a201643404691877e0f3231bc6370662195c19946378cf20cd2340c1b9051519861cd866107391a3e346868b070d1a36346868f0d0219f433c835706b20d441a2834706820cd431b83328d1f1a241b3468d8d0e0dd2345c68b0d121a141b4468b8d0e0dda344c35f0cbe0d82343c36d0cb20dba342c6770d020d6a33bc67b0cee0d2a33dc67f0cf60cea33fc6830cfe0cb2341c6830d0a186430b83068d0b19cc18a46838cea0c8a340c6770cfa0d2233bc67b0cee0ce233dc67f0cf60caa33fc67f0d02185c30a83048d0319cc189467f8cea0c8233ec6770cf20cda33bc67b0cee0ca233dc67b0cfa185430983028cfb19cc188467b8cea0c7a33cc677064e19e433d86110c1e0bfa33dc673061919e633a831a8cef19dc33c86130c220c0233cc673061d19de18e8675850a0c62339c281061519c600482eb001519be00482e9001519b600482e7001519ae00482e5001519a600482e10015199e00482d70015199600282bd000d198e00282bb000d198600282b9000d197e00282b7000d197600082b50005196e00082b30005196600082b10005195e00082af0005195614382830551194e1428281054d194614182870549193e14082850545193610a80068c9707440034649839e001a323c1cd000d19160d880068c87069c0034641834a001a31fc1a3000d18f60d080068c77067c00346398332000a31bc197000518d60038195000918ce0038193000918c60018191000118be001818f000118b605c80008c570194000462980c60002313c025000118960028013000d188e0028011000d1886000800f0005187e000800d0005) (q (ReplayFast.packedGroup 6 0x1b6636c86688ee31dc434246bf8c861afa331c6430cc51aee32186ba8d33190c34c46b98ee21ae2338c6710ee21c6234dc7710d3518e633887710c72130a357c7710ce21aba35bc7710ce21ada35ac7710ce21ad23c7c78f0ef11c7636c871c8f5b1e3c2d146dd84221b7414c468d8d1a123c24b47ab83ee07d432a47a984ea1e5e13287968e430a7c0b580810ddd1b3e36782908cff047433f46db8532047436d4783845a1e0c3a546a78ce21dc422c86a68cc314f414b85510aa619842a0852f0a651e9e0f282908ce709340a8829c8daf1b5c08a468983fe0a42350c7710d421a2422b86730f4e1c82344c6890e4119ce3ca84428f1f0a7c2cf87110b411dc620487710812102c3c7867305211e3e033828c8ee30a6c3b8840a8d471a8c14f46718ce20a22321c6430f1e0a6236cc6d905111e9e35c869a8f230a5401d80af0f211e96128824f0ca91e8e1f3806107c91e8608e811a8f3f00743cec0170cad1bf612b86fd05351e6e066879982461a423cbc22d0e851a7e235808d08d91ad61df86b48ce319c4343869e8f2b11ac044846c8f27023c048864e8f230a54052806f0da11e3e27f86dd0a011b662c386d90b11190e27f82110a011b1614a8045052e048c08880cd053d1b86323870e8e4f1a041464645853e0334322463b82ce1d3a3bfc01f0efd18fe31f863b0e4d1af608e81128c831d1c32087488e5316a4336c5af0b6d1c6e09386908cd719ac38d866d0e521af437086c48c7b18f432187268f1b045c16d81128ea71d4c14f4645853e01f40b586ee8e0f09c438382988e7f1cfc322870e8f0b0a6c3c187848f170104021864e8f13025c04a866e8de701cc379478783aa074c328478585361d143a5820d03861952326c74b0c9a1c02391c07d00e60a340ff86810e451df6022877c8f07092412586548ea71d4c167874e8f0302a405a82aa8eff005c02180710cad1d8e05e87628efb02ac052806f01451c1e383818305351b66090822b053119be06a80d70c9d1c2e11882330ca11bae2bc857b0dd615b42b185648e2714c429f46678a62150a35fc6bf0ccd1ace24984a48d4f1a9c24247198e32118a358c44908c51aa6224845c8c7318e435484b28c7318e435884a68c7318e435984948c731a9c31c84868d4f1abc35384728d5f1c64357845e8e331adc38c844a8d6b1ad41ea87130e160fb235bc6b50d6e19bc1eb466b8cd61b623bdc5b10b711de62d285aa8cd3161433447778ae615fa3bac5710af91dce2b085688e3f15242aa46998d3a14e233cc4cb0cf119f626686788d5b12b425e46ab895a12fa390c72108f91a86390847a8d6b1ad435083b08d6b0eb41e246c58bee1b1235ec5f70bf51a6e34d84668d131a6c23247218d361c8423446b98d72113234dc69b0d121af435a86ab0d5a105234dc6b908a11a1635c844e8d8b17e4362466d8bda19b236cc5dd0db11ca62ed87288cd716fc335471b8b7a1c6a334c58d0cd11c762c5871c8d3b142434e46bb8a0e1aea331c5050cc5199e28186668cf3136433c46c389ae1b0a360c4d50d811afe26986be8d53128c358c4910d67120c31cc46f0d4f116c357c719088d1ade1f587128e331c2c38c86b70d5e10341f486a68e331c6421c470b87a619be1d683c08d3f0d0434f4671867e1a7a362c6c50ce219bc30146718ce2182a362c6c50e1619bc300470b8ce21822335c66b0b9e1c2c2e3466b8cd6175a38dc71b0b9a1c2c2e2471b8cd61752334c6690e361652334c6690b391c7638e871b0b251c76334859a8d3b1a7438e86390a291c7638e85208d3b1a7429646bb8d761acc31c85128d671c7428f46bb8d3a14aa331c6630d7618e428846bb8e3a1472331c69d0a51199e33386630c72143a331c71d0a35199e34e85268cf319e4333866309c9199e33384f08d871b0c35d866309c51aee33384ee8d831b0435d866309c11aee33384ec8d7f1afc35d866309bd1aee33384ea8d731ae435d86ab08221aca35cc71908791c4e38986b90d621aa420747138e3210ea34fc69f0e261a1434d867d0d321c7a3b8c1c905211c4609e829d026a08bc14d46a38b921a8c2e5468b823a0a64132868a8cbb1974388476f8cb200dc01580268edb05ec150476b828e0a723b4c1dd05191d9e07b82988ecb08ec14d47638cba02ea3b0c0f905311d7e07f82988ebb03f414c475b8cb2009a32bc65700291d660a4829c8eaf052c14e475582b20a7a3a9c155053d1d460ab829e8e9f056c14f474d847a0a6a3a5c23f05351d260ed828c8e8f0764146474584820a6a3a1c25d05411d0613082a08e7f07bc148473d846e0a6a39dc25f05411ce612d82a08e6f0174145473580b60a2a399c17905411cc60dd828a8e4f06f4145472383fa0a52343c019033a0a32355c6ab0d0e0fbc1f883e707ca0efc1448061079e0f541e187230752011c1d546878d0e0f3c3938289077e0f0c39183a9007e0eaa397c0cb01a6193a384c29d03120a7403487088e5b012c024864e8da71b4c14d472b82b20a7a38fc71f06a51a1e34383d88db31b642f247298db2178a393c68707b51a16342837e8e271c4c1c74725852600c405987168c6f0a64107822b043d1a2e14c811f041e0882330c54b01b61532347c4af03e612c2332c6650ca5198e26e866309b51a3625c84bb095e12c425482d509411a4608882c50231) (ReplayFast.packedGroup 6 0x1a2634486ce8f4b1e9414f474185421d0417c87388dd31ba4150477f819e1dfa312c6250c461a7a3a7c29f0dde0b343a7462b8c561b023cfc07305191d7606682968dbb1b743ae471583d6099c3a14663852207ac14881c503fe198a367c6cf0e291a5614b81230d291c1e38382670ed9190e0e286428e5f1cbc3cf464b8e7e192c32a464f827604e43c5476b853a030c09c876a8ca70a7c32980cd052d194e17986530c9e0a6c2d382890cea15ac14b828d051e0a7c03985810b76111435c869b0d421e5422c84610d46126c356816b0efe1c743da879b0f4a1bbc3a885d901ba18b434b852f0e2205740b18563027618ac3d486290e860a742d682930d1a1afc37f87930cfa1c9426083cf0d6a1be439b85750aee1984080810f0f0119d6144864f0536194c146828f053e01cc179827f04fa086414b816b0efe1e9437786750e021e5c14e813b0d2e1e62380c28b053e05ac37787110536083c3a886fd0e8a1c0432382190dea187c3828173027e05d414e878b0d8e1dec34886eb04561a2c31b86df0cf61b2c36782030eb61a0c31f863c8ceb1c44147871b004205cc33a87428e431bcc14e47b981ba1ee2327c28d051e0a7c0398773052d194e13482908eab0a7c09681690ea91a7e235846d051e1a7c32946218f16047406e81128e2f00b438b461f8c3e18840a086ba8f3f1e7c327477b8f16044a34cc2890d321dec39086e10d3a1dcc09980810d2d1a76150829b04ca1a7414846998e42033414e813b0d311c863bd80cd02d61c84377807b0d2d1dee14480cd0f311ebe029805e8dc303b43cd82888da709540e286d28d3b0a6c12a869c8d33048c3cc8697003e1a5239dc2a103d609a439d467584ee19d405982928eaf0a7403487568ca7022c329471381021c4a38dc0cd0e3518f631e82168f4b01cc3d246818d021bba35dc16b0e421bbc389c07b0c9d1f0e091811a8e3b03c43cc473b8e760bf439c46d9896a1b0a3bbc5a70ad615bc3bb86d88dd7094c12387448ddb0a5403a86ec8edf025c3b747298c921952396c72d0e511b6636c86eb0e391d2e1f3874b07c9199e29786670f8614f438946798cf21aea33ec67d0d311cce39985668d371a6c37046c389921b0a3bec4770ef91afe0c5829d04f60634149476b8ed60a723b9c773053d18e631c86be8e6f12843468737098e131436187ae8f1b039408e878c8e3b1c742d6829d0536169c37f877a8c73123c31c47c38a9e1f0a39ac03101661cd23dcc1250f711be6222828d051e11643ca86f88f8b005c14446a7898e1b0a351c4750ef91ede34b87b68df31aa437c47b581da1e623d7c7b10f5e1ed2336c6f909311ace37c86b28ec313143d7477b8ef61d8433686a28f8312bc3e084b08f031e0438b4783853618cc31a81c30f051b4634b81108cc315d408685768df703b43cd47b58f6a1bec33047a78f4e1b4435346a38df61a8a372c7b50dc919c636886708c731b443d386388d5f1b4435746b58da21ad237cc7a70df11a863d386a1091a12723e1c7b50ab51b863d3848a8efb1e9c24447338f6a15723b6c2a10eda0b4c39947938f261df23b5c1890ed51d9e0a181450ecd1bee37d86e1053a179c13d85e88df71bec14946e18bce062c2f4464b8c961b823e0c1f3013a0a4a3d3c47f0f4e1202346c293094212ac34647bf853609243a246858536092434247bd895e026c25847bb8dfa1d4235bc6b70da30ea43c783aa8e6f126425487368f4f1e9c36882948f7300f408b47b78c9e00bc083465183ce07a432847a582ca1d423d6c7af096a1312360c6290e2d1ebe3d786c08d7f1ebc35f46c38f5e1b0a33ec7af0cf919e63d786788eeb0a8413482190e851dce06686f182d61bc2330c5330a8e198438f855d0ee6159c3ba856f0db215e43bd871d0f5a1a8a330c5470cc11c46388829e8e9311ac0ef846c8e6f12dc24786b28ce719cc39b463b853e18ec16686f68ed31da417687488e6f1cdc3d2473183561cc23b5c29d00d21daa3d7c4d10f5e133a34dc69b08b211823dac55901e2155a35ec0e50d791a7614d81c5041e1aae39e82fb0e011d2e0df81c10ca91b8e0f081eb03da0a4c150818501ca1b8a31dc1370c751e7e03b879e8ecb0a6c3b282f50e951b460f682908ddb0a5402280a5052a1bb4368465f827204ec32f46ad8d5a1aac25784b10956128416a849e8c870a6c13387008cc70a44133873e8d831b04331469b8d3611e235dc6bb0c861a7429d47b38d7614da3d8c6bb0a69197e026865e8f5f1ebc05382888f5f0a3410082908f530504099813b05361ea414e47838f060a6a3cfc0390f3d1de63d482a08de71bcc14f46a5853a0614352479d80361e7232ec13101be02f432e46b18ee21ac238cc1390276193a3cbc2a1043209cc3cb471d8b061c7232bc01f0cad197e027864e8e53049c08d478f808e0a2236cc6d90f1d1e7601c80710f391e8e3d1828e8e0f1c1c14846b785120efc35b47ad8f5a1ca2381c0e1030e1c0a3d5c4af0f5612c23b0c7ad0b511dae14e81690ed51d5e14e81690ead1cde0a7824d05391cd639a82c30e6d1d7e14c875f057e1d82342c68505351b3e36782888f4b1e9432f86528d0b1d9417787448cd31cfc3d24715852207ac38a466b823a03a43c647a78f4e024c14947a380460a5a35bc6b50d6e1e8c1e746c78d8e1af2351c6a30cd5))) (q (q (ReplayFast.packedGroup 6 0x4623c7c2990f2e1bec14b46bd823a039435e81190f1e19da390c73905261b9c0f087210f2e0a5c066871b0f2203d407986cd0d751c8639082988dcf0a4c39c829d052e0334373828b0e460a641368699051a1ba4149829d052e1b9c145872305321e7c37b46e985421b243744723840a03340b481e10e721c8c10281e1026e1e343324723854209dc133870b0e461bbc32787110cd61d0a385c2a10f1e06cc0da866b0e151b9e0668739007a049c37382990d320a3431d86228e171c2c38a476d854203943b64739853e0a2439c865905321cec384864f0cfe04b4388876b0f6e03743298069031205a436e81030eb20a6c33187648dbb0a6414d811d0db91c2639c86530e120a5a3b2c29b038a099c14c80dd0e261d9408486728cb31dac14f8699052d1dae39c829f0ca61cec144828d052e1dac0c480c50e1204ec32c4653852e194c14f82890d321dcc14c4653853e0a2439d828d00e6194c14c87a1052d194e3db8653051a0a7c386820f0d9e01cc3db822d0e721cec0b481eb0e2e09143a286fd0e5604ec09c875c8d9f0a34367873a8e1b0a2414f829b0e1a0a7c3c48699052d1c3614c865d052d1e2614d828d0d9e1cee39d82968e070a6408e80dd025e05fc3818789012a1c343108763017a040c3af473b8e760a64144829f0ee703743cd465d8cba03743b9807b0f151cee39d829f0d320a5a39dc289053e1cec14c80dd0f360a5a39dc7b70ca60a5c14f873b053203743cd82888e770a5c14e873b05121e6c14f4739853e1ce414c828901ba1e6c14b47398e720a7c34c82968e731ce414f828d00e6193414c82890f420a5a326c29f05121ce4326813b052e1a5e3c886970f35193614f828d0d860a5a3d0c0dd0cca048c066864f0f411ce639c829905120a7c06e879b052d1ce614f87b703d60a7414982890e721e1414b473985361ce43cd82968e4300f439047b7853e0a2415080ed0f360a5a3aec189052e1d740628123003e1eda32cc1230efe1eda39dc0ed01e21cea337c1050cdd1c4e14c811d0d121b6c36e466f8cfe010433747a38f460a7c040807b05121a5c3cd82968de30624039828d038a07fc378826703d61dac38986590e161934331870f04aa1da409686490eae19540a686348c5f0a84116862e8f470a243d1828d053e0a5c34c829901ba1e6a3d1c7a30d0a0a2439a86a30542099c0f585d9077e1dc43ca82970efe0a7c066816b0d9216ec3b987a50f7614bc2c0879901e21df434b80eb01ba0f3c34a87930532158c34c829d09821e5c3bc84450f7e1e0c35b86a109421d2c35786b50f5a1ec43d985330dca1ddc33384590c711b7634486dd0c851a16351828905261a1414b82a103d619c4146816f053e033434c86ef0532193c3e147558ece1d52342c29705261a8c15081eb051219c414b812305121dfc0b7829f019a1b0c34a864f0d2e0442338c29d0e721e6c14f4623854209dc311829f0d861c4438a46cf853e05a409686ce8f1b1e7c391878d05311a8e14f82890df60a5a35bc6b70d46111433882550d0a18cc3a5464d83fe09540e2864c8f1b1e3c3c6464d8eca19343254785853e1e7c3b947358e6a0a2a36ac2a1045a1b5231ac20d04851b5636a862e8f87048c06686e68f1704743c580cd0f8518ce31986350f091eb625087ac8d6b1ad434d866d0f2a0a3422187a70db119b633686b28d8703343a746b3894212a435986c28f6714cc3d947ad8cda1eb23d9c7b30e651e263c486c08db3128425482930db21b0c3e086b3891e1aca386c0ed02311c5e38b870c8f5b12a43d6474f853e05ac3a7476d82fe1db239ec73d05351e4634c877f05191bc6041828e8e671ccc29e85408efb0a2406e80f1052203ac07682a1053203bc14f87130efa0a4c01886f1051a1e44059826902d6033439786ef0d2218aa3c8c79105111bc634c829e8efb0a7c06e82990efa037407880ed05420a7c14881e305321bc414e80210eb91df634c828c8de30a7c06687790de20a6a35bc6b70efa116435447ad891e0a443d687610d1e1284359468585360834342469b8d361a32350c6a10d361ab434686a68ce31ad433847338aa61cca3d9c7b30a8d1ec63d8871e8d8712dc3614761896e1d8234dc69b09351a8634d86a08f4f1e9c24c46b78d6e1ac23b8c6b70ee11b3e367829e8de31bc414f473981da1ce2321c64305351c5638a82a08e6b049439a46a78d4e19e235ac6b50ee11f063e086250e921ef23cfc6990f3d1c5e14b82890e2e0a7a3b4c76905191c5e076879a8e43049433f47b9823a1ee2374c2a1043209dc37446cf82be01cc395462f84e61c52378c0730de118c614686310c5e09540cd86ce8d270a5c09186928d9301cc38886c902be0a6c11687208d7f1afc13b87168f8b07fc3e2828c8d231c4435f81710dd11efe14d820d0f7d1c7e38f853d0a891aa635b86a88cdf19bc34847458e8a0a6a355c6ab0535197e32f86648f4b0a7c0b580c90f49199614f81670cc91bde14f80cd0ded199606686ee8e9b083432a47458e8a0bc43a647bd8f7a19943d546c182fe03840c3817c8e7b095439e47278e9e1c9c377469f853e01f43b94623843219ac14c479d81ae1e72321c2550c851b360a086cc8e7303c406e877905311c1e07287068c87190c14d46cf851a1e1c3a34695853e04ec377475d8eba1a5235dc6bb053d) (ReplayFast.packedGroup 4 0xa2c39c829d02d204dc09d812d0c9e1b8c15082670e820a5c06686c7022a02043bf86df0cae1eec14686870f8a071432187470f46082c3c381fb03f21cc2373c6e70d860a5a373c28d0dce1a6414b46e7851a1b9c39c8299023a1924318876d0d121d9c37387030c611d9e31780f10ece1d4c06682968c63192414c828d03fe071431887390daa192414c828d03fe071431882550dce1c1c355820b041a1944387873f0ed2033414b47698ed21c9c0b582968dab0a8436a862f045a196c078866f0e251da63b486410e511926373864905321db406e873905320a34344829d023a1b6c3aa807b0cdd192614c829d02d20a340ff81c50c620954373864905421a0406682968d031a0437786410de1192614e86e302d20a3412a81c503fe1c1c387873f0c92033414b46498d021da432086490e9a0a740b481c50e0e1a94334873c8f731b9c39c80b30f721e3c3ce8721054207ac3cb829d00d21b2406682968d931b2437987750e321afc313871b052d1c863c7879d0dce02cc01e8721027e0504366870500561dbc3a78297024e00843d7872c8e9f033414b47218f1e1c843a782968e43033414b478f851a1ee434c82968f731ee414c46e78526078439c86e70f1e0a4c390828b040a1ce43738279023a0a5c06687a30d7a18bc38580f10cee)) (q (ReplayFast.packedGroup 3 0xa3c144865f0e720a5232fc28f052e0a7c32f82930e721bb414686c505421b5c14c869f0c8a0a6c38886d28cbf0a7c32f86c50542078c36b82990ef21a4c14f4779853a1de4078879b052d197e14d869f052d1b5e14f86d7019a0a5a36bc045023a1b5a349c07d052e1a4c0b380cd0cbe1a5409186d08d270a5c0b7801f019e1a4a34ac0850d291b1639c80ed0d891ce639c829b0cba1e1414b465d852e1ce414d82990cba0a7a39cc29f0e721b9c3dc82970f2e1bec14b4797854207ac3cb829d02761a5a3dcc7390f720a5c066862f0dce04fc0a0829901ca1e2c14b462f8c5e03c43cc47b98532047437387110f72) (ReplayFast.packedGroup 0 0x522))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004006000000040001000000004000000088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004006000000040001000000004000000088000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004006000000040001000000004000000088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 122, 156, 174, 205, 206, 218, 234] 0x40004006000000040001000000004000000088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
