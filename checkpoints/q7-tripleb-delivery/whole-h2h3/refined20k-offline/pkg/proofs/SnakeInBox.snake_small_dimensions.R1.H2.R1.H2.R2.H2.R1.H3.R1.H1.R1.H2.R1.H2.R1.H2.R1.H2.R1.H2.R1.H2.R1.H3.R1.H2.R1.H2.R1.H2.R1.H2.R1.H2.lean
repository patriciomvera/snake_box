import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876))) (.fork (.fork (leaf 0xc214427849) (leaf 0x109e0c416)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1418d2)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb8d6a236)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122e3e272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x114621440)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe35bf37c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x148689510)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120810)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13e8cc)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4586)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023fc4087f)) (.fork (leaf 0x13e26c4781f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x134838)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12681c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x142e7e284)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11e80c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a64d276)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xf85e925a)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14b866)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb0d5a2b2)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14685c)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd0d9a244)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x103e00260)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x1706d929e)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ce12266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdbdb024a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x126645274)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf3de0258)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac668cb)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11762726c)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14be9028a)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x134e6227c)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1308b0)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe05b9370)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x145e84286)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x11f80e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf025c)) (leaf 0x19a32c6284d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x1626bd578)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb4d62234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x152e9e28e)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd45a1246)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee62a2)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13e675282)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbbd702de)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124e42274)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf1ddc256)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x11218f) (leaf 0x159eac292)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba354668c5)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x115623444)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xcad8e240)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x133e6027c)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xffdf825e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x168eca592)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdf5b736c)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x144e82286)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12c651278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12e8ac)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1616bb574)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x138840)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea5cd252)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15069928c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd259d338)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x140850)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x105603262)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x1736df2a0)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2844f88f) (leaf 0x185703604))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10de14266)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdcdb224a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141e7c284)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xbfd782ee)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128649276)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16228448889) (leaf 0x15e6b5294)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c728e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce9228a)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x14f86e)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x144858)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc758723e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfcdf23e2)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x164ec2582)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb6d66234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d5254)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x10f18d) (leaf 0x148860)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13b66f4dc)) (leaf 0x1da3ac658ab))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x108e0a264)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x13a26c4681d) (leaf 0x152874)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10a60d418)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd8daa248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb9d6c236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13a844)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf0dda256)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x10d18f) (leaf 0x149862)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x114e22442)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc9d8c240)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13365f27c)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdedb624c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x143856)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc2d7e23c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x13c8c8)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf95eb25a)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x160eba296)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11be3026e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe95cb252)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x14f69728c)) (leaf 0x1ee3cc6b877)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd1d9c244)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x131832)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1508f0)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4b88f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b284)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11d88a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b846)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf4de2258)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15deb4294)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c69128a)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xcdd94242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd260)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x146685286)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfc5f13e0)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x14c8e8)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb5d64234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11fe38270)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13ae6e4da)) (leaf 0x1f63b4758cb))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x132834)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xa213c2684b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1338b6)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xbcd722e2)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x125643484)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12c828)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15aeae292)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1368bc)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x149e8c516)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1696cb594)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdfdb836e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x145683286)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xc4581300)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12d653278)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xfb5ef25c)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc576)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11a804)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11de34270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14785e)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x123816)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139e6c280)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x151872)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10e615266)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xdd5b324a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x14267d284)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12964b276)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xf75e725a)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1378be)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe7dc8250)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d69328a)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x122814)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x1035ff260)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3ac578ab)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x113e2043e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x147e88288)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc7d8830e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x12f8ae)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1656c3584)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb7d68236)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1566a5290)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13be704de)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x10960b414)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x1422744681d) (leaf 0x17a6ed2a4)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10a60d264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13d673282)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb956b236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12363f272)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xf05d9256)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x157ea8290)) (leaf 0x1f63cc6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x114e2226a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x120890)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x132e5e27c)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfedf63ea)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x14d86a)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e25c4781f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1348b8)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12689c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e4fa)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11e88c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13c848)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xf8dea25a)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14b8e6)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b62f26e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1298a2)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1468dc)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd159b244)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x137e684ce)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x150870)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4d88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140e7a284)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x11d80a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x126e46274)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf45e1258)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15d6b3294)) (leaf 0x2023fc7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11762744c)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14be9051e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcd593242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x134e624c2)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x101dfc260)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x16bed029c)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x145e84506)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x11f88e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfbdf03de)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14c868)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb5563234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f637270)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x15369f28e)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e280)) (leaf 0x1de3b4758ab))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x107607262)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xde19c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12581a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbc5712e0)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x125643274)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf25dd256)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15a6ad292)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da394668c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13683c)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x128820)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x149e8c288)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xcb58f240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x133e604be)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1696cb29a)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110e1a268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc3d802fe)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12ce52278)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfadee25c)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc296)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1388c0)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xeadce252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x150e9a28c)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1408d0)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10de14426)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdcdb2362)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x141e7c4f6)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xc05792f0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x128e4a276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12d82a)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568)) (leaf 0x20238460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac728e3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13783e)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14ce92522)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcf597242)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x136e664ca)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x14f8ee)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x14227c4e899) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1448d8)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc758730c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f82e)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3298)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12163b272)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee5d53a8)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be70280)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x10960b264)) (leaf 0x1aa34c62855)) (.fork (.fork (leaf 0x1ba2744d81d) (leaf 0x1528f4)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ae0e264)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13de744e6)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xba56d236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13a8c4)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf15db256)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x11018f) (leaf 0x1498e2)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11562326a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13365f4bc)) (leaf 0x1de39c638a7))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xff5f73ec)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca29a)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4781f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110619268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdf5b724c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x144681286)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc357f23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12be50278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12e82c)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1616bb296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11c63126e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14fe9828c)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd1d9c336)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1386694d0)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1318b2)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x172ede2a0)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613424)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14167b4f4)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b8c6)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf55e3258)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15deb4566)) (leaf 0x2023f470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11862926c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe6dc638a)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14c691520)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xce595242)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13666527e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16ced229c)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13583a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12781e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x146685508)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc6d8623e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfcdf225c)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x164ec2298)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb6565234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x139842)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xeddd4254)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x10e18d) (leaf 0x1546a128e)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13b66f280)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1328b4)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x1776e75cc)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xdb5af24a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142854)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x12c8a8)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15b6af292)) (leaf 0x2023f46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x116e2626c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1458da)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x121812)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x130830)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14e86c)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394568a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe05b924c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x145683504)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xc4d82302)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12de54278)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e635270)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12a824)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1478de)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x123896)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13a66d280)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2)) (leaf 0xbe16c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f44087d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10e615428)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdd5b3364)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14267d4f8)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc157b2f4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x129e4c276)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf7de825a)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15eeb656a)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac738e3)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe7dc838e)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14d693524)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x122894)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x16fed829e)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac5d8ab)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11462126a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x148689288)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc8589310)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13e84c)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfe5f525e)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x165ec4298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb8569236)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12b826)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x156ea6290)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x141852)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x109e0c264)) (leaf 0x1ba3646a895)) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163e2c48c0c8b1b1b7436d87c485571ea415582a702490f661ec839c8b17190c3e2458998120d6c60545878bf217dc19c412982521ea22c2c1a703960d2a0d4c1a9069515963ab875d0f89123e24787b48ac71ecc0f9880b03dd07ce0f987b28abf125c3d343b3861e1ee20d9c1b3035a0cd2032c06507661ed213ac62304ea18a22aec0e3056515162c086228247048c3d4440988121e92298c2910a5f0c9c185432b86561dbc3d644e58c661392294c26f04ae13fe10c821b0669123e247860f09cb18dc1a5440d881a1e92271c7ad064e1316035815686530c9c194850689870ecc1d787a5015212fe05b80b9068d12f63aa8749062512ae2b986df0d6912a62f085e50671127e13787a4891f1ed4305828d0c1d0c7618e84f4891b1ec43d2848b04ee0cd40c381d289171e9413b848980c20282243c7a504ee01940504485842e085419a448383ee07f41a34481985630ea1dbc3b7150511fe1db8a8088fb0edc53f447b876e29f223cc3b714f50d8e1b1899888e30d8c4cb446786c62652231c363132511361b1899081d303a44c5444b81d22622214c0e9130d109e0748984884703a44c1437786ee25b220fc37712d510761bb896888370ddc4b3441786ee259220ac00b12b90fa61cb890687b70e5c48243d5872e240a1e9c39712010f461c488e4871f0e3c46a43cf871e234a1c8c391118d0e661c888c486db22dc1cc836d11510f361cc88a487071e8c1c143758f3e0dd21e5c26704ad0ee6225844d0f890ede53b800114f10ec628785110a2614541a585d50bb21f1208fc11f0f510e7e39687a900921eca1c9c06100b90e3646e88df07170ec43d5437792c20d444b140e992fe2604073c0e708f21eb407440e78f52039a1b2c96f0fee25c21b1c98d06aa263a1b0c3e90f5d05464a6894b12421fcc49140ab815624da005c00b128e24dc1af800b072a0e5c4a3815111ee241c48c800b072e0e244a38151129224bc498892112462454482839f11e90d7e48587f11219054649b88ed0fce23ba005c3b702a20e5c484839511f60e4c475838f11b60d8c1b0836506ee0e2c1af800b187230dc435400b801621e21afc35f110d0e2e1c5889086ef0ddc44f436586ca22ba1b0c361117d0d8e1c688cc82a30e5c1ca8389071e0e4448e891f121a241c47b88f911de239c46a88c707720db41b188a71152228c44b815111290ee645b841f11650ede1cb8395071224cc49a892112460e6c48c890711f20e7e47288dd0fca237a1cdc9231242242c3f6890c87330e64449834d11290e661b18896872f23f41a988fe872b0e241c988e887130e541cb838906da0d8c45c88bb1166229c45488a3112e053c44a4397872223221cac38f11ad0e4e1c98391071a232a1c9c38f11b10e46460800311850e3e467834f11a10e361b0838911790d861b2836111590d961bb836511390dde1c58377111d0e2e1c5838d186e30d4434438d801621da1c5c35f11090e261b0836d11550d861b2836111350d961bb836511190dde1bb8389186a30cc4334389801621d21bbc35f11050db61b0836311310d861b2836111150d961b2836d186630c4432436d801621ca1b2c35f11010d8e1b0888906c60d946178c2d10c10d96005886e86c70d7c43e436186c20d8c6188c2f10c50d8e005887086c321fc1afc7a110f5002e3ce886c80130024410800a86bb002440f800a86b7002440e800a86b3002440d800a86af002440b800a800f0024403800a800b00143ea800686ab00143e9800686a700143e88006800700143e78006800300043e6800286a300043e58002869f00043e48002869b00043e3800286971e8c3cf87c0868f1e843ce87be86731e7c3d187bc866b1e743d087ba86671e4c00543318f1e002a184c68d00150be6345800a85ef1a2400542d78d0e002a16ac68500150b4e2cb800685a3165400342978b26001a14ac591000d0a362c7800685171634003427f8b16001a13ac589000d09a62b28002847f158c00142378abe002a108c55d00150836246800683bb122c00341cf8912001a0e5c487000d07262428006838f120c00341bb88c6000a0d4c3d5000d069e1e98006834b0f4400341a3879a001a0d0c3cb000d067e1cd8006833b0e5c003419b872a001a0ccc393000d06561c88006831b0e3c0034185871a001a0bfc38b000d05f61b1800282f70d84001415186be000a0a7c35d0005050e003835b0009042e00383590009042600383570009041e00383550009041600383530009040e003835100090406001834f000103fe001834d000103f6001834b000103e61a3800881ef0cd400440ed86660022075c33100110396146800881a306a400240cf834e0012066c1a50009030e0d18004813706840024093833e001203ec19d000901ee0cd800480f30664002407782fa000203ac0ed000901ce075800480e3033c000406f819a0002036c07d0009016e03c800480b301dc002405780ea001202ac0730009014e038800480a301bc002404f80da0012026c05b000100f602c80008063015c000402b80aa0002012c04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe3623d838d0dae29821c6c6d114dd0dbe1b78467010a25dc214436f894e26821acc35908c6109c20d897486b3129c4cf434987a619ac1c683cf07320f34369427188da1eaa07dc36f006e1e92069cb6304e22d8203fc35101f60374069406b84d6184a02ec34f00fe01ac02e433d8db61b7422b845485f71d7c3b187650aba1eb2177c5310f710ba625c813b129a252c2248443097603143d242c185d20d64160820305f50026177800905060cf41a443138f4a101c413840c861f1ee41898815061d0c2e18587b8862b0c543dc45098a121eb2282c5050f5913e627c87aa89ef13dc3d544fd89fa1eaa283c5070f59140e28187ac800f001c2b04227844e1ed22b3c0010acd16661ac873086b70d6c3ba435d800a16621a2c35d0689029605287a4880b10143d2440388061e9239ec4070f4914ce29987ae87af0d4c1eb460d8c1a1ed20c0c0010301183e30787b48b97172c3d845c98b921ec239dc35101a508a611487b4845708ac3da422f845e1ed2147c357051d08b611687b4869b0d3c02e409f813e1e92054c0a90f49028605087a48147028c3d240a7814e1e920e9c1d30f61009e1a68026824b04943d441d183a21ec239cc35905f5048609087a88237046c3d34115822a1e9a088c1110f4d045e08b87a6823304643d3415982b21eb20adc15b0f5905760ae87ac83db07b43d941db83b61ec20ecc1d90f6107560ea87b08b8317043d845c38b861ec239bc35d0f21171e2e387b083eb07d43d941eb83d61eca38ec73f0f7113d60048794883b1cdc3dc43d589ea1eaa1cec7410f710e4639e87b886e71ce43dc430d861a1ee21afc34f07390b1e004834880730b0416387c2806f00e401b87b106e61e9a042c41d010a25544ab894d129605441af808512aa252c221894c86bf1e9405f89371276249c1c8890b01162432042c71d07aa24dc1af83d5126e1cec38e8085072224a448783d30cd60e341e783990da60f3445087db11451cee1ea89370e3a1e944918927010a0e421afc921124e0d7c1c840859216021448647359672191c59d47338f5e20ec299411382261e9a046c08f011a0cd2397c7a50a760ebc204472784e6196c12c47238f5203640968128896f273c25b89d08da71b4c45a43d587aa24fa354c6a917fd1c7e3548bfc8e3b0f544a0438d871a2382335c66b11e1182e3da85750cde182a2e2c5c50f611c3e5ec8bdb05e9184e3da826f04e61ec42ba86128e1b2ba40ff8aea8dfb288428b8a228c732ce431c8b3a8df71ec40e9809b03a912ee25d813d06961bd600283468daf29741cb8a5a8dab28bc5188a21144628544028a0c8a0314043d645e984aa1fac12f41d783ae1ec22abc7a501421fa404f452f81c60aea20ac7b103b61f640eb4127824e1ea201fc7b3035e0a1401f44118c6a18c43e243f78bc6179c1edc52f0f710f46131828104bd0e6e17880f305b10e5e2ab87ae850f0a141438395878e10b21c4c7b10332067c2e0423b847618e43da41f183e21eca1bbc4a3094a0ce21b2c7ab09fa20c427c436388ca13d2074c5ed0bd20ce2055cae904162baa005c3650daa0d8c074838f12fa0ddc1ed83d100160e241ca839712ba252c4af890b073602ac486890b129a252c46e88df01220fdc3d240ab91ca23e4055890d129a104447740ab920e23d4482891b125e02ac4a143d187a2245420a815112550f6e20a815107b624bc4a2800b12bd1b5625389a486cb26e44db86d5134e0d944d446d5871e25e42258471083f129c4d1438f883e1b541ea8945071e0f6c49846d592b60f5449f893712b225343fa894a87ab0e3c496892b07360e461b68910871f0db41e8891686db0f5436a86d7071e0e44369836c8daf0e3447146d58cd623ca369c7b30da622cc1c088b08da71ea4459804b11611b46534800714d51b3e551800515491b363d98ab1038a2aca361cb6d0d062dba357c6af17a21c945e746af8f621abc5e7872717a11abe3d38bcf05ce2f42354cbfb08162fe2353cc1b06ba30721f4cc23001230921edc3d112360fa4335839511ed0f461ed86a7071a0f42353c66b11e90e3646e87ab11be0e3403287a4894f266c25387ae8d2f1ecc54b8a95032d055e0ab87ac8d1b1eac3a3868b88d613d2335c8ed079223ba332c66b0cca1f12344c40b0e660c5227dc4fb0f55190e3d2827104ce190c204428b85a20a2c35a468797660b145da46858d6e213435c46098c121ed2279c4f30f55149e5108a230a4e1eaa0afc15f0f59184641e871086230c443dc403f8f66120c1a3803f0ac517763dc875f0d461cda2e9c69b0d3a0ce224cc4990f5d102e3a987aa834310c40d08331887a0d2a17bc40b0f4908de01a87a683570bdc11b83310f8903de2e985dd069503b600280f701da06aa22ec7b50c1e213430841a188620684216445b8c161ed222bc45b08ba1f1222ac6e10dba1b6c36f834b08aa115c3e2467d97661b8c5da42bd857a1fec15b46478c8e19041a546678ff20492325c6a70d4a0ce2321c3ab0f6918b62ce85c283df07bc3d9462793aa27aa303c5810c5a20a431346058c261ed22fdc62d105618aa2ecc7a902521fec09145d597c60d645f245b98e76211c3a045b784b2204412a45a1961a2c822cbcb7906ae2dea2c7cc050b1d1656148830a8b27204c189450b8a161eb22c8c7b305e207ba2c4c589181d) (ReplayFast.packedGroup 6 0x1432102c205068d019e193831680bf019c02f48978ec622561e386228273273c09c89d086db12dc4de84ba86b32c645968b4282a30db40a883589127018c3df489188da00dc1a4488f95e622365648adc90172ecc3788bb4826b273c09a89d0856f0adc40582ba91172e545d3488993ee27fa355c6ab1105221e28381c70a01221630281a508b5220e2b585669103070c0de833490ff2a142bb8a8690fb2d8413e8b6290f728842908a2290e7143c43947f18f5a14443f8487980ca0ebc0504877929a252c06280c7068d21d6377835c90e714543e2487196622d1a02fc05f069921be542818b150d21b602387cc90d706640bf842e90d31394314486784d6095a432cbab1775218e14285e890c308ec1a3485f8f461b0c2c48731083e163c238484f8a260d2a426c25b101e095a2e2c5c51092171a169c2d30c5506a61e3862904ea06a421948478a26141a422c3ad0c290efe28983bf0a0d20ee1d1835e839f1acc0e786ba90731eb423785110a1120de10681c90a1120d621b8829086120863d887190aea207e2e1819d0b95207638c868f0fb1206e21d83bd0865205e3da85750ea2116a409c3c306bd161621e858490231eb423b83c70ed61402403c7a508760ea420447d98fa61faa321c7d90f5905260a38149023d182e3da87510c15127e24f826f0876190a2bcc08701120cd20c5c57903161ed23fdc05b00ae029a3fcc7b105be00d40e947f782b21fe40ad47f5810e022408947f388d21bc435847f188e6142238ac7150e211ab63d2802f018e028a065c7a70df61efc08a40c9819603243e14495907214ca249c49509260ce214ec6ad0f720a723f7c0df0e751fb6077873a8347068c0d384328fd71aec35c85710fd311a41a542958d720a5435947e78cae197c2c647e588d213da34ac6930d2a0ce23f1c56d0acd1f6e07984990f4d1f661dd85130fab142c41a85068fa71b7c370834a8fa30e2c3d24667872e14ca091c7a90cce048a3e7c17102ee1f0a3e6c029011203c401347cb8a7e14ec3d2808709151f260a0813f06691f1e2a585350a651f060b7853282270a6c14c8334822304443fe81128f7f04b409883468d430fac1af427d84fa19bc3da469f8d3e1a8419c47bd89221eba054c7a501521f8c05147bb8f4a03143dbc06301491e2e5c98ba88f132e4c5d2442797122d94213474f967e2d42369cb15165d1b4658a8b288d9f2bbc582438d871a2b62366cac515b119ae5628ade8bab175433546af944e28ea354ca2714811a9e23e8a108d2f27ec508461393f6285a23dc47b13d5105e20b89c68ac326b44e34531882e270225dc9ad138112e625386d316a5129e24286d11681121623c86cf165511e623c86cd162d11e61e786af160d0f3e1e786a715e10f3e1c6869715b50e36242838d079e11e454644858c262b1a1c6c485071a15845294485890214c451e448188fe12ec514447f88fa12e4509447d88fa129c4fe447d88f612044f6447b889a11fc4eb444d882e11344e14393869e004c2428392882f108c20b89ae87b317e41d1834f09aa0f0c1ec43878f160e1a230c78908c10db61b6874e86b30db449d835908fa254a211c36d084611ec49e446788ce1aa236bc6d70d511cfe233873e8f471b5c39f47a197622f023cfcbaf17811e765d88bbe8f372ebc5df4799971e2e7a3cbcb8f17391e565ae84548f272cdc5a64791966a2d323c7cb3716951e3659a8b4a8eeb2c34591477395ca2bea3b8cae715f91db620d8ad0876f291c1db476594920eda3b0ca1f14651d7650e8a328eaf287c51a475593e6281a005c00b13c51d4e00589e08e9f24ec211436d8e9e0db4489474f921e24a21f4cc1307d111c660883e88897304c60b441f9822305a042c08513950e3e04289c88017021400589cc86df0dbc4d840858e9e107c238844b010a0e3c4bd474f86de26d23a0c36f13650fa660a83e88b13301c2c446a997ee1aa239fcbf50d511c7e5f9871e8e632fc438f4467979a119a36bcbcb08cd118e5e484628d872f1c2314457978a115a22acb6b08a910a65b484288b2f2d9c2cb86c316e5165e2cb8b7e8da72cf4368cb270d9f2c4c366cb030d5f2bb4353cad70d2f184c561441b9526106a203ca91080d0f4e54783d28cd72a2c1e7461388f2184c3358a890d2e2a62335c6cf154d184e3668ab4876f29641db43cd94ae0f321ccca5507311756528838c88f3158423c85d5149e1b5c52f45d58da229b22b0ca390a63289425dca0f097327e4253c9e90903274c23fc9bf089b105c4d5442392a20d6220bc47d08fe11342118973129e105a23fc4a7133911f649c847b921e24921a4c8a3069111b6450834887d311b41f486a718410fa61f48c2888db120423686a7183d11b61f48c2688cf119c5f086af17ad119e2ea8bea88c7118c5ef86af17a9118e2ea8be888af115c5ee86af17a5115e2ea8be688ab11543618b7688ab165c5c1442988521b0c5ba44298b2e2e02213c4270d862dc2213c59716f9106e20d84270d2e2a82213c6cf155d106e3668abc880f101c20d8697153d106e3678aac880f1b3455d43d387a6101c34b8a9c880f1b3c55543d38d9a2ae21e7c3cf07a61a5c54d43d38d9e2aa21e7c6cd156d0ede1db83cf0dae299a1e7c6d114e90f3623f83cd0dae29921e6c6d114e50e6623e83990dae298a1ccc6d114e1))) (q (ReplayFast.packedGroup 6 0x282a3cbc7470d65176e5748aeb0e1a176c3d8445588aa1e621e9c4550f2d0e661cc83d2871f0e3c4ee47e5810a277a3ccc8cb0f311dbe4658b9a8973150c59f8b568837109c437834908da12e2203c40710de106c5694597880e2b3a2a3c4071599150e2cb88cc88532d6c214432f8ede0cbc3d642f585ea1eca0b7c5430f56151c0b787a48a871e9c2a187aa8f8f041448a4695802a245a2bec57d0d291aae08089028d3f040434f45eb8bd6246a346c66d0d19132e08089128103178c265404581020112350c7e50f5517d62ce86aa8a5f1f1c3d74393899e0e9c3504293864e14ba006c00d072506fe0df8292835b0a640d6413d8bea04f2477cbb3176a1a1c477460f8c1e1ed22e2c5c50f61125624a87ae8743133c1da83a10d4115863a085608f6f1edc3d248ab899222aa281c5030f59247e2d385a506710e763af839c8e9315d438c85c287231d241c8491d8ec60e4248dc78311bd1a361d785750ea218522a0c7ab075e15043464293852619ca48ccb590851245e0898672922b1f4c23486b4922703fc2f085811205132e3a484cb0aed22ae1d3821486c30a14130408b81160d843d240d381a61e5a104c20704121f0a1c0c44d08f6189c09a89ba8483090431c87b48097012c1c087a88f172e443c58bbd0e7e1624455858f0e62118c5db8bb90cfa2e8c3c449119686243e4668b550b2d24262c68684920f1b9c5da47f78fee1eb2120cb3904822cea482c021003e21dc22187a4917b2e445ca8bad0f421e8c2c488ab0b1e1cc445e86c284132ba41048aea8d2b1a542b485669207174c480c56f0acd081e5758ae9040e1eca104c2090f651d3e3a7842691ff16941bb48fd8cba1952419c507106614121f1c3e30746132410a40a5814a1e9247dc46b0e361aca0e2c1c50f6523e63d68a0b0dfa23de50a8a2a91431e9449188a091eb0acc04982ba91e71eb41698887035123c62f885f5067108562fa83c506bd06b610a8187035a19ca36aca310daa282c50a48ef85961f0a476ca210a42288a404c7b103ae20240ea48eb968e2eec5ac8bab085223a64658b988e4314f4390873691cf202411540e181c20ada1fac3f507e60ce2472c2710d61238e26c85778ec61d0a0c5c18b0aee1ec2280c54f0a01164602485908fa314ec1d7840480cb01943e848e19146000c1a348df89a21d243a1482f8d6a20bc35d43d58e920f5246ec5810acd236e3a387428b0716042c147df8f5204943ef81268fc7166c3f145838b060aca46cc175023d235e348875f0e85235634888d48a7f14e429f811491ab1d7c2c38742903f12743d443ed8f6200d417181d2852f172c40f8297069504f61f6881280ab028402a80a28277273c4e8813b027a0d1a198c43b0661234e3d8818903b502ee05d80bd0f85012e02587b2832f065c3d948a182a2108c450893690bf1ea406d812d02491a7e34f87e2904f19a433a87c48f2b1ed4413860c86e30dc45d687a1117a217a1b7c46d137a1ea43d389a9026a0dbc4e289d88e1f0dc442f46d786e21b5a069c0d30f29109e38780d3084d115e1b884568b2f034c2cb474188da1d022eac86f0ba90f4e43783d2890311b41a484811481101e43784068edb21bc3b6438f88da0e3a468c46d06dd105e1a4846d082d0216236808488f30d24437846d08f22ca21c6c34908da21bc1c646a788da0d24353447f88da0d2423f4485869221bc2368484879f0d24236886f079e2c12298c34908da14c2467c34908da120451d447b88da0d2423d444d88da0d24226442388da0d24211415188da0d240a8447d88da0d2423e8a168eab002c3aa47a386e21e8a233c37108cd1cfe1b8873e88c70dc423146c386e21b0a3ccc70f0f311e5e38787968853034c214445581a62d7c22a48cd8e1e2e2a465c70f171923261f083e50671231e070873a918b12743d748c381c60572460c6d513ea27fa424c7130e2e1f12290c5250a420d2a053c8b7051e1f0a052c0a70fae0292307c60d1092183a032c0650f5506d60da81b9066922fe3dc84d90ec61072291c7ab075a148c2794443929a110c4a548bd97762ef433e8ba3174d22ee5d988a3176922e61a4846d089a189c23d84b7137922de0fc81fb0f8522d6241819103e922ce071812691632b543d98af715f222be3868add157e2b22454caf315ea1c3455f86cc90831624398858f1155140e28188410a0122461a087b90f021eba43fc7190e211d4e2b786b2801711b43a9887f137621f4454800a90ff0e3c005487d826a269a387cb85053a2e1a236c96f04e225c21b8c70f0f650d261b8834901f611b21b8c7a710fa0d2444887a506e211b243ec7b108da00ec1a4486f90de21fc3d840d396c62d8445680d310fa1ec2456c2790f4922ae60c83e891530dbc04248a787da0f041af42eb85d60b62452c4b71351228e37886ef069522864a680bf1295227e1358260877f0efc3d64045808a00a244ec77f0d321d0a014c029004d0b4e2198185085909fe13f82d2908f1ec41a587eb0ae20b442e5438b87160ebc1164825904a1cf21ddc7ad0776211a44dc43f08821f12413c8270c091f9627c882509f519de17682d889f71eac28887e489f31eac288846909f5072e1ea81cb09f119ce0c9818084f319cc33b82790f6119ce33987b4913300b4013444781a209041a34445888e11143e24317878e) (q (ReplayFast.packedGroup 6 0x2b744cb49ad8ba6264a4d5ca43079926965d982cd1769268e263853b0a6526863b788bc92db1ec401a896c933f27644b248d383ee234a4cec9191686266e474890f117926661d384c8932f2bcc4b4409d813a02d24cac355124d0ee61dc87d2914f12ec31345c3806e00d42e144c98992229a4c9c83f0e21264641f887e92e71e4c5a380d3123225ca4c1caf70f1a258c0698b1d0f362cc44c1498f8c4e28024c6c6270d2d175e5748aeb0bb6175c3e2471f88ae163e38f858e93172b2c56e498995e6261e4b48b18915322a44b449858aea20424c1c8eb0e1d26063a2874292ff28fc1cc497d92321e6c4748bab17761b0c42047dd8fba1ec243fc68f10fd25ee447896892f322dc3eec1db0fba07624b9c79b11d22196432870e91cb2ecc4728bb48c1705ac08a43878aea1c644b94379870e0de20d2c65b0b3e1952035c26f0e321d44305806b074e21540d2497786720e4e1e183928d9f15d438c87510d650e361c683cf0d9e25d63868abe91bf1a8c3c0875f11bd25ce23486bc92e31b34367456b8ad623724b7c6370c1d25b63d8826f03a51a2e2b986bc8a2f1eac3a8868a86d3288428b8a2286270da421e83128a3b14743e244d78aea18221d2c4d70749257e3ac87c492b3125c3d749558332102249cc3af06c71d441b1488f95aa1ecc3d88ac10e1a223a1d2c3c50749205e1d78816926b19b42ba85c29217145c1a348cd8bc624d2454cad50f662b2c56e88a889eb1a0427a4799972a2eec5d38799108121be2c686b8905315cc4aa47e58ade116a3c5c829086d1cc648f867f0ca9150e1c686ce894f0f1c3b588cc88db1cc42c7437192be1dbc49c8370870325644858380884f257c3c542138426256448585428837084c485895908350d26109890b12b21f94213886f069211b42538b50917b257c45e496b92be0dc245cc959121622e2387c95f0e1d1b3e10986ce8903242c4ac84808eeb084c3ba45a18426168220bc90b082d11e6109890b12b21f9423c438d921625641c646a792162564353447f9216256423f44858426256448587e5090914c64858530919f242c4ac88ce88f7242c4ac847a889b242c226415192160542313c9590c4d11f64ac890b08f91d564ac87548017256400589f3141116264af85888b1f257c2c7496984262c224b3c95913e125964ac89ee92c7084c58548178cda205a016c7b10a761cbc0168312862b1ee418a8803061925861ee8331081d213e288884e805b00ec13c81d2804f00b40134255811a09523fcc7b104de1fe21e7c9590426242c56a83ce9083257c39f884091cb0b341a988a290b709c435a885b11c920361a980f68f2f0b3415a46a988ca1e5a0e8c6a90731035e40681d080eb01d41a340d581ae035439d495f98020cbc601421395fe084c57f85e71601084e3da821316011b5650d86d48b2316443d9495d872e14ca4adc4091046103228bc51702d21eb21c4c7b10712067c42885c88943128407a87a892b3279448b89e691831eb45068a1911812026137894685cf0b9c4aa4033806607f4404495791d22eaa4aac6df0d7503ee35785d4807703ec01d87a692a71b443a7495194420594511494f8f4a018c13b80a492930a140418258928f0a14041825c921b0ce44788566843b087412a48a1921624dc221844c8847242c21188a09217242c045890c9277280450a893a922f245c3d7494584f210224a1c54715c125063da866d075e182249fc26b0106096a42ac59d0b460ce2408c7190d7518be26684cf067118663da860910aa1832211c4430845185e1e3862e84db139430b861905a509963d68559102102e6132826c805f1e9405c802e8e671ebc29d873292570e645158a3e80e701cc1a3422f875a0d2a02cc22700b208ba2a1c7e50a8611b44378349094e2d5a1ccc7e50731106e3f2841a8bab1f942ea43cd8fca0f323b2c7e50ec90ede3f283b6871b1f941c643cf8fca0f3a392c3df0cc2195226ac72512561ec2047c1ff03a9010e032835f09aa1eaa013c08f0086009a449c22f04560624449434586320c6c48140a986360d12017c7a5005e02a2444c84b052a08341a545778be615da0a9c153029a047a01ec03d009a055a15fc0e3057d180e2f9841c8bff28bc36a86fd111106960d286030bfe0a5a166c2cd059e0d1a49ec5210f5513064e784c113a121ee43d87aa927728b44fa869692732e445ca48e1859e2382170c2e10e4a1ec2055cae915d602ac10249358e8a235a499c0050695238616688e08f2b1ed4319879492632ba407b8aea925f1ecc179804903d524b6179855c92570b9c38d87a68fcb29340b78a4a810b1f9404288011389021604289dc9003273c4e889bd100226ea494c20f10cd216635888590d65249e224844f069524961e382d280fb01e403e822c8b2b0344061822c89131e9419a85790911063e0c7818089a7131c26884d30f5a1ee4193820f067e16522aec3270ab9246e3d28277006a155a425c6b510961ae248bc4d30f5524561f583ef0671244e3d98049050a07aa481c133025e1f0a1d2c3a506bd233631188530c49194632881c504ad232e4d485610f4e27644ed8135137612ea402c1af100918f631c8b428b1718f42c5439f873e047a3cac5730f2909b613687c2900b099c12f4799976e118a3b0c74b06b51d5e3b087571442288c50c8a0d100a) (ReplayFast.packedGroup 6 0x1e9c25b87a90272030a531c1310082048a213cb97084d296e33f832b064e1eb41e38a5a94c31a0c142881a94bf065c159478990aa1a5419c446397462e5c5d38bbd0e7e107c23684630f122ee2434c88710d1278e43985d10761082e19383b2840b082c10241ef8952278a03dc1ef00f607aa257c397095d095627f825494bb19fc52d42c784de13fc51a417982f20b1a52dc2d3035129663df812a906f0834285883694af15e412b47f98d261fe2228c94d08a2252a48ec54b082120b621a882d085d13663dc84d9123904de1408562818704dc1a34079818601e2262c1750989295602081ee85970b2c16287c280f301e415a43918f7213441c8432d8af20972004c32d02ee0022529c683050a23ca466c57904de0982455c4d111990fce1f988aa92ef12a44bb44af81ce12bc08f4a5186da293e43e899e817b02f41474907920e2eca431c1c110c529363c2891f0ca9068e16981a31145290619f8077054229021dcc6db0dba0ee2525c04b009210b210fc223043e0c32524c7ad064e038c0ab4a47864e0afa461c7ad064e230a522c2df07350db62b0899f06da25921cac54f0729026e03c809b03d90956142825494871a644714a418af214a2514c9f513fe28a43d54a3f86821e043dc4a2b94560f323e8c4d50d1e264a23ac42312ba248a1f2c7ad0ed611d20b9c7a507ca1f4205dc3dd0f8d028e01a826f014502d605d87c302e602d23eac7d50f5925064298940947b2bdc3ba4a07965a281a4e0c0fb0dfa1eaa4d7c7ab0d4e1bf407d45bf8b7e1c421a9c0ab06a624c230cc5730c3123e64ff88f88c530f1c31446738f662b5438689ae889706f433943e988960fa20d2c78507e206924b7c91709a20c2a0e5c1cb0f5522163d6854d098e11ba1e0c3c108590e663a8888483a307444e08398910b0eb44b74297910a0a5c3024a3b968610a251cc537081128d6041836094671d643b04a318b2e2b824e1cb45085121164e1893080bb050402e41cb875e14ec0e548398da212e2054c16d015111be3d6846f0a2220e2415c63710890b5616a842c8a1720ac285408d811a0d82514c6131275155e27c84fb02de01942ab47f98ade2372238c7b1036e1fe220fc41f08e11abe35789b2940f2d1c5a18919140d20e6285882b1071289e47c897e944b2534493894a8fa31e9433683670fa10ab615682a70615287e40c830c92731eac266853b127128763e6852884430c6c1104a1782a212ea509caf712cd284659286d0941f13fc1ed49fb972e2e9c5de86c308ce107c4fd847083cb1ec40d787d704ce0792064c94d0192252a1b1c7ab099a0d8a504c42908a9281e487837093fb2e5c5d38bbd0d86119c22583e913f7163c22b8bb90f132e443c44225957e276a110c7a50442089418c80bb014927865998b4693bf1da427a49db8cd625a456a86cc93971eb4013833507c305041f044e38c6e18aa1f0c7ad02ea138a1d2c3e1074927265d988e11769258e3b1889c912706b424583348ecb1dbc45e41e583ca1f72339c2190ce515f63da82771125040607f81010af9101e3b28406876f0edc203476d8eca1db22c4c3b70ed9112e2c4844a883f162420f477592c61dd24d1c963163d259e4b18b1c871f0e3c4b34085810a259a1e6ca45079925964ed89649333268c3d747c793921eba189c3130f4900ce01987b08d5704243e3469581fe1aaa008c0110d291a7e07f869e92bb277c3d745ed8bda26624adc9cb0f5d205e40b87b48beb256c3d24389811625720ccc199071117be2f785f48707012c1c1499b9232266a4e9c9d3118d17564f085d493c7192c4f1493f841e24fa23ac4750371242e4a6894b121621da4fcc20f04d62132280c54f139506e63d683c70a01009e0dc802686c70d8c3d549f3827e05040da49f18a9e0b4a4f7c0f101de0cd2467c8cf0ba926765a38b2d133920260d7826f101220544a444cb89960dda013c0f1004d25f60698b4712f927b633d887293d728dc4bf49e982ae014c0ae49d99456074213fc27f0695275610789d49277276449d49e7921e21465a18481964a2cb223bc4e50fa611dc1a543cb841e0f2a1ccc48107311f463e887a48b931c642ba86b28b83172442885c093cb2c6c5928b2c8f172c9459841a58cfe06921ebc3bd07ad149e198878b034114765108a230a4e1472432c79b10c9278e42a856b06711a36272868c8c4f189c30949e193ea233a3ebc20f10091cc632e83df0e6111de2bf857306b904663d6876b078e156423b8502822f04643eb811686df0dbc4b248cb919625924b4caf512d126b638c84a3094a21544d649df87ba153c4d149dd8f7e045a4ecc9c11455275e3d489bd026a0f3a4eac26704b9261e48c890f08aa0dc244cc1b511310d665a38add12322bcc22a835906e1223e4478986932b25344a5899510ed274e13886b8939b152c4e5488389460ddc42a8882939720fc29949c9907e268a4e3c6430fe20d2a4e1c3550155270637e8a0c8d5f1abc2ea49bf8ea2046a485c005124d046e08d82710d6505965108a2302ca242a4dcc7e90d090d664b48359121d05a65108a2311da05a40b286f4936f2884511816902ca120a018c0310141182e097860a936b1dbc5d546af931a1aba4d9cac10f621ecc56a870d12e125564aa840493631ea44de813508fd229e4d487a70f5226f409a88a6935f)))) (q (q (ReplayFast.packedGroup 6 0x29ca1b6c4230e820db41ce89a7082e035443b40538e32014a45fc1c1151d1d1632e840f875e103a3a1c78d166222fa1d4c3310751055e2f684a3123d03662cf887e81af10c421a83c902ad01ce06c812d0251014e21684d501ae1ec2012c7ad01c600944618a4900a601ca20ec41d0e8a1d0a18ec31d0f7122c656a859715c21dc445885a112ce2cc43c980d30f362d1c48c88e917562eec3618467083e163c22b8bb7174e2e544878b43152a2cb2417c85b105e1aec26a8110875314ec1d44aa18f66064c497415581ce05540dc4a5d95421ea20d3c3c70a9e069a521c54f078e297213ac781148507d61e3867f04e9069e47c867f034e07d2443c7ad0a9e0f1c4434aa185e6047a06bc0d703a52a7e25288f0953b24f427943178a9e0c5a54dc7b9064e164a507ca0f0f71295620589d2926b0d9c49a43d78f66120c1798a5511690eae1d583d6926b24d43d84a8f838a06bc54741d983ee07620e9c4d5085a074a54cc4410cf610ca35bc6bb10621ada54acac915291d9e4fa81d08aab06243ee44f58ece155439584f48e9710ec21e889b0e9620721b9c3730f712a5e3e2874b0fb10e7e17a839e952b19cc58c46f58c7e2cea0f9c7b3035e07ca20ac951121510164a886f511d90ea61d485f484f30e8c20241db8bf2204a0ebc0c500c6027a01dc1db04f21ec40eb803b082a1cf2549c3a302790f5e21d863707ad2a461b38748951f26443d84a8d893a1ea438e84970f4d0bae14882ea95172c9431c8b2d168e2d0c544c919121e2a1e22a8764846f125c3d740a18f4a05bc29c823701412a164fa87ab142a184c5068a8388ea229a3f0c3690fc1299e5d5879d14cd07660c481d8950329e458c8845132d180e3dc82bb065e180a53bc2cd10211f8637e88ed0f5a000c4a883468d4b140c3d7456b8d4a15aa094c7a9024e1f840944a71892e1eba47cc3c70cfe153c1f884328e6b096434184a68dd31eac4fa88f88c93245c26883da86e71a641b9435b8ea2145432486e906b5036e39a80030c3d01ce03980db068d0bae16f82ea94c70cbc3b1859285d706c4175468d89521a321b9c74706e522ce13588b2948b0a8427f4a398d7e2e8a41ec4a105ea20f44194a1f841e0cfc18a4a1188d61c6c14a474588161d14033820f0f6905661e483c702b122d645a83469087125c38e87a68e1f2c64599879301a61e6c53b870e80a301443fb431d8ebe0c74421841c93bf243c4c0ca111689258e3dc8a1f062124062f186991301237e268853b0ccd22e61078a6491671e9425f8a6d068d22561d185f490db1ea417688b290471ec441185ca8bbb1ee42c385dc8fff03cc33b438191720e043d3473182160424512438f871e273c04288d11352269c3ff89d086eb1ec401d83748cdf09bc337406b80d61ed2016c02d0f491a8647f889483a307443d542c7835e0b1a2abc6a10aad11f62ef873088f711ec23e485788f629c241bc5f312c514060458500870f1d441c3443f887e1e9207ec0fd06ed20ce53187a888f31a4c23c47d1839220da051c0a30f491c760d88a4484f70b7c3e840a984f602a21ccc3990f69191624e87ae8ad717842b545e58bc6237a2dcc29b027e231a2c9c7b90b260c2a1b9c7b90e3a215c1b9450b90661eb210bc5b90f71017610b805c8a131eb428585088387070c436455b8ab6277a225c29908950e962f283a4872717941c9461f8c3e2ce21cec64510b90db61b688ca863b0e743dc40c3894a1eac1bb862f07460c7200ec01d0032030a44ac4a506ee128c074890082af0e5c2a78156887f10fc51c47158e521c52344c3f10ccd044608887a686570cac34448618ed62252270c3550e6907ce24181f283eb0b4c1a54073824e009403941f38f6607cc3f081f489bf138426f85f4844f062c113461f96760904430461b8c36187c21a4a1b81e61e9a3dbc0df066902de05b87b692fb1ed41358061044d208e41185c6834b177c0d240bb81761eba45fc0d117222ce44be47fd832e0ad2012c127004a047a257c4af02431ff409044098a761cf4204836b07521f4a21cc26b128d10b638d87190f4e00d43d840bf885a02fc21c485d9436232a26cc7b90f0617cc26c885d117d0176030805c94ff044c53ec191125929ee3d68873098e1f5253ccb330f26034c3cd87a307d211b43618a7797762eac474891914eb12045a4431588161d1c18a4a738e321842399c7af07ba1cca322c99f096e232a31fc63f0c8a1f12070c32701c1109e5d1876f1756109a3a7c32b0ec60c2a23cc56d11b90d2623c874f0692063e31c8b108307060c0c74a7188fa25fa46dc4d111b50f561ea87aa94df1ea43df834701b61f7a114c057045129b603180a494d701840524a6980c20cd2528c74713c717cc46b48e78f5e14d42a485328b9f049407381230a071eb42a785028417082c3dc43b193c6173c1d842298f6a01b4473822894371d043d489bd138a294249dc9ff1182286c2ff422980da015c114425b8d0619fc12d40cb8f4e1e943d8803500aa032a23ec4230e8227144cf8a0108fa24ec3d5460b8c161e9a533cbbb0c531b0c3144a6584d628d21afc4cf06bd22b647a87be8c1f0194030860e8cdf19bc135829683a311fc0e84841941a233a08bc1170f4d18a639f884108da28fc20f427384e622b209dc49701ea1e9a09cc67f0c51030e4e789d10276) (q (ReplayFast.packedGroup 6 0x1eca559c40b0e8e0c42558c321064a22da345c34b0fa61a2a557c90f01b62d0a552c937088614c2550c99f10fa29aa32ac6570ca92a0e07d84e3931a21f434b43bd877a138a306c7b50ea2183250cc67f149512562a78494817b184c46040398072033c05e49a197222c4450989710f1e26040698b3314ea243c48c89a08c072854515404d81c60a4c3014031809a00c21dbc3b70f0a2862535c151133e25944008a1694332864535880115061ee43d98809126e2a8453589bd092226a2550c151133d29ae54187b90f66202449b87ff138a29ac50c899f12ca04d44d38a16943328dc50c89f50ea929ae50c8a3715061ee43d98809126e299c4fa875494cf1ffc4e28965096e28b64d48a1694332a0c3dc87b3101224dc3ff89f5010925063da88178aea1d444a08816940b1d04453ca1b12451d563aa88a69407002c309875706d22ac2500c00b0c261d5c4608ab0882f1ffc20b496795f2259a4d1caf913451dd657c87748b2f2bdc4d144018b2e10024bfc59715c5151e2a38400879b28b41e64767945a25fa1c7c38f140502160428a028c270214502400b810a002a1c0c3810c251a5e1c086968ac30e045004423884615823a0c4230e8105460a88560881310243d2406b84d601aa2b4c5690671024e04987ac804b00943d4447b88f61d9a45ac8b50f6527de00a8a6a8807100c3d247538ea61ee20e8c47b03a124f62cf8aa489af135c3da48d38382299a465c1af1541074e38c81d2873f1cb41cf40a18a76028242ec8d30f6102de05b87a48e431d34390462d892e1eba218c62d0f6102c60258397016210c217bc2f70f4913d63be84f48ad716742b540fd81fe03f23e8c7d10f591fe62f087f88c67041449e45fb8cfe23c432a43b793ee248c21183b710ba1ef446543b793ee248c2118741010a281451b8a19076e26ac4fa893a8b3718cc2bd85fa88f3166c2f8847893ef27dc51b895d155e02141c788d1137a12444d44aaf94322aca4fbc237093a0dba2ffc7bf024511d651b89bd071e1eb450589f708ea0edc42e85fe95071ebc24b8ab50f5e1e04260c9bd071e0dbc50c8a37076e26ac5578a8309812ad624e87ae914f1d5c4534ab3876e2abc4d54ab193560eda453c8a7076d17fe2ff89aa955f281446047ff82a21d02260ca0514021b52202c2910ffd0da63d68a0b0dfa1baa00ec369003a13042024a19801628143ab45ff940a28642ff4aad850e0962555c7af1437153c05d49f794161eb4005875d0eae1bf44fb8a029083125c50d43d58f560ebc1ea447f88fe2102229c94d08a6252a4eac1c1129112be3d4839701ce12ba4e0c1af13a921064e0884095530c0c1838256954f128c19c4aa5838a10e43d945c18b821ec2551c6d30c7927c625287ae8c0f24544f841218f520bcc0718a9f02ea012409044d78ea2135a2f1c5e10c0d118e0c5857508e1085e3dc85e30ec6085a213c76f17462eac2138a3f08c51a4e3a886928c470f1c33f8622882b03ec467887b0829260658886d3130129ae3d2857914d51a961e386a488071ec41b581990805190e3d684c70a9e190a4b4c1cf052d1b364b48ad50d992a861378a3491632c9458788b0953f1ea402482f311b1191e0c9892c8c2f1dac30b45998db61662223c6470006111a4b5c74712c520962b6833884732e445ca88bd147e25aa119c2390466240a16cc1b7067e0b6217bc82505ed1d7e197875f0b2524f60a1893c87231ee42f1839094e7048408f497595aa1ecc200877312ea151a533c1c5035e29cc3d8472591522c6217ec8e914cd056e3c2867f0b3e1c942518a9e80b3016402b82fd02b5015e036805704591d263a487b0945f09bc0d7894893d71ecc1428aa0921b12743d744b78f5226ec25b8a28914f24ec4d5462d8e3215b4316477184e621323a9c7c907b51bd61a8885480e701cc3d446e98b022432270c4e10c3d024e3d482930aba024c01246918dea2ce22acc69111b510063b88ad515c10116022893702a2232c3a988a7093a1eba0a2c9f5127502761d281ee808b0114491842311961d4c453849d0f5d01163d9809d06de1d4c4538423124201143d78a2f0f521e9c0a2809d06de1d4c4538423124201143d7854f07ba1ea448b895b080215643d38001038627aa2acc13d06ed05160e186e909fe0054000848d0f6a0e941bb409d808a156405d87aa808b1ebc55280450f5e0f743d5853b122e154c4ad40458f5a1e9c1b788a70f66245c09f87ab0f52108c49080f5146e25fc4fa89ff028a05d43d78aa3009201143748001013a2a4c1bb409d89fe020c142809d128d2a963a9849d06dd12ee21184ba8167038c52e402984de020c2948259016600a2551c13f0282220254ac917068214ca547c33706761f0a517c00f002e1ba24c1c32905650556197815491b31ea407188d88bb3151c3b98ae10b42260a1f2c3e511e102be05785d8873b1e141ce46df8ae21b7c35b49eb8dd21ebc24e836e8dd31ba44f548fd8bbe23f2374c7c90dd128a64e2899e878324541e08338836b06d447bc26f14ad052e51b89aa828b052c0a28a0d144223da3a9ca29146e25fa246c881087103c6030834c81971e9c06580ef01e21232349c6930ea518163da85df0c0914663d7854f12b50836234820d0a3e146442486b88ad315ec2b4890c8dd7286451746e58dca1bac3e2439d8b3e) (ReplayFast.packedGroup 6 0x2cc45a3891906e2243c5a18b2d163225ec4958a1513fe29ac24b89a884871ffc02587b3164a06bc3868ad5066a226404482430b6a2a1c2b18aa103fa23942ec42ad93d22962154c4970f4d07fe084803f099e13340ff87b10f66083c0d7803f09a214ec25987ad0e8a0c9c133896306320c6c084822305e6038c02587d702c207843ee811e83ff1e1423e41438ece295a08fc4970f4d042625987ad007e13443da87b10096016c3d982f30a761d14107896306320c6c0718497093a1e9c08f812302ee05c409b831080b7125c07a87a6807f14ec259895a805b22ec55085d8804f0f740848669099e009c2b58376804f1ec433484cf055a04241d784b30a76012c3d982f3035e124c347803f05360aa40f881eb14c2009c2da87f51439009e3d881ff09ea1d442678493035e14ec23b87d302861aac23486850316135438b8713005a226c28f8026807f19a448b84c70212133c24984f50f6606bc3d685e5075e12cc29d804b0c922a6c1fb821b043227bc01f837b0b6a18bc3e685810d2a283c46382710df21a4a01fc7510f2a245c011868f0f5a038c19383af004e136c290815915320834247834b0ce2148c28d884910dd009e3a883af07561fa427940238f5a038c1938175002a008c02d89cb004e27a401f811313de0352334c4b30a76256a156c10909461e1415684cf08f90ab6259853b12b504261ee810909661eb4263853b12b504261ee87b5041e19a4268891712c6102c324829b0532134c26784cd09661af4156885513221ecc395873d02110ab619384d10f6a083c48b896306320c6c32482a9098e0ab4071804b0f6205863d981af100a0f440f8828303ee07ec0fe88b70f9e05744f48161068d1af6107866909a2245c4b1831906360ab426784cd01c6012c1ea8497093a1ec43d38a7301ea05dc0b88123062204de3d981af116e04da334c3dd096614ec4ad45718ae21af2073c04b01ce12c409244dd8c4e1652204c6cd1631017602e848c87531eb43b587f082131a3c38c86df02120cc429d83a90812137c2fa87d90cea19a442584dd031a2af231fc63f0ec103fe3c0837701fe209a1b9c78106e5042e08583a887ab1a3c0bd83d48213041408487d892db28344b649458ac221f44c744938f4e1c6c235869309251ef63ff80bd079a04d43d389a70ac21ef220cc6830832097c2f489448bb302f450089ab0bb12b0e0c586b6957b001c2c64745922e256a188c34512060c8418843758e1e03ea074c65d095a05ec1f384b30a76128c24b80e906ea1d144ad84cf083229321bac17f06e92946268878314a12abe1e686fd14550f364c783cc92bf1ee4148833f141d0cce199895e803b285400e4aa980be120a103cb25025a04c430f812f162204d45188a1316622d1c1038add159603ec4fa898c8bbb128c2ee4895829e12a21cdc1c107350cf64cb89a28423084419e482585020d12113c6b70816089a39ec57913f1102634787190a761cf444a8409029e1adc2518824925f19842cf85fa855f0abc4974837850a2702103cb2516621e4c5c883d3174624644748bab0f422c9455c862916322eec4cb820711dd0f365068a150e1e0f32144c747106d05e6191828902f112ce2a78aa90966012c1cb87ad0f6626ea554c9590f4d2a8e51888ae803b24ac00e8594939f2b243cb496d931e273a249c4930f4d16d60c285b4904f1d1c46a433d8db61b7419e88270e4107be1c981ee805b25b401649bb81c60bcc53948eb8e1e27623cbc97f0f2d20063cd88ea8f7b283450a87ad14560f3400e870f93ea2632207cb110e1d0de60c2817f081d0dd61c1837906e916fe2a789e88b6b05fc20642b18b6a16fa157c2af056229ca2a0c4d113ea27fc39987a9137a0dbc09a8541133e248c3a089c48e671ccc49187bd1352108a0a8c7ff02a227144d487bd13790ba640089bb0f5224dc3d28921088614c41744a878f4a2484221841694132c9431c8b2d168e2d0c5044839964a18e441c4a67955e2e524b3c9f5071922be50988af12cd23ae4758628939f28542ca47c386460c7c3e149cd8ce6089217ec6d312d62d2421483d305f9261e5a48b43097210a4543494996362a2a262ca370f521e9c09a836f131e2a142ca405b898a1eb2028c05b00a1225629d8894903f1ecc0f682f3103d103e29d840e927f0a14041893f12920874139845c87ab0ce447885810fc501fe3d584d107a9003e00787c900fd0ea61d487a492cb2b2c33545c782fe171a0dbc1b704de25924b5caa31301206615a88190571259619f8a5683b307643d849258cfe0fc4285c54f1249141624b81c30f4d12be205896a8047008401187b3035e0a141eb41a187ba068224cc5070a1612bc28242e9931e27444e7893705d2126216cc2df05b124c649887b10e1a1eca055c0ab0f65236636087748a6f0f7429b89cc914b1fd455444b7884612dc4d448019376299a3cbc9670d832b5456e463d8da62d2431e89868933263c4528560802f124424c88d8802b1ecc00b8015110227aa068c6c10f2d00e606880388847108c4cf8965100212ea55dc49d0f5d26fe0b7853f09aa26fa55ccb9116621e4c0698ba3165a29d453c891917662ed44058765059e2aba539ca730f511d9e0d787b28b2b27d43d5892b0ece1bf4506898c80fb165403e82b4956f1ea408f812302ee08cc3df4ab5835e))) (q (ReplayFast.packedGroup 6 0xc9c0e18a0f0f5a1e0445582b7125a228c0cb85ef04c5042e05787ad064e0a7434c830b026e090c1fb83990d3a1a6c34785750f4a042c3d98219043627bc3a887ad01c60c9c0e182b709fe1cec42d88a304c70dec4bb4243823e02bc3d287b30f5a0c9c3da813704d6083c071804b05e6070c0ff829105320a6c3fa81130e7a0d3c030805f073a128c1ea80f50401082645187ea840301f42ff41ff8946083c3d6806706320c6c19385930f0225bc0e182f3026e12bc13580e30e32012c0ff820f0f5a019c18c831b064e164c3c0896f03860bcc09b84af0e32167c2f989e3113a013453e86470aba065c34f83f502f20d3c1bb41ff909a022c043817b11aa161c15d8a7d0c8e236c0bcc7ad01c627bc19a89d3055a1b9c16287cf0cce0d5c29a853d0ac904de14e86990b25036e56487730b42250c457878d16620d62040c7810d32020205ac6650e9102be05a80db015d042e24b87a681b71a6c1c98376816b02bc592810b016a125c3d340b5826a2b543d989230e821ed44fa80850dfa0a7454d8a0b0dd6002c3ae859306460c7c107896314c62c443478ba30d3a1a6c5f78b91098e1e942a783c701e2245444383bb065212c449889bd138a267c4ff8a151456101c4ba85a1016a248c3a080850dfa1bac005875d026a12c44de89c5133e27fc50a8a2b080e25d42d087b305e62b5418d868f00961e1424b813b1352039c42f84bb025e0d1406d898d026e1e344ec8abf139e2b245988add132e2c643848bc302c225c451b80fa816b2d3c05a89f9178614040418a370a7214f451389a9146212ec509898d01f622a458c840f15722ecc5da89070efa27b40d14161965a2e8c36882fd130e2ecc5da880b059e036a057c7a5015e1d4438c8575039e1724138846511f61e9c3d981c302c2086c10c84ff022627bc3f741618f660e4c0d285750ea21c6442a817b01ea0ddc25480010cde21343fa87ef0af1054e137806b112a1d22078c3c707b61d3c28140b585e60a4417780f303820e6c185874f0d4a17a416e831f0646039c1408902815f02bc3c287a50f6a02d404189f90f6502d63d2810b0f6a131c10784af023e02bc05a8bc3078e153c3c28b4f0ef21df409a89230e82002c4fa80850eae2c445f78b910e3224dc3d989f901161fd42808a370616298c54d85390652221c28183bb14160da44d484e7096226ac211884b052a22244de840712ea27fc3628a2505a6233c2d08a27174619ec56588a910e61e5c483840e816b0f1c3c2820f12c60bb414882ef01e60c2c53183230a061ecc07381c107a20d12057c7b305e6058426387a502161ed4107811f12c60c6418d826b0e32012c2a780f1010605e449e8421050a184409d87c110be00bc05b8347032207b41018201016a0d1405740f1878e153c26387a50f6a083c257811f0f66070c179816104d61c6402581ff05320a6c3fa81130e7a096c07889f7073a249447c8449094604ec3f5817b11e2054c3e8827e83ff0f1c2a787b305e62b540b08bc3098e1e9408587b5041e12bc08f813512461d0400589f5010a1d5c4b1831b16222fbc37e830b14c62a6c1918329110e140c1dd8a0b06d212c449889bd138a267c4ff8a151456101c3b985a104120fc452d84a303fd08265a789f90116140451b84950276139c51389a901ce212c25d86c5040d07fe0bd88f082c31e9408587b5041e12bc4b1871905da0a44177830b14c60c8c0b041a7838229920b0c20f098e012c2a783c702aa221c281850709621ecc0e08a6502c2022c28084970276139c3d38125052a0d140d383d082c30704107889f092e1f6c14087a7023b0d14092410b8f021d8c34c88db0bf217dc1bb41098e62114c48586e50fd500fe07982d8805b1e9401a854f098e1fd414d813b0f82122c016402387ba008c25987c6805b2264089402387ba008c085881700461eb429d84b30e8a00fc3d9810b0cda0de42af871909a2047414884cf099a215414e8993096a012c4dd87510aea073c14d8299041e00b44b1873d0212201c423411d9536205a085cad50f6600fc26784cd004621542688bef0a7612cc3d68745064e009c5d1804b0f6a2c4410784d30b26258c5c88bc3053a0a6414d840b06360c6438c855f132604d425a89bd024226ec49b817702e2110c3ff8a37041227144cf80bd140226ac3b985a1005a2d3c39e89210a6225b45188a1302122afc5648add132e103c5d98bb5101623bc377810b0662098c4e485f509be08d4359818b071504263d6817102ee0c6418d820f0f660bcc0718327026e22dc0b087cf068a0a8c074c2e30e7100b63c2817b125d008e08483af15821ec401f84d117de14ec2598745004e2e8c3d98ad50e1a06bc592863903fe2c3c0748b4f06220a4414c829b17862e441548023126e00b449b87ff169e2b043d88bef0f5a038c193804b13de086c51b89630832206c121817702e204744de89c5154217645d98687117603ac05c81430b69090e3ff8b4f15821ec44f4803d139228742ec8a87154100b651b802d0436090a016c9370ffe2d3c20c881b11ee16d4543802c86231eb401f810903fe03a45a78b0f0f621ecc31c8b250e1a2b5456084d117de14ec2598745064e283401383f7097a29f44218bc30f2a1f845c88a370552008c49b87ff00161d742c487730b421e3406989f5010a1bac4d589431426) (q (ReplayFast.packedGroup 6 0x4344d4842313fe044453f893b10ee28dc1c089ab1256036a088c923084627fc3a0808514160da40e48627131a28ac0fa40118f6606bc1e3854f098e0bcc0e1803504de13fc50e825f14ae022c15087f50d0600440c9816f0a720c2c0c581f102aa0ca40e682b90346216c08841f593b2036a086c4c70a72145c08682a110f1072649187a5142e11344de846f121506a640487b2823b1ca43898598818b06a40ab87f880b7248c3a0805b031a27441be89bd138a267c30980af0f621ecc24b89a903f6263c36a87a70f0a1e941db8103020a24c456a877307e20dec0c2894d00da2b0402580a71786031402d80af0f62125c3d38185045223e2062c7ad141a0f3409089bb128628dc49b8397098a28f42ea897b1366165c58d8b330f262c945048639072619fc5968b470ba60314350843316862c3c3108429107217ac5f7876480b7016c08e41a98bda0dda02dc06d0726016c04fc8ff0995016e03685df072602bc3d887a500961ecc179805b0f6601b41f887a5015e1ec401a809f0f0a131c2a787c1045223e409c84c70f4a0fc43c2854f0f8204ec3d987a5006a09bc0e181af03521e9413780350ea21fd443c80a309f6249c272861883531d3c27f8245049a03540ff405b8f5a0c9c0718abb00b6217c47f83770d2a160c0e181af0fea065c14d811303e213fc5544139878e153c263867f0bbe0e4c1f88751027207d431181a910d2213c0cb84a30a1a24b452681c9053a17f44174229898e1e941f887850a9e1f0409d87b305e600d40258abb10be0a141378083035e07fe02a83d6813f027c08ec4970f4d027e05787b30f4a027c55d806d072603163d8803504ee012c19380e305e604dc02d81250d420ddc2c1820f038606bc3fa811303b2017c3df409f8cfe01b42ef80af0f62012c3d684c70a9e0f1c43484970f4e0fc43c2802d14c501b604f811d00da1ed43d280af0f621ecc40487d713f21a0c045850b0f5a031208ec06d14a2027c05784970f4a07fc3d387b30f621ed4025837d045226ec0bb80f5023a0aaa114ca510f6a2a6a0ffc0af013e1e943da87b30f5a1ec40dd892483f7248c25d837d1379038649184bb0f4a263420a409f813e125c3d3409f8f4a038404f80af0f6201b43da80c5841e09dc075875f15361e042ac85f70bf20dda04fc06d0c861f4c3d6854f098e038434787a5015e1ec401a87b50ed60f1c4e387d50afe1ecc3eb89f90d060a84312816f09d60a3441740058f5a1dac25184c70d1e1e9401a8643092e19fc44387d3069600142bf809f09aa05ec06241bb841e232a070c0e1015e01b452887a501c6012c55d87b515360a9c539805b024605dc3d887b3023b2a6c14d8299156a083c466882512c5038605787b10f6a01b4347864309461f4c3d684970a9e131c3d280350cfe1dac4e380050afe027c26a817b018b1adc478828d0c2d01b603681fe814f0a4438e406d81c21ed405787b10f4a012c1bd837d0f660bcc0d680c501c20df41bd80af00960fc43d982f30f4a1ec401a87b504ee19fc08e832701c604844dd8925072e05dc0b882d300b605640918133041e06bc0ec87bf00a208a44a7816700da0c6c12580a6823b1ecc12187b4818b20243eb89f9041e1cf434182810506022c3fa80df01de031408e806682f325c44c040e181c21eca075c2990536050a01fc2ed052200fa070c7b5015e1ec40d682f30f4a09dc0dd87d7101227e40d7820f11ee1a0c140828301161fd4043808901be038426a871b085a07543d381e103f603bc05482b30c161f0a070c17b01be0d4410784af05e6012c062832701c2019c54d8a7d0c9204dc075831b0f02161c0bc82f314be225a0bcc41d02f2047a0ffc4970f4d031606f835100961eb4263854f078e1464531853911e606e43d38587096203bc08e8962813f1e9c1f887850f4a09dc263854f02761f0408a87bf00c6246c04f80c511f106ee0bd80af0f620b1402587b50f622f0c5c881bb04860c441938b110f4a1ec41db870d15aa1dcc2d081af164a1ed41078a65126e0fc43c282f3174609dc56089230e8204d401a81d9146e2aec4de89bb138a0e5c550805b092e184c091883310be26a43df84e111ca21dc031878d10ae15844bd86d5163226ac59689cf16862cc45a383d3085223a44328bef09a207fc3e082d88623125c3d342d980a2027a121c20f0f4a06bc53283f10f0a06b413b87ad098e125c2a787a70f82070c01a802d0912298c1a88887048506ee09b832f064e06ec3d642c585221c7431687a685770dec0f742b7928a2852150c4c70a0106de3d6876b078a21cc24c417f82fe06542ba87510576141415b829f054229142bc81b70ee2170215bc8430e322164085856b08ca0ada15dc5750cb606540bf87190b3e173215bc17d12ed0aa632d8604852b15b4317427f898e1e04251882684c71f9c390858c848723c452140078a6a1524287800684332c6455c4215921e1e620ffc4c70e8e1e0c2bb41bb898e153c44381b9077e0d2c0dd88f103e9054e1e2821509d21262085c1950b8d02be08582430aea1d4405787190f4a17244c288fb039e09c423287a702a6090c2ba8751021623ec3d380af0f4a07fc14c829b0f661e940d2873c83ff07fc3d9415384320a6c3fa87b3038613fc0d28393109a1dc442a815284331eb407183f707321fb43d987ad01c6) (ReplayFast.packedGroup 6 0x28c451e80290f661c341db8ad50ee6125c0228a31147a1eb4251805b17de20fc1e38b250a9e1bf45058b4f122e0e4c31c89770952174c3c68001146e27d44c680fb159622a42cb878b014200c45878b1b13f21cf43eb89b301161fd40388a5311060cbc2c140298f6a2c441078a1313ea2ae401487248213254443d890b0a61031e5d98bb5120e22ec3768444816f285c29889a9129a14e42098518815f0b9405440ad827e27cc50e40a1964a1e5c58c8b311412281a047c98d120a14c203bc32f057900a63d28a37124626f425d80fb131a282c0a0813f028e27cc07581b500521c8c0c1893710ee11fa02dc7470b0e09d2018c08117de2a2a016c0030f4a00b43d6814100b61eca016c003122e0a245f783c70cfe023c14887b305e62b540188b1112461d04005878507e2125c4d484230c261d5c0168abf0dfa05143b6814b0a8e168402289cf0f4a153c09d8ac90f62167c38c87b5174604d4025817b095a128c38487030bf623c44de814910be156c10781a70cbe195c5058937124a23e459288f317220e0c598875b06560e143c9846113ea01dc30f88e5168e0f4c3cd89230976263455f87b10f4a28dc29780fb0212175c1128971090a106c58c896b097210a4213408f978600b455f80030f0a0fc424b804515922b5456e87b305e600c458889230e82002c4d484230c261d5c37e81450eda052c2a385a1139e245c3d2854f0f8204ec3d8859f0f6a2e8c025817b095a128c4de814910be12ec505867f078e0a242fd88f117de09ac32b808f0f4a1ed41358ad516222e8c09a8083005e02dc51b89f50c3e02ac4d2898d0f1e265c07d8b1912e22ccc5c882fc811f249447c8383070a118459288f316621da43ad8793172201dc30f88e5168e0f4c43288e908522d0c5968b19132e176c05581ab05421eea03bc04b0292153c48b87a50262031c07385090a5e144c22f402d80621ed400187a50f6606b4047803100061e1402587b50f4a1ecc1f8803504ee245c2a787c1027606b4179817b095a128c0a4867f078e23c401681bb038623cc47c8489065e01dc03888ad0249023e3d681c30f9101de0eb87a480db1d6c24c403180da000c3d2807700621a6c2f6837680631ecc3d280350f0a000c48b804b07e2153c09d87c104de070c018808f0f4a0b1c0418071014624340568a5c811f023c08985ed05e60cbc350837700021edc2c1408f924a04e203bc7ad0282016c3d9406d834a1ec202dc1c30027044c32387c8800f01940504003811e000c3d280af0f6201b402d81a9126e2d3c1db8ac1124604d43d98ad50e1a070c0d78773164a18e42f28007141a28dc0098105020e0df45128497137a26a41b784bb10ae17543de8ac912f619ac4d9894311b2268c3c589e516361e345a38b4314122464487876f021a2f0c03b8842821b2fbc11c401380260a6c3d2805b000e1eb403680030f6602bc3d885e503860432047c4970f4d01de520847080271e9402d80070f5a28dc506806d00061ecc05787b1035e17945f78639164a0edc56a870d0ee61a3c0d4893704de2d3c3a88ac112461d0402588431786004c07780dd0fda2e444fa8271010a12ac47686eb1356250c51e878d01a601dc587820f07a2164c10f81e5061a0c8419283ed068a0c6c3e7812a80ef2b0456a89230e82021437589ab12862e443d887b30e1a1e9401a8a1316622d1c48c88e90472243c5a18b2d163225ec4958a1513fe108c1b689a9021e1bea009c7a50f5a1ec40e1810c800f000c3d2805b0f6602bc3d881af09ea09bc03684a30ed601dc0c28195031a0dec003801280ef1e9402d80af00da000c3d987b1035e070c047829b0ed60f1c2a784a3098e1a3c137875109fe03c412f8001053e01dc341897703a6129c0be88291326213c363850c811f1e94057806d00b6000c3d980110ed60f1c2a784c70d1e1d4404780dd0fda09c4255884f0a1a13dc239822e811f1ecc05787b100da1e9402d8003002217940e1810c80231dac1e3854f0946131c27a87b1035e00d4347826f0c861f542878011032a06341bd8013823a25dc2c085e30e6a104429e82a080230ea43a887b1138e11dc2b982e7011d000e0a18ba30f4a02bc3d8806d00b606a449b8b4f076e2b044918741007e2f0c3d98ad50e1a070c1798b250c7200443d68a0d146e2e4400987a500b602bc3d887b3035e01b400887ad172228dc5068639164a0edc56a870d0ee60bcc0e1803f178604d45d181a9126e09bc5a78ac112461d04268878112021a6431688a502a20bec4d482930c8e29f45508197017a26ac4a18a3d0f1a034c07880ef118e03544fa854104e221dc50a844d0b2a2b244bd8add13461e2c5a3891911d22eac3d0811110f6000c3a888ed09ca15cc14588748223248c34b87b10f662c943868ad517462d3c56080fb136627945a1890f13f60d2425689bc80272fbc086801301de0a6c53f89f515360a4c1b68085127627fc58789ab142a176408880da8287125c3d34111976a24ac37787e0821b09bc27f80eb141d000e001816481e309bc27f8142802301b4025805b015e1ec43d981af0c722c943d281c30e1a2b5401f8bc3006a04d40d4893704de2d3c3a883b71582248c3a086fd098e153c0408bef0022004c07780df053603543f689f5010a0434179820f07a2164c4b180f106460d14073410d961e))))) (q (q (q (ReplayFast.packedGroup 6 0x153c1e381c1098e00fc37b87b10e161c143678941039e119406c822b01160fbc48a84a90f120e64337857b04b20d2c341819f1059085e3dc8699042d08ae3da87ad078e0a1c2f485e70a32139c277850704da1832114c0c504d6153c0e0820f1252097c0458a1b01b20a1a113c1c1068628bc041828510c627543d885b704fa1ed43a885e70aea1c64385870512d1067e0cf886b0b89065623487d10d61009e0ed8003804e000a07fcaeb01fe16ac2d48194837f0a4434782f1032606fc523818b0305032606482c310ed02ae5888ad511522c645998a750f262a244c08971015607945928b2c843f01243d68175043e1eb407183e0843f29fc3d681ff01c60c9c17980ef027e0ab210ac4c5111d07fe0898647066907ee3da8b0f16322a2a059c7ad0166009402387c883eb1eb43d88277035a07643e4802483df089c35c41e593022d0c4b880ff09c1076e1f8839483af1eb450586fd0c0500ae3d6832701c61f245248093004a044c015807c83a71ec41338554834326f44eb85d51442288c08189710a4a24c2083c2f301ea20ca082c32701c60f740828107087a068406b83970aa61f240e6c0471375072625287010bf506d61c984a308f906ce58c8b25157106ae1ee84a5125d06a6099812f0f72083c1408283068a2a3c4b141a78cea1c820d1c4a30952220a0cac7d30d6d063635687bb068d030647780c11391046e3d3812f02d6046a064c877059203220c2c0f30f9e240c43641838dc61ada014c77b005102a616e80a882ff131c2a787c0803b1ccc1b740138e8227140098531128a00720bec75110521f4c4dc417b8ae618220aac451129a252c3988453089e2a5a0a7c4691449008636089a2803f008400f80190f4a020c459414b853603520a3c99508fd051648a851882870f7446f413988760ed4416413194f60b5421b412b959619ca088c0ff12e1043e3da8123156e15f2081ca230c66288207fc103020a24c2055c019003602aa075c0030189036600180c58f7213441b940b786ea2b2a05ac2330af9004e527842280232afc112866b1345000e00184970f4d00163da8903068a1efc031823d0455000e0018005027e050440187b300261e9400881c309fe1f24056c68f05e6044c2258193057e0c540c580718dc62042008c003000a04fc0a087b30f4a1ec40d980710f66000c00287b10f4a00443da81c30f9206b2038c1c309fe23dc03887b5035901c63d987b10f4a004c0018005027e05040d981c309fe23dc000804b015a022c3a880b50f4a04fc0a081c309fe06cc47b826f006a200c34789bb05e603ac2258193072e0afc0c587450dc601c205ac49b06fe25da038c16f105d01164d989808023004c1c9809e800b1ecc009868f0006245c3d287ad094600143d887190a9e01c400881c10dbe1dac4e382bb0f6a27e410781a7011617a4341850a802301c45a787ad0a9e004c3218005157e1ec449187410016282c37e875d09461ecc09a8003122e1e945e18ad5016a1ed458889f90116020c51b82a1126e162429c89a9008a108c564811112fe2b743cb85470eea09941e383a9137a1f5449880b7002213a44fa898d163203ec5998a7512e21e4c48c898108aa243c3b780c503b603fa062cbef047102d63d6854f0026190c00287b10946000c48b84f505760e4c3b583c703de0ea423b8855138e0d6c3ea814f0ba2143c05a40718f5a153c0098643000a1ec438c87b30d1e000c48b87a507e201c406287b503821b7c45c867f0ed6142c4e340c58f621d440bf87d880e300143d8878500521eb400983f10d1e167c2a784a301b205ec38a872b078e17ec32b8a7a8053197c39040119152265c0088905108900463538a3701f500163d287b30f5a153c00986430d1e000c48b80110f6a06ec01487a50f66000c00980110f6a06ec3d68925000900a64fc87d701160a8434184f50ed60f1c29a853d0a1610cc1dc89c70faa15fc28a86250c760a34014402d87e21462014c8490d6d00463d6854f0c86128c34789170ea2004406287ac8023004415d83c707521c642b587d50d16245427385188027000c3d287b3038600a40a080128053000c3d2802d0f5a1ecc03887b513f20a8429c80451622248c3a086fd1352108c0888029157e2b243cb897f0016282c3ae8a370b12151c46c8b2516621e4c29e85350106022c107804b078e1ec42a782f315aa2d3c5d18135122e05ec25684a3107e26f402d84bb17de27d44c680fb11522c6453a891908aa2ae45e187030382156c5c885e900da23a434189711756142c21989810f42031c10a410d96222b243cb897f12461d04005875d0b12151c46c8b310f262b744cb8b1914ea246422a87a506e2036c4878b391676260411d8641021e25c2038c7ad000600b41e380290a9e1ecc17989170f4a0e4c09587f5021a1ec42ba8719122e05ec251837709522154000869502161cf40cb857b00e2213c4c1412b800600b43d287b313f200a43d689170a9e0e4c086406d8f5a2bac2eb83b100d9044630981450295043e07d89950d2d04363d885750e3205ec25183770ba612a442a86950732042c050c57b069600c63e8838680531e941db8ad50f661c343b9804b005a0bcc592803f178609bc3d686fd169e04d400189230e8205ec2568497094620fc07a89bd135201141b7805b0976184c0a28bef0296) (q (ReplayFast.packedGroup 6 0x343d680c10942019a060c7b513f20cec13587b1006a06bc0ec820f066e2704140800505e6030409184d50205042e1c689528207079c0ea405b893a002438c87b5018a1ecc00687ad021e019c51b8a0d15aa01b449b87ff007e0bcc0e18b4f041e09ac5888135178626f402d89c5133e041c30988c1140203d424b84a3094a26ac060802b135225d455f8143142e16845f7896d021a0f7429d8719072e199c267862f10aa15b435b882305a2053408181690216149a0a6c0fb13ea2632086caa30155016e00480c500ce1ecc00687ad0e322d3c01f806d126e1ed44fc8a370ffe04d44de89c5133e184c46089ab162228044ba85a100b6030455f82f310662e4419d8337064e283456a826b17462f0c49184971352285c4b68aa315920534181830514fa0a4c59280c9166217543c9822501a62c6453a8b2d03ca246448788e9172a2eac5d387a1177a1b0c23383e90b1e115c5db810d1349053609a8a370ffe26f44e2899f1352285c30988c113562c444918a0112ea16845f78184821f0a64323410d80a229b2060c7b513f20bcc419833b066e038c0e1820f04d606b44e087c90502030417f811300be25f4087818b03d21adc166881881830bcc4968a7d03d20014091405b8942019a006cad500da24dc3ff87b3007e019c0e18b4f162204d400480c517861bf40068a37094a054450d8abb092e128c4cf8923137a13044d4805b0c2603cc5f7898f0daa26ac4ba85a113ea131455181bf14160652006c7b300ce070c06287b5041e09ac4fc833706760434006806d126e1ffc26387b3007e0024538801d0c26286c49189a9094a28dc0338b4f162204d45e1849d137a1304079898f0daa26ac4ba85a1029a2c4400480c50f6a1ecc4fc803f00da29c424e84c1146e24dc3ff84c7003a184c0338135135226f4079898f0daa26ac4ba85a1021a286c49184a506760cdc56a82f3169e2e8c5e189c109422c9414089f5098a20cc2518aa31722016c5988bef0f262ae40698b19115211fc4a6894b0e62113c06084e11001053655f84a300b62fbc0c2400d8f6200d40d781ad138212840ec87c90502001424e80e305e6048c09381e9029a003449641bf97de1fd451b808705e61ed41078b1114fe0a4c0078b25066e0cec55c80c9163211fc4544195946e2c4409a89f5131a2c9407d8725157100360068112830b2b544de89a9146e2c444fa84c515462b240558add08fe24143988845132e06ca086c7b3001228dc03689370ffe131c01f8a71003a184c1b489ab16222b540338135135212744de80f3131e289c5518a0312ea168450584a50dfa2d3c5e18b2513ea263407d88a91632128c02d8bef157102d60028345016901b63d9803f00ce070c5a78009018a1ed41078b11026a2f0c0418439106e087c24b88d3157e1bf44d480bb137a13040908a37140a184c0798a0b09460da44c784a51356289c02d8547139e2fbc2d080ab01f627d44c6403f85e6019c5a78009018a1ed4107826b178622443bc87810efa00fc4268bef0f5a282c0418a3705421bf42638a05126e14e429a853b0a562b541e38b25135202ec06c82170c2606bc1b487b1157e26ac4fa89ff144e043457481df00d902ee4d4836f0846153405d40f3914e12ea05dc0bb1245039629a853d0d2102a61e3882c814f03bc06f87de80cf125c3d340438d7e1ada01fc20f0f021e144fc800f81121fd432387528013002419f80c48013031414880a700120e4c007856b06ed003e0538009072600fc17687b30a0a03142ae8647032e1f241fb800f0d32220a007c0c50f920fdc1c9895f06a212943c440098012003c26887470f02235c2fc85f706ed003e0ca803f0f721ed410787b3014e1c6400481c30f7206fc3a94009818a0bb401f855d032e038c19388f505261ed410781950152287c07980a70e32134c135800903821eca004c67705b61ecc0e1864700121d4c3e4869900ce0c64114853b01ca003c13880430d0619fc12f40438f6a083c135884b0d661bc4167818b0ada0ddc3da85f907860fac021862b088e08b2072c009041e02a413582270af227dc24e826101ca0612114c0f30f020bb4251849d094a016c05981850d120f42113c1c303fd065624b87a6814f1ec4053871d0f65029e24b87a6807f00fc19f80c4807f1eb4263822f0ea21ecc24b87a708c6089c2a781c1007e08e405387b10e3206541c981a50452250406c823b0f5a08bc01f82390f66089c05387b103820694114894101b2131c3a884970f4e118c2a78719032a022c11587090d6508ee11d86cf08ca08f442a87b1128203640d287ad0a9e0f1c3a884c704761b3c232822b07de245425485670cde15ec12c834b0d06067c217423d8c6e0eb41cc84d70bce1dc211dc54f0d361a7448a8287155a087403540a7892e1e9c05342278f5a1ecc1138285010608bc24b87a708c6141442081c1007e08e43a882910cee0bac17087b10e4e27ac2c8823b050a020c0e0859f0e0e275410e8255039e0d44035423b8b9608ec31b83ad055224fa11dc0f70e12073a11cc7b90ec60e42119c7ad0fa21544372422f8f5a1ed43d982270a9e08a433f83f103b61f1c06c4227838209ac4ea88b909b1085e135820f1252097c0458286807f1e141a187ad0f6608a43da8751042e1eb41a187850f66089c11487b5092e1e9c23183930ea2) (ReplayFast.packedGroup 6 0x2ec3098369135600341c9883f094a174c4d488150f66202449b8b4f0a9e02045f784c70dfa282c0d7870d076e09bc31c875100ce04d45e1825d164a1a0c251849d06ee12a44de856f0b362b544ba84bb131e289c5188a3d0f1a018c51284690fa21ad2031cad5164a248c4d78acb115200845988a8b12ce2c6a030c7b3001203144048937169e1eb42a7800d072602045f784c7107e06bc03380350e1a0edc49187410c721d4409a8bc301b2085c5878b2515aa018404582a1146e054425283951576239c24b817f0a7a0ddc4cf85d30cf626f44d4856f0c2612ec1b4898f1356289c41780db04662b0411586ce80c31ecc0d78009018a2c9400686390f5a153c06c8217161e0edc386808115aa1dcc2d0878d101224dc5a78bef098e1bf4505826f00ce070c49187410ea204d45e18259109a14a455686830bce0d4448a89f50b3602141b48497093a14b44d480bb137a28dc27c89ff1356289c5128aa3135e150c59888a9163618f202dcb331515013649581090b2900be14c829b01e1007e2d0878e801b002406280670f6a00343d9801f14361eb451b81c3043e24dc3ff8135093a26f44e2899f0c2623044d58b110f0a128c0d58ac104d6083c026810702ca283408787b113ea27fc50a892b139e0bcc02d84d117de0edc2a385a117222f0c24b89a912f6285c58c898d166603ec3c989b3005d016e29d80f50d1200aa00fc01f099e016c00480c50f6a09ac10787b300ce070c00f84c70f5a013458889230e8228dc09a800d093a26f44e2899f1402184c46089ab12ea1684083821f126e134450684cd099e247c5f78ad51786125c4d48a1712da2a8c252856917222b544918785162205944ca85d511522c645998793005e27d41c6405b8d360dda026c0e3064e0bcc3da8a7f00c201f2017cb2502c1007e56a800d12461d043d982f300ce070c0048785018a1ed41078b11026a2f0c026829d0d322fbc02d890d0a9e00343d983f1078e28643c2813b00ce05fc33f82f30f6a09ac42f80630a9e00343d983f1078e28643c2813b00ce05fc026869b053a0bcc3da8083050a007c090802f14de06441bb81ed005a054c067807680b71eb4506821f021e29f41498753126e28dc24e8959003a13045928b91066e0cec4fa89bd020e26a430988c10192059407089ab08f60e344548acb12ea2a8c5188b1911b22cc43c98160809b00341f887b305e6019c0e18785018a1ed4107826b009a24342a7800d0f660fc41e38a190f0a04ec033817f0cfe0bcc3da826b018a217c03182f303861ed4107826b01060a1400f802f14de00540c8809b103e033c0668819045a037c534404d8f5a087c19380e3021e1f2424e84a100560e5c34487c1009a1eb403387b3018a127408381c3021e1f2419387b504d600d402d404d8f6201343fa811300c2017c1a683c914320802026c719001a128c25288f107e219fc3d982f30f0a0314026892d032e1f8c1bb813d07860e8427882d30411018e0ed88f901d60944124825300f6063202dc7cb0912044c53f80d5068e018c16c403f803e09ac3df84bf014e27dc19a400f95260dda006c0c50f6a083c033800d053a1a6434d805b010e02243d9806d064e043c11387c913de16e41d98271001e14ec061400f80b628dc04189370ffe019c09a80090f6600fc55d89bd138a267c309800d053a1a643da806d13ea24ec4d580c514fa0224107800f066e0bcc149833b019227fc3aa8b4f16222f0c491853109ba10042d08ad51546125c4d481be80db016c04189370ffe019c09a80090f6600fc55d89bd138a267c3098a37001a1a645f78b4f16222f0c3d68a0b08ea0da437e8497135626a4079898f144e100403685a10f2e0652036c13515961c3c07d405b8012003434c8bef053a2d3c0628b1100ce04d45e1805b0f6628dc0368a7d164a27d455d89bd0242041c1c7893702ca1ffc4e2899f0eaa24ec4ff89ab0126248c50d8a0d142a24ac20085a115aa2a8c55c8b19115203ec4c68a17092e26a2049cb11001203143da87b313f228dc006829d0d3201b44fa806700b62aec4de838f026a048449b87ff138a267c49d89ab0eaa27fc19b833b14fa0bcc14980c90a62137420085a1164a2fbc5a78bc314e226a423f8ad511522a8c10c406d801203143d98a3700b6003434c8bef0d3a1a6c5a78b111746019c09a8bc30f5a282c37e84c7140a24542a783c7094a257453888c5028a05fc09d85d312461bfc4d484c1017626f429e834f0ab603cc309898f06d2075c51384010b4201b43da8a3705e62d3c1078b11174604d4024801f005e29bc24680b710be26940c880df0f2e187c5928743103101b649b8b9115aa2a8c03687b513f228dc19d833705e6070c5a7870d006a270444982070d06037c525812480db1ec455f8ac915ba02ac036894d12962414398844f018e2a02036c7ad141628dc32289bd135e125c4d4405b807e1eca006cb4f16222e8c0338135001203145e187b303860bcc01f806d126e1ffc56a800d0f5a283451b810f0f92016c2bc808701161fd407780d514fe2aec0838093164a27d45c888770c3e26f40b28085138a1bac4cf89ab092e28044ff8975135228542d08a1712561e344c68aa301a603ec59888a9168e2c640d98919165a2fbc4748b4311be2eac48789230f42042c4fe405b893a03143d9805b00ce))) (q (ReplayFast.packedGroup 6 0x70c17980550f620044071810f0f920e4c00a881500f626b401bc4a3094a12a419384a506ee20f437f81a300da160c02f8112802b003402a87b1072600c400a801100f61eca018c5a310aa174c23286ce802b01543d8800d018a019c3d98011034a27e411e81c3021e1f242ba871905e61d4401882731042005414e829307ee1fcc337403180aa1ec400680c500ce1ecc00881a50726070c42685e70436044c49681970d2a0dda00ac1cf108d004600680550f6215d438c87510f5a131c1c9854f002212942e98031002a215423285c8802b128c254866e80230024062803706821eb402a87b1093a29c42608abf146e248c3a080bb0c260da44d5854700ce04d44d489bd0976263c5138ac912fe236400684c70a9e0e4c25285d30062005449b81a5169e02045f78a0b0c722f0c1bb81a30af628944d78011044a1e3c4fa807c806f00543d6854f00aa1ec400681a5072600dc03387b30386031406c8217007e00dc00480c50f6601543d8800d034a2c943d6854f01b2085c5878b4f01022fbc491874100161bf4505875d098e2afc31c8bc3011628dc1508395050e162429c85350a7a2b5434085e90176179c309839906d227d44d589ff144e036c01c8930807f095c01f87ad078e153c3d881a50726131c38c80c504b2095c11e8aad0d06179c27f83ef01520d444bb85d3033e02843c4403f8dea13fa01cc5d70eb6221a00ac0c5007220543d98049050a00dc3d684c7001a01543d885750e320bcc03381c30ea2251c2ef865b0b3e20ac2b180150b96170c07b8355110a016a01cc7b3050a020c01b87ad098e003402a87b10aea1c6403381c30ea2031445c8727007200fc3d98285001a01543d8803700921eb417985df07e607ac0cb84a3094a1e2201fc5e9043a00fc27f845b0b860d441d38854807f020c14287b10e4e22e42ba82f303861d442f4821d09fe116c1a8806b06aa13e4489816f0322130a01cc083050a1ec439388b90aea1c641b082590bce167c2e18557052d00de004800d0f5a02045f789230e82002c37e8a0b0eba131c02a87b10e322afc3d982f300ce18e409a80c51786071440780f5092e128c24e84a5107e26a44de836f095212ec309898f06d2075c3b68547072606942a789770ba61e245a78ad50af600c40cb8943144a024c19b88150676093c51b8a271592236456e8039006e1714044804903be24dc57489af132e00444b8878f16362ccc545403992461d0400587ad0dfa282c3ae8abf06de184c1b4876d026a26a44de84bb131e075c2a38ad51286289c56488d90ea21ec438c8575006218e408d80a315aa2b743a881c50f621c642ba866f032e06f43d682f3038618e4024885f06a6016c4cb80210f1e0294179880f009207b40de81c30c0200fc04d80390406033440c82210462037c3078880814b2c3c58c8b3303f5028e49b89af002208943c789f500f9024e55f8943169e151c5058a15137a12ec3d686fd0f6218e409a8093010628dc49b8a27135e2c945648011044a27d459888d90f1e275c4a44093969e18e409a89f9161e08f44988b2511d6036a044c85f03da2034102407d8f5a1bf450589d716362ccc545405b8f6215d438c8751104220ac02d803f0aae24ca02dc557052d01563d982f300ce070c0068751018a09bc01a81af00aa0c9c071810f0f920e4c03d805b0bbe069424e810701ea125c252837711fe174c2b78695032e160c15a829b022613fc02f82cd10b61aec26a86fb13b901ee006839300ce03140878751010e1fd42bc89ef125a0d442dc819704e212941bb85d3095215bc34a86f90d6501de1cb85be80b72d3c0068009018a019c3d98035035e01541c981c3021e1f2451b80e3064e1c341db826f05e6248c3a086390ea22e8c09a8bc300b6013c07a84970946127425289a9137a20cc1b784a90976269430988c115aa0f344b68773146228f40368ac112f62b245c880210f1e034c3cd8077102a09745928b31168e24644748bab177618a45f78303125a29f40f485fe80ef2d3c4fc88b080db0ddc2b784a50ba6220c53b87fc809f01443fd80a5009e1fda031c0e3064e0bcc15a82cb0d7613540ea8483059222da030c0e3064e0ad4470882e80b71ecc00480c5101224dc5a7800d00ce00d40d78055072628dc0718327107e1c341db826f05e6248c3a08639026a2f0c37e8081094a05445f78ad50ba6267c3b9861300b60cdc40a833b14e209744d48b250d060a044fa893b13fe26ac251849d06ee12a44de8a850b3624ac5188a3d0f1a018400683770ade019c07a87510e32220c08d8197056a0b2c35b4061958225ec564802116622a2c0fd8b1b03b2051c4d9405b8ba6070c0d7803504de1d4412c8529005e0d4407785b9125a0ce413881e10ade1b3c35984d503a901563d6805b0cfe0154041825301b2076a02ac7ad107e019c02d83f102fe153c07a83c70f66286433f81af006a09bc17980a300aa02fc0758249121a217c1eb405b8f5a00341c9800901022fbc37e8a0b107e1ecc0d78067006a1c341db89230e8218e409a80c517862d3c404893700c229c451b84a5135202ec2e9861306d226ac03182a1048e2aec07a8377137a15bc25d8ad512ea26fc4c7812d144e2c944fa83d7146226344828a3d01f6150c3c68acb11522c6c010805a80c700240628061146e248c3a087ad14e2) (q (ReplayFast.packedGroup 6 0x14bc13187c500ca1d6435b81ef031613b431f822c807f019c3d981c3001a002406287b5041e004403680670f66070c00480c50f6a083c135800d002200d40d7803f107e127424b805d00ee0cdc19d82470942016c26a805303aa182c0c38ab103f222dc3e4832d006e0c6406e853f022e04a4037838909a20eca03bc7b3018a019c008800d107e00fc3da81c3008613443a388d70bf217dc1bb406d8f62264403680c500ce004400687b10f6a070c10788910f0227e4030406d894603d4252802f00c71c6434786bf0d6e062c2b6844b06ee1f241a78063066901ae38c868f129a252c3988155089e1d3440e406382261afc4e9840b0415018604387f50ea60c9c056405b8d1e031438884a3094a00bc02d405f83f200dc091405d801203140338011001a1a3c41f803f0f661ed40e187191322128c07a84a5005e010c123805b835e083c13581ad0fea0c9c35f87c9065a29541d94043841e06b43fa8752807f1ecc38681af00ce00d41db8009018a003400887b5006224dc5a7826b162228dc4918741026a2f0c4fc89f506822c94042849d092e26f44d4836f097624ec26289ab0802168401f8009018a019c3da826b041e1ecc4fc89c101f20a0419b80371622004451b89230e8227d4042800d0d1e0d0424e849706de24ec4d583b7137a26a425d84c5080216843418031126e2d3c33e813517861c644c884a315aa0bd407a84a5154600bc5f78b910246012c02d87190d1e153c1e0856d0085016e50680e102562c6453c8a3900b61adc1cb856d122a0ddc1e18a4a80b71ee43d6832701c606b417989bb025201cc02387c9118600944f4819103ee062407681a903e500fe56081d9139e2e44598879301a62b544bd8b1914ea24644748039141a03844b88981121e22f45f784d10e8e235c2fc85f706ed00e65c88b4f0f6a2c945988a75123223a4596879301a626f400480c513f20d0403389f5001a00440188937146e248c09a8bc3094a09fc5f782f3094222f4419890f03ca2d0c23f8b39167619044ca4037816a1ed2018c175041e017421c80ef01ba0e7c45f402f89a2209a008c00d0d1e03143d684c70ed6128c0088751072613d42a783c70faa1454287802f038a055c42a87b10f66202400a808b054214f427384ab138e142c33d8849121100be00683930ff20dda00ac26f001a128c0628015102a0974252868312ee160425340158a9e000c39a8aad0b022452008c00d0f5a128c26380670f6a153c1e387d5002200543c283f10b3e193c48f817f0f62132401a84e90a02121a00ac00d00221eb426383c70a9e1f543b581b90d1e005415084eb09ce1be435c86c4802b019c00680c50f6a083c00881c50f6610e43d684c7078e153c3ea876b110e190c0dc826b094627e412e833706761a0c14084a5002a1ec401a81d9000a0bcc36584a101ce218413483c0802b128c263868f0e3216740a2860709d6139c3e98571069500463d684c7078e00342a787d50ed6221c321800909ea1ed413584a30d1e03143d9802300220d0401787ad094a131c1e3854f0faa13d433f83f1005a17ec1f2853d09d20d7c439837705ae0052017c02f0106022c150853d09d6139c439867b05a610cc3e9834b06120be42bf835d0316014c35c402f80ce003408c80c50f6a00443d6833b066e131c1e387b30ed606e4107826b005e00343d6876b098e06e400489910d9100be3d88035035e27040ec8281000a0bcc36484a104f6040c2e740158b02185a008c009001a008c3d683c70a9e13d40628003002a003400480c500061eb41e3854f0f66083c135806713f2096c1f881db14960042011c68f0e261ca44c940158f5a020c04582a10a7a04c2008c083018a083c13587ad0946131c34789f9146a06ec3c288bf0f621c5417a872b08f200a425283f506ee23c40db86790ca900360338135001203145e1800d0ea218e4008853b002a28dc0118341066e205419d839314360f7424e81b5141a26f45a78037038a1ecc56a81c3021e01ec083812100621f2449b87b115821ffc13783b7006a1c344e2825d0ee62c944cf8683050200bc30988c10d3615bc2f0823f13560ef44a18a3d0f1a00e43d8803505e6038c193839700ee29cc0f4806302d6018201cc95b09a2125c5f789a9142e25b44bd8ac900422cc40fd8a8b03b22c6c0b28038806f03140338015002200340118341036a127419d8815066e038c19387510f66070c179810f00f6041c3e4803f00ce1ecc0e18009018a005408787c9004601ec179800d072620540718751006e26b201fc7b104de00d40d7825d050200bc34d856f0bc21a540cb85831032044c02f82cd00c605ac417403986ea26ca017c39306ed008e008800d00aa0024062800d072600e400a801100ce286c1ee87b300621ec41db8ad50e1a1dcc0e1821f126e1ffc560810f0f9228340118a370a7618e43a88ba3026a2f0c5a7802f01e22c9453e83f701de16e45c889f504e2021403f8bef15362c3c3ca85a10fc21bac4d5894301b6284c4958b31142a25cc4ff880b133e149c01f89c480ab1e140da403f8aa626f201cc011001a0f7401c87850cfe23f201cc0c500ce1ecc0e18015001a0e4c08787c900721ec4017892d07ee065c34a837680730054008800d018a25043d981a500f627e200ac01114361eb2008c00d0ea2019c00480c50f66) (ReplayFast.packedGroup 6 0x248c3a0800d00a612744de89c5133e125c4d484bb12da2b2456e89971632184c46089ab12fe0edc2a385a1141a1ed40038083126e021c0e18bc3035a041c4fa85790f9227bc07083510296187c25289a1005e2d3c1298042805b1ec401a81ad13de07d2013c7b30f6a09ac00e8029038a019c3d8803503b20edc56080070106248c3a0813500120034029849d137a27144cf8613018a2c440088a370dfa129413f849702762fbc4d484bb131e1b544d585470b42009c4de89a909761312013cac9005a19341298026805b2b545a78a3712461d0409a89bd138a267c30984bb131e1b544d58b910f621c345608b111786250c5098add132e2c645998a750f260f4c48c88e9005a020c49b87b50386248c0d689f50af21f244d8814b10ed00b645e80fb008a243a00ec007010624dc491874100ce04d4004800d00a612744de89c5133e184c58887b30052004451b8bc30b3e125c56a89a9098212ec4c786d5135625d42d0801d00620024006868f0dbe2e440628067146e248c3a0813500a612744de89c5133e184c24b89a90976263c36a89ab15aa007455f8943162213044ba85a1000e022c014859d0b4618bc297859f169e020c49b84f50f6a083c13587b3178609fc1508bef0a7a00b40a7803e805b00e43b58aeb0bb603fc2eb83b10b1600b201cc85714262b2456e899716322ccc53a879312320f4c47488bd13ea243c23f81788063283403280310b46128c017403197de041c5c88b4f146e1d0409a89bd138a267c30984bb131e1b544d58b1112da2a8c55f8ac9044a2c645998a750f260f4c5928060805b1b743b0401d962200240338011001a1a3c029849d092e130451b89230e8204d44de89c5133e184c4d484bb131e1b544d589750b42001c04580290b3a168c317852f0b3e2d3c56a8083126e13d43d98bc30b6616c439089f5098a2a8c0168053005216cc39085b1000e022c2ce85a30c5e14bc006808309ea1a3c2a783c70dbe1adc36d86dd0dc2163433d850b003900b650680e102562c6435b86db0d2201745998a7512322e44474879308aa22f4428890e803b10cc222834a800f019c029849d0f6a09ac3d981c300520714062801100d61ec401a81d9000e007432985a50b4e18bc1798327035a041c25087c903ea013c1cb83470f82052c449401d8f6a019c03587b113ea04d4491874100120034029849d137a27144cf89ff000e283450a8b11076e2b040628011146e021449d89ab0a8e16843d9826b0052071401a81d917222f0c5a78031126e2c9456a804d154625ec5988b190f262cb453a80d3123223a40168981168626cc59c8b3b0c8226543f0801c805b243c45e8bef09a21d1c46b85f90bee0dda00ec5311505001e3d887b504d600a426384a3003a193c329802d123e001c409401d95aa1ecc3d8870d16222b040338a3712461d043da89f5010a131c0298497003a24ec4d5894314260edc2a385a1135209ac01481c5006a07644de803909760852035c053005200342d1806b17de128c017406b80da00a42d18053001a1a3c2d8805d172200a4004859f169e1ed43d980c5041e0714135825d164a019c0088a3712461d0409a859d0b4618bc029893d126e05444cf8613001a1a3c24e89bd092e26a425d898f0daa26ac5888ad5098a2a8c59889f509ea16c435b86db00d611fc0958b1914ea24644748b2d098225d42d0879301a6219c19b833b050200dc5e188bd121e0bcc07184a106ee2d0c09383eb01ca199a036c0c500521ed410787b3038a09ac2cf825d164a0a043418867067600240628067002228dc4918741026a00a402987b5041e24f449b8151133e184c006849d137a125c4d484bb131e1b544d58ad5157e2c4426089750b422e442cf8b4f0f66070c5e182f300da031419382f30b3a168c3b584a304fe153c1e3891510aa03d4525834f0b9e05240898345061d01b6506896d15462b24598879301a6019403084a1106501964fa80e080c32afc5c88b11044a2c645968a7503ca266a02ecbef0d5200ba029c0c50f6a083c13580670f66070c0148011001a22443c0865100a61ec40304053818a1ed410788910022019c3d981c30f0200a41358651008500fe4a6894b0e6202441dc81ee8053003401487f907260dda014c009018a019c008800d0f6a09ac3d981c3007e294401487b100a6094c02140538f661ed413580670012003400880c5038600fc01487b1006a06bc0ec868f0f0a125c24e83f100ba1354029803303aa032c0c5818702de05ac0b6817f0f922ac40278347094603d4252807311e2199c46e862e80bb00240628067146e248c3a0800d0d1e00fc24e8785092e0dbc3098135137a26a425d898f0daa26ac3da826b0f6600a45608b11098a273c26085470b4229445f783f10cfe1c444bd80f516322ccc3c9805d066e0cec12482f5001a1a3c3d881af00ce00d43da83f10cfe070c062820f04d6004409081ad064e038c35f87c90d6e062c1f687dd03f200dc09181290096078c1cb87cf072a2864027815902c607ca02ec2f50f6a019c3d889f5172206bc4de8009018a083c1358b11002228dc006868f0cfa04d45e18003037602bc44f8395126e0a041418a0d006e038409189b303ce0bf43ee8a39158500a61f8878509ea03143da820f00461a3c38c899108f200a425181c9094a0ddc3178657027a)))) (q (q (ReplayFast.packedGroup 6 0x2a032c9210f4a24dc032406b92422a943d24067929a252c4828459108900fe48c803e80cb110c1e7404f977619f4027406380721e7c33e8ba280a7014c27040618e8212da022c7b90be61dfc351831c807f00e45ca802d007e0112026c04d0845017e5e186c280bb2e44445405b81c60c9c14988f500e9014e08886d0809f2e8c5dd8bbd17662ed44058ba7059e299a026c87d1451012e01383e8802329ac43e8010808b2eec1f486c3004d00de5ca8036808712145a28212807f1dbc5d6403991d21e7201bc8e9175900d65998b4880632cc43c8402f96622d22005c00b0ead00b65f787a280532fbc39f402797de11b2010c2f30165007608387a8802b0f7c497400f8dd20ce2006c32f01a1002641f85dc800f26ec3d4400589461eba001c007000600143c281b4800b00240628067001a000c2f2800f0f66001c3d88809107e12745c88b4f0c721c341db8ac1146e24dc3ff8135137a27144cf8613143623044d5854715aa250c51e8005161e284c3c780d317de2c945c887ff138a267c5e18b31168e246447488bd121e2d0c5968b1912f625b450b84971351001600787b10f6603140338005000e127450d800d000617940d78021003a1ecc00787b104de06bc033803503b203140028809000e12740068003002a070c4e086f90d060f742f2853b0d1e0314013804b09660bcc083832701c603d454a8a6110be04940be834703520b4c0b38158804f1ec40d680e30f920f74193810501ae10ec0be401d801e1ec43d980c500ce001400680030bca070c4fc8042802b000c1c9800d0ff20dda007c00d000615ac1c98376800b000c003800d0f5a128c1d28005000e000c29d87ad098e14043d981af002900163d8871910aa24d404e4003800e000c00285a50b4e18bc00740058006071441f87b3001203143da820f04d62c44003800d00ce04d45e18b4f087228dc49b849d004e25743ff89bd17de1eb450689c5133e184c4608a011356001404b801d158207642a38b910b42125c4d48a1712da273c4bd8b19166629d43c9891907a623a408388bd02ca243c4fa86af130100760038005012a20fc00181c5018a1ed410787b308720f7400684f504d614ec34787190b46167431783770e0214dc29983c3074612cc41d83650dbe069c1ee853b003a1b7c108858503dd007621a861b0cf618742c686d90d6e071c2d785ad12c1001600181c5001203143da820f146e1ecc21c89370ffe019c09a8007107e12744de89c5133e184c4ae88c113562804006802717de2d3c1358b1117862c9400287b1158200d4386854717222b540ec85a11286284c598879301a6125c4d48a1712da25ec58c8a75165a2464474801c800b1ecc06287b5041e000c0e2826b04ba1a0c41f8007087200341ee84f50a761a3c38c81a70b46167431783770a660f0c1d184b3105a04e4108843d07fa0ffc36f874b0d6e20744b085a9106204740ee84fc8007003441f800900061ec425184a5005e019c07a89910f66070c06287b5041e018c0038003094600c41fc83fb08622322001c83f001a019c3d981c3018a1ed4003853b00060a843d68027000a094c021400580120034003883f0006009c3d984970a760a8403387b504d6031410787ad094202640d78035038600143d98003107e002400680070a760a8403387b5018a083c3d684a10386264425184a5005e018a002c043066e0cec123805b09aa0754002811480071ecc0d78067107e0024006849d038603143da820f04d6001c01483e7005a19fc01884a312ba000c19b833b049203d425285fb07fe00d43da82f303ea02c402f8562800b07e401b40038012019c00680070f6620fc0d78029005a03143da83e700621274251826b006a0764107800304c206ec05782810506001407a84a50bf60ffc41a83970252038a018c0070a761eb42638518805b0f9c4c8866109460722014c7b30e1a06bc0338035076e20fc004800d092e26a4468849d06de184c4de80c50f6a09ac5888007026a2f0c5a78809146e24dc592895d142e2b543d688c112da1dcc4d58aa30b422cc43c98029001a002406287b3107e019c0e187b5041e264425180f5094a00bc0314029958207644bd8b911632034c53a8b2d123223a400e8bef004f27c4251802e803b28343d68135117a243c08381e502ca0dd2003c0290df2001c1c9800d013e2b5400e4021810e1ec413781c305e61fd419381ad008600b43e48337067605c41878319044625e200ec00d0f66001c41f8009005200743d88b25076e2b040628067146e248c3a081350d1e12744de89c5133e184c01388c11356151c5e187510c7217945f7826f105200c45c887b1101224dc5a789230e8204d44e2899f0c2623044d58a0d0e1a00d456081c503b21f844ca89f5164a14c456a896d09c6250c564897b01f628f401089710f1a2cc458d80d3133900c658785a11722202449b8b4f0e1a250c509878f01a62cc45a3891911d222f44878b43165a2c644bd8497145a25b2013c0290df2003425184c700521ecc003883f003a1ec40e2868f09ea055c252801512ee12a404582a10ade160429786b70a7a1634318867b0c2d00762b585a3094625da008c417133d001e01486f915aa0034029800717de13443a388d70bf217dc1bb400796221ecc00e87b10e1a2b040338135001203140088a37004e) (q (ReplayFast.packedGroup 6 0x22dc17182c10e720a8c16181f10162292c020843d02b201fc27081691316025c02a805d1352023a006c7b5161e250431c83af1426007c560888d1312278448c845500321e7c016841f004e02845d98bb51016003437785b50a4d00665a789e71369003600487b3035e1e9445d88e514c20062003c08300ce1eb419387a901c627a40ae89210f4a005c221893700221d0451b8a010c2623044d58a0d137a01ac0528065026a165420080630f5e1eac29d83dd00562d3c5d180090f662b5438682f3000e28c40238041134a016c14d8113172200f45928497135217544c5833d0132034c3cd802d001a0d04017400d8f521eb4003804709fe06bc3868b4f174600341e5849f161e00d2017c3e9004e02844ab891910e200bc31c8b2d16222622032c7af092e1e9a02ec0090e1a2d3c04180670f5a0c9c5d1820f026e2acc592807716220172031c7af0f4a1eac03387ad0106018c03687b280c71ebc3c087ab0f4a0f743d4862d0f4e03d41ec83770002019c46f802b010600243d683270f52038c4f4815d0f660bcc0d7801d025201cc0108483032229f403c88b5025e04cc076830305360c1c14180b90019015619e809100f624644ab80a101322cb4069879b0136107c04e8bb7004a222a006c7ad0f52038c193800d007a2132015c02b0f65013e3a6808680571ebc3c287ab00ce1eb43d28017015200743d480090e1a24843a08443126e004430988c1001626f4035808b080e28340528a37026a1654200805516221ed40158ba31722029c25289a9009e175403e8ac1013e259420489cf014601ec1e989f500ca1b4c56a806280db14ec09f8141092e01b400687a681531ebc24b87a680571eac3d987a50152019c3d680830f52043c17987a50efe0f7c00482670f5e015431688df0f4e083c07a8007008e00aa054c0550f69018e242804300c5029e24b87ae80bf115402f40a580220ada051cb250131019e3d28aab0f55017604f8a1310e2246422a898b13122cb448889b50f3e00b402e841e806b262401a404b81a6246402540639386017a00ac4a50946005202fc9b50f3e00b41f4805d804e017402f406190e200b448c806107d1012e4ab8039005300a4050804a80c3255c0508026806b2cb401a891912ae018c016841f004e028402f89c900ce222a026c741009a018202fcbbd00bd00a65dd802881432eec02f409f959625fa04ecbc30e3d00b65e1802c81372f0c36b4031947a00c204cc7750061025e51e878c812b1dd43c740938d9a2c6a048c997163500ae01587a8811f0e343d9402180421ea202ac0550f5d022e00887bc810f1ddc043401b8ed6006a044c2850fad021e33187170e6d02163da87510fc9005e3d5801715561e9200bc7af0f6602143d387ad010e0bcc0248016810f02143d484910f4d02163d6849d0241020e04187aa80872c940214083818a1eba040c3dd0f4901f60d7807c80ff28343d68165068e023c07d407d936e074c0b240118022018201dc0090f4a26dc0b28169031210f401d40778f4a0ebc2358a1106262a72004c0090f6501b61cb83dd0e89014e592805280cf0904488400d8f5207340ff40098f6200242ba87ab0ea21ebc0b987a50a760ebc336800d122e100c0e583630d1900263d7849d0f5e157c3d2800d122e1ebc3d5853b00ce28fc03680750f621ed403e800900ed01f63d48007008e031408787c880ef050409f88810602083c3d482f3000e011c3e481930302291c0c587190d1e060a03ac3dd0ccd01b63d287ab15561eb2033c7af093a1ebc2af87b1001a1eac3da87a50f5e019c55587ad0a76245c1ee895b072e01b2038c7810e8e128c46a406d827e050410787a905e6001c02381ff0f92044c347844b0326062c523831500e1019e3d780c50f55013e3d780050f0a0052006c7ab001a03143d7400981fa002201fc1350f4d0096488818f00f9006e263851108e60c5a006c00d107e1eba006c7b30f4a1eac3d7800d07ba0e4c3d885750ea21e9433683af0e32006c03a86b3039e119427288550c2a1d241b384a880371ec43d2836b03320bda006c00d093a1eba006c7a50f52006c3d587b1001a1eba00dc01b0f6a009419f820f05dd00963d587ad12ba1e9200dc7af003612743d4401b8f56006c3d287b1001b125c3d384a1094a128c2c3849d0e321a643a388db11c60cbc3d682f301c620cc1ee83d911be0ddc01289e90ada064400686b6803700fc00d855e807f12743d4401b8f4a1ec400d815b13ea01fc24b89a916222afc490874100da021424e89bd009a24ec3b687ab097604d44ff8627155e151c2d08b4f0f4a110c56a867d178604844ae8b91126e28340e889cf00ee034c51b8abf124226f40e88ac915ba2c443d881a100ce2c6c03e807b007d006e3d287b100fe2e445d1813512421d044fa806d010a2f0c58887ab157e128424b849d0946129454f89a906de26f449b88a1003624ec22180150c4e1db40e88b4f155e2b244e7854712fe236403b80d312ba28340278b1913b628dc2ea404f80f624644ab879f005a0fa401386c3009e2c94596407f8f561eb44ae87a480cf24843d28997139a019c2ea407d8da6277a03dc481006901de592803080a728ec02989c280eb1ec4336869b0d3a0ce442a8a9080371e942218937124227fc00882e88033006400d83d680df1294004406d810a) (ReplayFast.packedGroup 5 0x1c3429d8b91092e20fc25286f3004e262c00b800d1472007435b82950ccd00763d681cd003900c63d7883f006100763d6832701c60bcc00481ad000e1d4c3e482a50226258c01e831906360d140b8801d0f9d00c651b89210e82002401287b3011224dc3d28443002202f44d58a01169e00a43d78081164a25d456a802d000e19f43868abb092e26f40358013004e28c44c5802f17220032017c0070d1e1e943d7853b001221fc2d982b104f226b2006c33d158226cc049800c805b001c4f8802b89a201c2014c7a9093a1eba012c7a515561ebc2528024803f1ed401488530f6a1d44003868f09ea1e941d7853b0e5e2554403843f003e0cc4220817d0fa6083451988488053001c34784f50f4a1ed41d7853b0e5e2554403843f08ba11040be86351091009601480250f5a1ecc3d7811f024100a624e87ae804f28343d389a9026a1752009c011141a1eb4009803f12d900963d287af0f6a24e43da8751000e0e4c32587a507ba13d41d7853b09520ce43ca80250ade19c4355860d0662139420685b503360674293811d123900963d287b5075e0214553401f8f6a1d440bd4019807200dc00c401d916e03a200cc02d0142009c20f878707d1005e19e80310032034c588879b0c720182006c07b123200c459680d3004a00e401b8028800f020c003833f0f5e020c003829100122a343d94007800e12743d74007800e1eac3d787b300ce1eb4041806d0f49001e03389210f4a005c221893700221d0451b8a010c2623044d587a9141a26f403580a500ca04d42ca840100c61ebc3d5802b169e020c5d180090f662b543868a31001a0d0424b89a90baa262c19e801f00121ecc38680670f5a248400b89370f4a110c3d48a0d137a01ac0528a3700ca04d42ca87410022184c46089ab15aa28c43d78083000e00ac0068497135217544c5833d0682007419b817702e228042008063169e0c9c5d18b91005e099c47789a5050207e411a8051051d00be00c8b110c720254069879b005a0fa401380a112ae24645928870803f1ed458789410c7226244d9809513c21b4c48c891100bd006619e8989014601ec025400d80ce248400b89370f4a110c3d48a0d137a01ac0528a3700ca04d42ca87410022184c46089ab15aa28c400487b30e1a001c1cb8a010802018c3d787ab0a760f740158b4f1746003403387ad1242005c49b87a508861ea450689bd00d6029451b8065026a16543a080110c2623044d58ad51462002401587b3035e0bcc386800702ee05c41cb8a010802018c3d787ab0a760f745a780e301060c9c5d1820f0b261f5c4b183d1172227d4592868306360c6447787cf1206))) (q (q (ReplayFast.packedGroup 4 0x1c3478015002e1ea400980090f66099c022801d0e02125c3d380f50a7601d454981af0672003c000818b0fba07dc010401d802600243d981af0e1a2b544908017137a01343a080bd0c26002c3d4806b126e1e94221808b080e1dcc3d7800d0f0a001c00a8ac1128628343d68b910cfa29441f3853b092e1e9c4d4813508f6223419e801d099a133c48f847d04f62c44019803b146e028c4c4802700f626cc1e986d300a600644fa8042803b1ebc0068785000e125c3d380130012099c3d981af0f4a005400b87a9008a14ec07a8a9300ea00743d28a9311fd007613d837710ba00040104017893a1eba009c7af001a1e941f387b50cba007a006c7af018a1e94555800c802310942158544801b1ebc3d283dd0f5e00443d7849d0f5a00343d981208023125c3d3400d80121ecc38680070f5e1e9400e8a3f004a00a451b8b4f12421d0449b8443157600444de80bd140201ac00989ab0802125c013809f15aa262c59280070f5e13d4347867d172200243d2800d002e1c640178a390d6e1ca42dd85bd0e421d2c17b4025894a00aa00ec7af0abe002401287b301122d3c133820f005206bc40287af010221341e88283164a00c456a8a3712421d0449b87a50886004405e89ab000e1cb44de806b002628c450089750f5e00b4347867d0012) (ReplayFast.packedGroup 3 0x11f425284a106ee003c039800103161f74241806900ae01640af80dd0119002e00687af000a1e941f3853b12b600343d784a3094a23c43d2853b009e001c1f3867f1526152c526891f06ee19640118333002100163d784a50f4a1ebc0068785000e1a3c00a8ac115aa005c3d489bd00d624dc49084430116250c00980090f661c340268741017a184c00584070ee6001426784cd08fa2c44509891f092e1e9c09a8a0d135211ec44680a31722262403d83d3003a1ca413381af09ea14ec027867d14a20f9c00785fb031619643ee851d03fa28dc01389b30da6014c00c89f5008500163d784a5000a1e943d7800d0f0a)) (q (ReplayFast.packedGroup 2 0x1ebc001849d0f5100063d587b3002e1ea43d7800d0002001402487a50f0a001c24b87a707ce00240d7828513320e5c15740058f4a0f8c00384a3123e23e400d8377066217c408040018152004c003800d008a083c00482670f6606bc3d7800b099a133c48f89170f5a005c3d4800502ea1a3c3c287a5002a) (ReplayFast.packedGroup 1 0xf56000c3d98abb000a000419f8001000a1ea4003800903620b7c2024007846e1e9a002c7af0f72134403780068007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82000804000000008008000000000000090084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82000804000000008008000000000000090084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82000804000000008008000000000000090084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 103, 159, 171, 206, 215, 229, 235] 0x82000804000000008008000000000000090084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
