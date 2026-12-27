import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23dc738b7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12681c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb1d5c2b6)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xd219431825) (leaf 0x132834)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3205404805)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf35df258)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xc958b240)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x11e635270)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x2023fc788c1)) (.fork (leaf 0x19226444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x129822)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xbc5712e0)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x111e1c268)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc21742884d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xfc5f125c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3246)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x10c177) (leaf 0x129e4c276)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 7 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023e46c879)) (.fork (leaf 0x12e23c44887) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb7567236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10c611420)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13225c0c817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd0599244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x102175) (leaf 0x13a8c4)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xc3)) (.fork (leaf 0x19a2b446885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xee5d53a8)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc257d23c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11762726c)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x202384608a1)) (.fork (leaf 0x1422744a88d) (leaf 0x15787e))) (.fork (.fork (leaf 0xc216428821) (leaf 0x102dfe260)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xd95ab354)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca)) (leaf 0x1e23b474871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 9 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 5 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3043085109211421841802) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xdfdb836e)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb45612c0)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10a60d264)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x12223c0880f)) (.fork (leaf 0x13225442815) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf55e33c4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xccd92242)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x139842)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x4c018)) (.fork (leaf 0x19623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12a824)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbf57723a)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x114621440)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19231444885)) (.fork (leaf 0x1b62744d81b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xff5f725e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xd75a7248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c6514a0)) (leaf 0x3d83f0780ed1d43906606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 19 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 11 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 35 4 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x19226444885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xe5dc4250)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11c808)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x10e615428)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe21a418829)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e82c)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd2d9e33a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13b846)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x7f07e)) (.fork (leaf 0x14224447889) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf0dda3b2)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xc5d84306)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0x10716f) (leaf 0x11ae2e26e)) (leaf 0x20238450861)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b5))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x105e04262)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x13165b27a)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 18 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdedb636a)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11a804)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10960b264)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x9a11406805)) (.fork (leaf 0x16a2744c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf45e13c0)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xcb58f240)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x11f637270)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x2023c4708c1)) (.fork (leaf 0x110189) (leaf 0x1458da))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe9dcc252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x11d80a)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11361f43c)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b634c2d853)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12f8ae)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd65a5246)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13c848)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 10 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x14e25c47887) (leaf 0x142854))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe45c124e)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xb8d6a2d2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10d613424)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd1d9c336)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x125643274)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x73)) (.fork (leaf 0x13e23c4580f) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xefdd8256)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc3d802fe)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13783e)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x158880))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1318b2)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x12589a)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x102a03) (leaf 0x13065927a)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023e47a879)) (.fork (leaf 0x3105209411822042804) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe0dba372)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb65652c8)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x133836)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12d8aa)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xced96242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12263d272)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xecdd23a2)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc157b2f4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x115623444)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744d88d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1308b0)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xd85a9350)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12d6534a4)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 11 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x19222442809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe218428849) (leaf 0xe75c7250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbb56f2dc)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10fe18268)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1b22644a819) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd45a1246)) (leaf 0x1111b3)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x128e4a276)) (leaf 0x3d03e0780e91cc39064068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf1ddc3b6)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc7d8830e)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x138840)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x119882)) (.fork (leaf 0x1be2844f88f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x106e06262)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13365f27c)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩,(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde5b524c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb2d5e2ba)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea19431845) (leaf 0x108e0a264)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x9211404805)) (.fork (leaf 0x16a25449885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf3de03be)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xca58d240)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x11ee36270)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023e4788c1)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xe8dca252)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xbd5732e4)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x112e1e26a)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xfcdf225c)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd5da4246)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x12a64d276)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x18e23c44887) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe35bf24e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb8569236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x10ce12422)) (leaf 0x1151d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc216410819)) (.fork (leaf 0x1ae2644b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xd159b244)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x124e42274)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x6604c)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12b826)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc357f2fc)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x11862926c)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x103e00260)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xd9dac356)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x12fe5827a)) (leaf 0x2023c474871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 26 4 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 11 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [116, 128, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x113183) (leaf 0x140850))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb55632c4)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10ae0e264)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a25442815) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf5de43c6)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xcdd94242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12163b272)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x54028)) (.fork (leaf 0x19626c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xec5d1254)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc057923a)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x114e22442)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b23244c889)) (.fork (leaf 0x11519b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1005f925e)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xd7da834e)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12ce524a2)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 1 4 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 11 3 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1922a444885) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe65c5250)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xbad6e238)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1348b8)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13225c4a889) (leaf 0x151872))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x123896)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276)) (leaf 0x1f23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1a62cc4a893) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf15db3b4)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc6d8630a)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x11be3026e)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106605262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b42e83d) (leaf 0x13e84c)) (leaf 0x1141f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 18 5 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 6 4 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [54, 46, 30] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xb3d60234)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x109e0c264)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1322240c809)) (.fork (leaf 0x13a2644a815) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf4de23c2)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x121812)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11fe38270)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x114201)) (.fork (leaf 0x13623c4688b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xeadce252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xbe57523a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x113e2043e)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce38c33863)) (.fork (leaf 0x13a26c4981b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xfe5f525e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x124818)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x12be50278)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(bitC h 63 1 3 (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x110a1f)) (.fork (leaf 0x19224444885) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1288a0)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb9d6c2d6)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x10de14426)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c628c31823)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xf95eb25a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xd259d338)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x126645274)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x7c078)) (.fork (leaf 0x15e27c4780f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf05d93b0)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xc4581300)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x119e2c26e)) (leaf 0x2023846e861)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1a2334648c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x105603262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0xdb5af24a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x130e5a27a)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f23d46c879)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12789e)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x11b806)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10be10266)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1322540c815)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf75e725a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x122814)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12363f272)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x60040)) (.fork (leaf 0x15a27446885) (leaf 0x1478de))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xeddd4254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11e88c)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x11662526c)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822e450899)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x101dfc260)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xd8daa352)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12de544a6)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 35 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1922a44c889) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xe7dc8250)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xbbd702de)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x110e1a268)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x19231c24847)) (.fork (leaf 0x1b22844c819) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd4da2246)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x101177) (leaf 0x12964b276)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc216424819) (leaf 0x12c828)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x120810)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x11de34270)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e27c4d88f) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x107607262)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdd5b324a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x133e6027c)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12689c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb255d2b8)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xda19431825) (leaf 0x108609264)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x5209404805)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xf3de0258)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc9d8c240)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x11e635468)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x2023fc708c1)) (.fork (leaf 0x1922a444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1298a2)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xbcd722e2)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1358ba)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xe21b42884d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xfc5f13e0)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd55a3344)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x129e4c496)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(prev h 31 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x14e23c44887) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe2dbe24e)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xb7d68236)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10ce12266)) (leaf 0x3b03806c8d61a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x16e25c1b817)) (.fork (leaf 0x16e2644b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf7de83ce)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x10a175) (leaf 0x124641274)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x64048)) (.fork (leaf 0x15a2344280d) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xc2d7e23c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x117e2826c)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x1035ff260)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xd9dac248)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12f65727a)) (leaf 0x2023c476871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 4 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 20 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3043085109211421842083) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb4d622c2)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10a60d418)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16a2744a885) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf5de4258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120e3a272)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x4e01c)) (.fork (leaf 0x15626c4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xbfd7823a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x114e2226a)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x16a2944a885)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xffdf825e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xd7da8248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12ce52278)) (leaf 0x1131ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x13222442809) (leaf 0x143856))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe5dc4386)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x11c888)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x134838)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xfa1d41e835)) (.fork (leaf 0x1422644b895) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfa5ed25c)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x123816)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13b8c6)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1a626c4a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf15db256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc6585308)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11b62f26e)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c237c6e8db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x105e04406)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x13165b4b4)) (leaf 0x3e83f07c0f51e43906a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(prev h 36 7 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x112a23)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b724c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11a884)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10960b414)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11e21c07807)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xf4de2258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xcbd90240)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11f63746c)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x115189) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea5cd252)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x11d88a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x113e2026a)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca38c32863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x154878))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xfddf425e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13c8c8)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(conC h 8 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 7 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x19222443885) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x128820)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xb956b2d4)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10de14266)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf8dea3d2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd259d244)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x125e44274)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xf3)) (.fork (leaf 0x15e23c4580f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf05d9256)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xc458123c)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1378be)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc608bf)) (.fork (leaf 0x1ba2744a88d) (leaf 0x158900))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x104e02262)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xdadae24a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1306594b0)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 5 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 12 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 36 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f23d474879)) (.fork (leaf 0x3105209411821441004) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12781e)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xb6d662ca)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1338b6)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1a624c29813)) (.fork (leaf 0x13225c49817) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf6de625a)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcf597242)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x122e3e272)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x5d03a)) (.fork (leaf 0x15a2744888d) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xed5d3254)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x11e80c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1368bc)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3345688d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1015fb260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12de54278)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 2 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1922a448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214424811) (leaf 0xe75c738c)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xbbd70238)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x110619268)) (leaf 0x1c23744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x14226444819) (leaf 0x152874))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xfb5ef3dc)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd45a1340)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x128e4a492)) (leaf 0x1131e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a626c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf25dd3b8)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc8589310)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x11d633270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb0559232)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x106e0640a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x13365f4bc)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 3 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 10 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 34 4 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 18 7 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 31 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdedb624c)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb355f2bc)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xea19431825) (leaf 0x108e0a412)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11221404805)) (.fork (leaf 0x13a2644a885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf45e1258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xcad8e240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x11ee3646a)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x2023e4708c1)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe95cb252)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbdd742e6)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x11361f26a)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12f82e)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd5da4346)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x12a64d498)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(prev h 31 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18e23c43883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb85692d0)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10d613266)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x14226410819)) (.fork (leaf 0x16e25c49817) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf85e93d0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xd1d9c244)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x124e42482)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x70060)) (.fork (leaf 0x15a2744680d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12b8a6)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xc3d8023c)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x118e2a26c)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1422744681d) (leaf 0x18c711620))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x131832)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x12581a)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe584ae)) (leaf 0x2023c468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 5 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x115183) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb5d642c6)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ae0e41a)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e23c2780f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12d82a)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x121e3c272)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x5602c)) (.fork (leaf 0x1962ac4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xecdd2254)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc0d7a2f2)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d232454889)) (.fork (leaf 0x1422744d895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x130830)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xd85a9248)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12d653278)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15222442809) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe6dc6250)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xbb56f238)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10f617268)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x820fc1e83b)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfadee3da)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd3da0246)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x128649490)) (leaf 0x1f23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1a626c4b893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf1ddc256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc758730c)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x11c63126e)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x119802)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bb))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x106605408)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13e8cc)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 2 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdfdb824c)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xb4561234)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x109e0c416)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2644a885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf55e3258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x121892)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11fe3846e)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x42004)) (.fork (leaf 0x15623c45883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbed7623a)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11462126a)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1d638c35863)) (.fork (leaf 0x1b62744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10115f) (leaf 0xfedf625e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0x124898)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12c651278)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 31 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15226444885) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe55c3250)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xba56d2d8)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x10e615266)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x15229c14827)) (.fork (leaf 0x16e25c43817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf95eb3d4)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd2d9e244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x126e46274)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x7e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf0dda256)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xc4d82302)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11a62d26e)) (leaf 0x20238468861)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1c2364688c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x105603404)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xdb5af35c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x130e5a4b2)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 20 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x2023e474879)) (.fork (leaf 0x11e22443883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe1dbc24e)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11b886)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10c611266)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2644b887) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf75e73cc)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x122894)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x13a844)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x43)) (.fork (leaf 0x19a27446885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee5d5254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc1d7c23c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x116e2626c)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c236450899)) (.fork (leaf 0x1ba2744d895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217428821) (leaf 0x1025fd260)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xd95ab248)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13d84a)) (leaf 0x2023c477871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 20 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 5 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [119, 128, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15226444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe218428811) (leaf 0xe7dc838e)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbc571238)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11161b268)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x19a32c2684b)) (.fork (leaf 0x1b226444819) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xfbdf03de)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd4da2342)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x108177) (leaf 0x12964b494)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x10a20c02803)) (.fork (leaf 0x1a62cc49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12c8a8)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x120890)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x11de34466)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb155b2b4)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10760740c)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdd5b3364)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x133e604be)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 3 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 10 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 31 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25da759cea51d653aa67528ea912c93a967528e7712a13a967528eab1d4224ec49e89311266248c4878909110e242a759ceb31d523ab47588d0d1cf227fc68289df13fa27a44f3896512ee261c4cb89ad138e269c4d4899d133e26544c2897512c6256c4ae80db09ba214a682ceb11d4a39dc7548ead1cf234347518d051d4e26ac49d89c512a227844b289c112ee269c4c389969d633ac468689989d633ac473c89889d633ab475889789d5b3aa475689689d533aa473b89529d533a9475489409d4b3aac75289249d57247473a891e9d4f273c75389cc9d673acc6868e791d623ab473b8ea913c627944e689cf1d46271468289ab133226244bc896912a624fc753c931111a24ca682c9cf139a267444e899e9d47273c4e689b3114226d2759ceb31d5a3ac46868e791cee3a944e489cb136626d4751895312d225e44c48999135626b44ce899f132e261c4bb896512a23414492893b126224cc05484b510a1341648e8d05123d3a8e7548ea5127e250449989251b72247a759ceb31a1a39e47588ead1cee3aa47528ea1135e26c44ce8999131225e44b3896912b6254c49f89411262249c0108909121d3ab673b8ead12a939de4a48e7712953ace6868eb3133534364c68e81131d3ace73c8eb3131539e64be8e7912fd3ace7588eb312f53ac67588ead12d625b44ad8955129234344a54eb39d663ac44b74eb39d663a8c4ac4eb39d663a9c4a34eb39d663aac4974eb39d663abc48d4eb399f633e44834eb19d463ab44ab4ea39d4e3a8c4a24ea79d563a9c4964eab9d5e3aac48c4eaf99f233dc4824ead9d463aa44a14ea39d4e3a8c4954ea79d563a9c48b4eab99ee33d44814ea99d463a944944ea39d4e3a8c48a4ea799ea33cc4804ea59d463a844894ea399e633c447f4ea199e233bc47e4e9d9d3a32e274fccb71d3b21a465a4e919d222e7274dce9117353a667488b989d2f3a445cb4e959d222e52749cb931d23217c5c84e8f8012233c0054e8d801223340054e8b8012232c0054e89800a23240034e87800a231c0034e85800a23140034e83801222b40054e81800a226c0034e7f8002225c0014e7d800222540014e7b8002224c0014e79800222440014e778002223c0014e758002222c0014e7390d6218443e4e7190d2217c43d4e6f90c221ac43c4e6d90be21a443b4e6b8f8e002a734c7c50015399e3e1800a9ccb1f040054e638f7e002a730c7bd0015397e3ce800a9cbb1e6c0054e5b8f32002a72cc7970015395e3ca800a9cab1e4c0054e538f22002a728c78d0015393e3c5800a9c9b002c3c480089c97002c3c380089c93002c3c280089c8f002c3c180089c8b002c3c080089c87002c3bf80089c831cc40034e3f8e5e001a71ec72d000d38ee39580069c731ca40034e378e4e001a71ac6f7000d38ce37a80069c631bcc0034e2f8de2001a716c6ef000d38ae37680069c531bac0034e278dd2001a712c6e5000d388e37180069c431b840034e1f8dbe001a70ec6dd000d386e36d80069c331b640034e17800e1b5c0024e15800e1b540024e13800e1b4c0024e11800e1b440024e0f800e1b3c0024e0d800e1b340024e0b8d66000a704c6b10005381e35780029c0b1ab40014e038b3e000a700c59d000537fe2cd80029bfb16640014dfb8a42002a6fcc51f001537de28e800a9beb146c0054df38a32002a6f8c517001537be28080029bdb13fc0014deb89fa000a6f4c4fb0005379e27c80029bcb11fc0034de388fa001a6f0c47b000d377e23c80069bbb11dc0034ddb88ea001a6ecc473000d375e23880029bab000c23780009ba7000c23680009ba3000c23580009b9f000c23480009b9b115c0014dcb88aa000a6e4c4530005371e22880029b8b113c0014dc3889a000a6e0c429000536fe21380029b7b10940014dbb8846000a6dcc421000536de20f80029b6b0d0c0044db3868200226d8c33f001136be19e80089b5b0cec0044dab867200226d4c31d0011369e18d80089b4b0c640044da3862e00226d0c3150011367e18980089b3b0c440044d9b861e00226ccc30d0011365e18580089b2b0c1c0044d93860a00226c8c3030011363e18080089b1b0bfc0044d8b80120bf40054d8980120bec0054d8780120be40054d8580120bdc0054d8380120bd40054d8180120bcc0054d7f853600126bec299000935ee14b80049af30a540024d77852600126bac291000935ce14780049ae30a340024d6f84c600126b6c261000935ae12f80049ad309740024d6784b600126b2c2590009358e12b80049ac309540024d5f84a200126aec24f0009356e12680049ab3092c0024d57849200126aac005048e001a6a9c005048a001a6a8c0050486001a6a7c2250001353611180009a9708840004d4982ce00026a3c165000135160b180009a8705840004d4182be000269fc109001134f608380089a7704140044d398206002269bc101001134d607f80089a6703f40044d3181f60022697c0e1000134b606f80009a5701f40024d2980f60012693c0790009349603b80049a4701d40024d2180e6001268fc0710009347603780049a3701b40024d1980d6000268bc0690001345603380009a27000403280029a23017c0004d0f80ba0002686c05b0001342e02c80009a13015c0004d0780aa0002682c03b0001340e01c80009a0300dc0004cff806a) (ReplayFast.packedGroup 6 0x1fbc2e54da59d1a36947398bb11cd62ef45f08bd317da2fa46008bfd1e523c9c60e8c1b184e30946188c2f1ffe40046228c431fd23fac62c8c5718ca31846398c6f18f1404643783dd2009403e38e900d8512218a805c19b10b1402642b87ab0f46156c739858d1cc61652803c84f1112400a802c3f710dd400e016884e9dc3219443186531dc13fee7fd8c369ff33fe464350019ff630e27ffcffb18753ff67fc8c889ff730cc7438c349ff3320c7468c849fef21bc438840707ee0d347eb4ff39fe621527facfd51cde16bc2e94ff39da222c40a54ff190da215c2d185290f6616347de88229fdf0e0c1c0814c9fdb0ae415082ec9f3b3e746254feb9f3a31327f4cf9d189d3f9e16c8401071d3f9662d82c518b93f8e6518369194936361c5838f1b1a3f5a7f0c2a704a5389642984ed09e238946ec8e6e9fbf21bc15083dd07ed3f762668fc31f1e3a1c7364fdb9d160c227a7cf4f0a0a030a7ecc85309a21cd42784fd786ba0d547384fd58906125c7374fd39eaa200c3fc885910e207047994fd1834621627e7c73f10de0acc4324fcd9d0a0e5c1294fcb90aa0cbc0a54fc98402218a7ccc871080a3e641ae8e709f8f1ecc3da8fc5829621527e1c0d510b53f0642e85050c813efe2d185ab1da13ef63f7886f06a60fda7ddc5410bae39cc3f585d09f730e4c458838e9f6f219c11882ea9f6b217428688470c813ece433850d108e1ce435d87729f63215c2c685951cc61f3c7394faf84ee09b47364fad84fa218a7d5c27504d239b27d4c3df10dd3e9e42e883f1f4b185c3234d6190e235846b184089f471c7438d80c29f43164442b4f9f8a8604b442c4f9d988e3a246244f9b86520c227ccc4051b5e10227cbc82910d93e5639c873b10de3e4e1a882169e7f3cfc0c285ca9f231d347374f8f8e6a1cf47374e0b90aa043408c8ed09c0721c441d88391c06382c43a4f8d907221c27c4c7151f113e2e41388f510453e2638d872110c608e41734f879a363dec6ad82e69c7721c441a8e3b10753e1642a8147029234c47c1cda31ce13e0622f86a09eff1c2437f8e6e9efb010c21b884e9ef734141738d6b1ae239b27bcc855066e01340a34f77847a0e2a7bacdad1b660e427b9c0eb0a12214a7b8c39111860e327b7c8590bea17bc2d78f6d9c5e39ba7b5c7431cdd3da642c85ad0a9617d27b3cec11e7e060c2e54f658a8239ca7b1c4a70be53d863d187ab1ce53d7e0db81c31db13d762b5856f1ce53d6e42e816b01de22dc0ed4f5990ce1d0c39987789eaf1b1c12088669eab20143fe8859076e21c27a9c32f066221547a8c43d0abd3d3e079851510cd3d3643382e71e970aac15488531e9311944324f478a6614947394f4590a200fc04380ba9e870a041458f418eea219a79fc53510ad3cf602688629e77102c4384f399d1a39c279bc27304ce39b279ac851008a014c427848f09813cce20488709e63123c2e54f2f8c822172796c20310c53cae6768cfc9d8b3b146094f299d8a3042793cec5181d3c967628c0c9cfb39f456a4f239cfa2b4a790ce7d15a13c7e73e8ace9e3b39f45664f1b9cfa2b2a759ceb314c53abe7578a4c9e333abc5254f179d5e292278aceaf148d3c4e7578a449cf739ec5134f119cf62892787ce7b14453c3673d8a209e1739ec50f4eb19d622852784ceb114253ab675689f69e0f3ab44fa4ea99d5226fa782cea913793b0e76189a29e073b0c4d04d0d9a1a264a780cd0d132139e673c89829dff39e44c04ea59d4a25ca75ecebd12c13bf675e895e9cef39dc4a74efb9cee2532755ceab12453be675589209d433a844884ef79d42243a77accef11f53bce43587f29de3218434c4eef90d616d2776c86108253bae43084109dd321a41dd4ee790d20ee2772c869073d3b8e42f81f89dc3217c0f74edf90ce1dcc3ba8e2311e639ba76ec86706ee0ff41774edb90ce21c415e8409080e358c1bb82ee9db3191c42e4ed78066213a76ac1a110b13b4e29485ca9da3054442a4ecf8a7a151c7394ecd90c6077411681fc9d97218c36086cb10ca3b260ee81fc9d8f0d6c1b18e709d8b302473f8c0a9cfb2b1c73e8ac89a0b0ba44334eb19d5a27ec7588d049d7f027c05088591cda12c47428e6e9d5b3aa47568ebe9d633ab475889c69d533b0c75489a49d5b3aa475689a89d8726744cf8ec19d82214c246849510a2022c4274ec1811e0214427849110a13afe4e189db13ba3a8c4de4ea99d5234344ca4ea99d5239e44c24ea99d4a3aa44ba4ea59d7a3a944b14ebd92b6257475bceb710a6119c42b4eb780c6213c23188569d673abc7598a4e9d5f29047418a429d673acc7588ead147a28ac5168ebb1d5e277c4e289c7136626d44d3899d133e029c25988509d5f39ec7598ea51d5239e47568d0d147a3aec51f8a271d72284c4fc8eaf12c625d475b8985132a26a275dca2d1456273445389ce9d7328b45158a011156280a75bcea51d5239e46868a2d145627e44fd89e713d2276c4e18eaf12c625d44c28995134a26744cf80d709ae214a757c9e913ce28b4515895b12ba036426c88529d6739ec7598a289cf7286c73d8a1c9d673acc7568eb1142e28645008a031d5e269c4e38d0513f23ad64f388a913d1341668289de9d5f280c500899d113e267a758cead1d6226b2756cead1a1a265a756cead1cf2261a756cea91d5a)) (q (ReplayFast.packedGroup 6 0x335c7fd8ccf1882331c7ce8cbf18aa3a7c62f8caf18da329c63b8c9f18fe325c7fc8c8ea23f43f442e50879cd6398c118824110ca215c23290c50472218c88a864d225e0b7488490870a0a214439a885708ca21bc42d886d0e3a3a3c411882520ae447c7c78e811f5e0f8c802912d069a0e047f8853510aa3fd401f9128a27700c489cc013226f0034439513590aa00fc86dc151028e447619390aca26743943d990eca25f44bc42b5123807e051a87dc097013621ca897d0c7225e43ec731823110ca21bc735824108ca431415682ed10b608e44319111109e448c82b9121221221b47ad9133223a436c42a4f458a52157a88ed11d0a0a3d12899c85b0ae621bc2e585cf1da615f48828855223a141489888591ebe44941f18d7b035144c639a886d0b5e3e3c7bf88031f2d3d6e3058f5b10a944be437910f10a544b60d7885aa247448c42d512b80fe022485b512590a200fc85851239cd6398c1208231224621948928fcf218a119442b51259cd6398c12082310472218c8919111109e43ec884886d1cd221bc43290c71cce3a3c176885721fa22e4232885d200a436c2828383069a0e0442a8851007e449403f8089216e4164894c859224f42b480d51258a0a43ec824512390de443c429512189c2138c8624f5b8c0e18347ad8850a23f3d5440187f910b221c41ef81c1200a0ddc79d511da1fa217286dce6310de417487e885ca23712042e75109a21221ba88cc5f310b1417682e8856a22f219432884610d4d44268848853221f06c442d505d8b464172884d1091cd2398c118886510de443c4288e6b048208e44319111109e4454329911721fa217487d90c71cce41a442b857308ca216c86288b91f9e138c176911910b217e488d86470b4615f442a903d065e444c1ec8fed21b5446e42b862b0c2e163443885291fda444c42a51199ad6216c42b80931cda42dc15d8d7b213e18ac851858d035214a40c38855007e3f2a88bc2a701123f3288ac8650d561394353511390a200fc8348d6b20f54446432845f0ca21a9a887c86f0a0a43f442e510d9d1239ba882c5b102f62162884d1092209442e66183ab1989442614088510a0a21bc87e885ca20f136426d90c4a20b216c42981b110dd440e6718ce4a2030ea41ea50ff8cca197481550fd835a216a87dc0f50a1e217287cccc31eaa331287bccbb20ae32f2876d0ed10a943d6436828107a143ce2618850a1e3046c08b8872a1df13a427390c4a1db42b40a750eb823a04ac7384e759cea21d2874c9b3094626d26cbc38f1b2e0e2a873ca650a86299a872c331066a21b43da8862a1c7219435288ed0d45438613e804d2091437e20c884ea1bb06e40db81bb10e221643fd90d6a1b721c468e90d69e5b07fc4428f2ca1b339dc75e50d7907621c286acb9f0cb62e82869cbb1176607cc0fb8872a1a3194442750cda19a0a8415390b71cda433e1328d04a19b0bac1738271216d432e24c84a11cdd431e863886ea1931fec41e50c7a18e214c0d8885aa18f143442e885b035a21ba862c6a510c9427e41b8870a147428c84f50c38a0a214a860c8550a5610d42af50bf871e0e2c6d78d971ce142f63618772a177219410d8889043d42e630b885b02e621627a4c35106a63d242c650b785720af473650198a5e4062858d0b110a142d642880ef216742747d590b1a0f6027405e50af90aa10f43d9855e9ea70cb47a98862a15b049408c8e70a15716442c68e671e8d41ee42890692092226483d50a990da17e48438859214f0ea41e850a58d121a4c43a50a38386216a79ac4c11e6a110443150a1837e071c42e909f8c32216284ec851012601fc062509b90a200f404880bea1330a7c15c82eea12f033c7e18e6ca12b219c3bb8e270ee5424e30f861710b204640bb8fd0a123047c0918872a11f213c20e88d108354236428803f00fe02fa68ecd1d100e2162845c85902f60682844c21710c9421e302860710a20a0443650858c063b4a841c12f1ce1420627a8852a0ff214421e871b09813e6e1ca81e31f3541f603f907b811239b283cc86f07ca216a83bc50d20eb0bb443350738502219a838c82b10d934767aa83b110d935d626388509ab7356c6ba8d1d1cd941be42c906702f6216a836c86d0e3a4132835c82310d941a642880bd11020302833c19f10b1419630b885910b605ec0cf506387a221b2830c52910a9417e42c8d211a36067a82ec5290b19416e43281e7042d4166438883f0ff6185c41d505787361fbc436505590ca08b4829c1dd042d4146432821911820872827c7050df639ba826c86d0f5e208a825ce4b1c860da481c8870a09302ec428504783fa218a822c85309e6236427a504390ae214c81b887509de37242c750418fae1f54739503f90ce1dcc3ba87370e9239ba81ec3990736172a81dc19d10b140e63ec87db1ce53d9629d8f64a06f116422d8874a06b1b0c363838aa067217442490318b521902817cec1010e174a7e5c5290a6a3f2a816c855065e0522815c5a10b4e21d2814c84f08be409e3288418a04b06b443750239d82060c29a85d2a04308bc1c5501f90b2071c8054d6190e221bc30c885b07be35848028d571cd9407643783510546404280dc14910a9406624985ca9f673f5c1c84fafa01e3eac7d78fb310c5405e08681131fad405642a81491b1e0c847385013830a) (ReplayFast.packedGroup 6 0x39ca8a5c10b022239c27aac3ab1eaa21b28a4c36b06da39c28a3c6570f961e3a8a2c04d009e19f28a1c85510a203140c38150a28321447608493209244fe01f884e9bcf0f4c43650c98e222142899c71310ce1c7c1418850a10f17446ed85ca9f5f03bc42850d79bc639ba7f8c8670eee437627684f11c7a3f527aec7b10f6e0e2a89acdf51ce5447e43380ef05cd44a67d888649fa716bc24085d29e1321c4758c3df10b5446e2d7911aa0ab3adc22e846520aa213a77bc2eb10cd3a86102820b10e539ee1ee84089d77174c47385cc9cef163442b4eb990a2130426387030e1a3ae275ec2ed10cd3ae66ee8e6e9d4f3a9c4eb4eb39d663abe7578eb91d523b0c6868e791d4a3af473b8eab126e24cc75d88551cf6213c02389309cf73ae47548ec31a1a39e47528ebd1cee3aac49b89331cf6214421989309d773ae47548ec31a1a39e47528ebd1cee3aac49b8933126239ec21f88509cf73ae47548ec31a1a39e47528ebd1cee3aac49b89311cf628e45158f05015a26ca75cceb91d5a39ec51c8ebb13ad3ae673d8a3b1e2228e475c8a0e9d4f3a9c7518f0513b13a9e7538eab126e39dc75e8ea51cf234347618ea313713aae7558ea11dea23e447b8ef7121221fc4854e7b9cf63ac478389e913ce3c2450088a9140544c6898885515ae05bc56c513190ae2b642d28ad69b4b216c6d2885d16d606ec5b44da596d6428c5b4512d98523a14615512f90de44bc4298c51056a314a897cc531f9e3142863cc7b1d1631f2890cc8d21ca322a7adcc931d1e3252885ccd520f2334a87bd0f710dd43e66618cc521f2347668e8870a1f343e4885886ca18321543d990c0a21f39c47eb83210719445e7eb8f3aa213398c7358241046208e44319109109e445c42b5109a212214c887886ea213216c884886d1eb639ac73182310482219442b8465218a448443790c70706216c2b9910910da08e4431912f0e3a0b5c11f822b225a43f445c885d1b4a41742e785ab1f2e215489891050c8e3d547e98859214644a40d481a10196034484850c790ae216c7358e63048208c4884886d1cce39a474790c7223e21bc89a8f5d2146437432385a30afa21547f8885920b20f7c887912d10a6448428285cb10a2369401f8381028d3fc642b885b223e39a4733910910da3a3c86391351eba437485186470b4621bc7f8910f10a544d62ff860f11ba44d442c4f5da21244bc42b90c710b6447c43785671c8a39247ae886d0472218c38e82d7046221941208e631cce39ac73490d71f5e41641ef9087105220948998da521ca1ecc1bb8855080e43246f3910f225a43f4429864708ca142c28287ed0afa43144288735007e3fd47b7814d0eb644f62a888749f5f216c43788b91f5d44a643284650a0a43144288f8f1d023eaa86bc85b223e21bc86b88b91f5f2164884912f218e447c437886d0472218c38e8e8f1f5e208c3d98ff1221e214a7f8c505226b44d44284faf90ae431c88f886f046221947318e8f1b4a0d341c0910f10a6119482e90eca267442489790c710de21b411c88630e3a3a3c41488251b4a0d348994da5a0ae44bc16e9004a1af4424436823910c644bc38e82d705ba399c73490590c2e0f7c203908706ee20a482b9004a10f3d543fd8f32a23f447c43750c790de431c8878852a15f21542d190aea20f04a40908872a1df2e7c3298ba09c9b2ec45d9866b0cc221d2863cad71cd6398c12082310472218c42b911712163bdc7558573152e2d0c42d8ab1221221b4897871d187e0b8451582d718b60b7462890f919962f245fa8865182e2d6c6758f2b218e31ac64e8e67194a2f847348cd51d1e324c7228c7d1c9a3924877886f220e44548908465140243dc4f4864d0ca643147848f0718562e7c39a8e7b141e336c51c8f111d5e28dc7598f1914c229ec88f8505210e273c87287af0f6619dc3378c8b195a215453f89331766043c089810d022a2a4c49b8b011ce2294c7d88aad1cee3d6c52e863b0c562b1475e8b350b96174c53c8b7916d639f4752880f220a2a3c5728e7921ae2b9c5548afd1a1a0f7c80b8ac1162a3b0c7918ea915c6275c57c89f11622282c5988f0f168228d45ab8f1716ce296c5bb8a75171a2a2c7488aa5175e2af45e28f2117b62b845f88af5180a2c347628b2d183e2cfc5a98b6516ea2e2474d8bad17822f5c5f68c011e5230746138c311ffe31147f48c5918ca31cc6d2840f081a070441e8b191ede2c9c0958b3d14ca2d3c5378b63150e2dcc5508b8515723a6478f8bab15be2ef45788bd316122fa45918bfd16763c9c5a58c1b16c230945b88c2f1702400474b8c4317523fac5dc8c57179e31845f28c6f17f231e47928c8118323ff46118c91185a32647fd8ca1188232a47ce8cb118aa3a7462f8cc118da332463b8cd118fe33647fc8cdf191e339c64b8cdd193e335c6538ccf195e331c74f8cbe9b4b39ac5f08bed18023ca460e88570ae62a5c5a18ab11cc632747338ca51cd233547478c931c8a31f472683b31b4e2c645328b2714de2cf45438b4f15422d8c55c8b731e3e2e1456f8e9915e22eac5848bbd1b4a2c8c5e98c8116762fa47fe8b4b17fa32445b08f2719322dc460d8ca1170230946548e97185e32c45d490011d3a2ee46218cc1179e3fac6648be518ae33445fc8c6119b23c946378cdf1832339c6118cdd185a))) (q (q (ReplayFast.packedGroup 6 0x274a87ccea521f13bf66708ce49df3242477c4d0d92163be28a8c90b22a1431e8638c9ea2cf459c6864e79a2ce319a780d16718c144b68968c5e9a1b44b46314ea59d4a26e2754cea51d51436675290d8a2ab33448aa510b999e442a74eccb31d393c0e6588e9c9d3f32bc74f515f98ea457a761cc7322bd459661091649e37307c8b24ec5980e3b128c7cc051d893ca66018f28a31b30047944f2797fe3c9a8bdcbfd1e4d3c965fd8f24a2f32fe47925159a2b22eda77fceff174d456677f8ba29d232e3c7485181971a3a4274dcb8b1d3536965c48e9a9d332e1c74c517f970a3a6274bcb831d2d3a565c08e96a2d745ac74a4e9396fa3a5277fceff1d2545ae77f8b7ea2db2d648b6516996ae45b28b7cb5522dd455e5a9916ea2e32d448b84ffb969e45c28c1cb4d230546165a59182a00340048c2517d968e461277fceff22f9400677f8b48a2e72cc48b94fff965e45ca8bacb2d22e93e765959174a2ef2ca48bb4feb964e45da8c4cb252311462e59191889fd33fa48c55187963e462a77fceff230d3fa65908eff9dfe2c0a897cb071dff3bfc57551639dfe2bba73ecac51cf93c8e5618f22a2c32b047914f21957e3c827fccabd1e413c7e55d8f1e9e3b2ae478f4ffd9ffa3c72898cab51e393bfe77f91309ffb2adc77fceff1535448654f8eff9dfe2a028aeca851dff3bfc5344f5b94da3bfe77f8a549e2b3bfc52c4f19946e3c6278bca351e2d456e8ad8f149e2728c478a4eff9dfe3c4a8adceff14653c465088f10a1ef283c7884f0f941a3c3a786ca0b1e1d454e8a98f0c9e17281c7864eff9dfe3c2a8a9ca091dff3bfc4f54ea79dfe27ba754cea91d4d3c167828ea69dff3bfc4e850f993aa3bfe77f89b6a1b33bfc4dd4eab9d5643628c8d19121b13cae6748f2a9df323dc77c515191f23be274ece9d22a13a7e74f90f89d3b3a748a94e9f9d3e43da8afd15f22b5431e8638f5aa2bf457c8ae50c7a18e44828afd15f1ff9431e8638ff8a2bf31e48af50c798ee431a8b2d16522c1459e8b39162a25b44b48975165a2ca3fa28b3d1671fd544b68968f9ca2cb45946225167a2ce310a896d12d188145968b28ffea2cf459c800512da25a3fea8b2cc2722c9459e6129166a25b308c8964e9396f63a4a8b6d16d22ad45be8b79168a2e345c48b55183a30645fa8c2d1851b4945f68be8b452301461e58e91869cfb39f48ac4f239e4645e2790cf2122f53c7e78f918c9e3b3c748c75131a2622acc78d4f13945e3c4a785ca051e153a967528ec29dff3bfc7814ea59d4a343277fceff1e013a967528e789dff3bfc4b88efd126a3bea77ccef91dea2432920c27f247f44cc431523d887a110c91dcec12091415e82b886ea473339c6748f2a9f77182c7dd4ff19fe2214a6b0c6171ac1451e29b9146a153181c8544f359e6a2142855d0ab10ad40fe7ac903ea02b405476850098ab240227bdcf7b10cd450624491409f373a2c7cd5099a132219a832d0a320c93fbe7f788549fc33a147f04f879f0e219a765c6c31d9548de87287b8a46b0f3c4365007a00e3b5a7f6cfed10cd48ce744829ca4633a3c1a2522f8352216a916c19910b148ae2028870a453191442e52278b26215a912c58f10ad488e2c88856a443192442e521f8c86217290ec21d10c9486e0ff8862a4330f3c4365217906a21c290ac4f310a5484e017884ea423053c42a520f829a2152906c14710a9482e2f78858a413209443652078bee2162902c5f510b1480e2f88858a40313bc42951ff8ef6219a8fec77710cd47ee3bc88669dcf3d547734e7f9cfe1ad28fcc6a910c947de35188649d7f025475f51f59d1a1e7a8f9ce870df147c63408862a3df101c43851ed881a21c2774cf551dd147ae3538864a3d31a1443151e79d161e3a8f2c41b109d478e0608850a3c3158442a51df87ae21b28eec3d510d93e2e7c5886ca3b7209c43651d985de219a8ebc56310a947562af8854a3a7165442b51d189e2214a8e7c4ed10a5473620e884ea39702f442851c9818621428e3c0bf10a147160628850a387130442851c1843621928dfc2e710cd46f67428252a3771dcc43351b9898a21428dbc031109d46d6015884ea3671a0c43151b18cfe218a8d7c67d10c546b6118838aa357013c2198850a3531a8443251a78f5a1e9473951a58126027473651a39d0a1b9a8d0c863050a467e11780411d9146766b88d772175466e1d48de69a3b21542fd8f650ac13d567aa8d1ca1af13b48408e191c72435a8ccc855065e051a8cbc4890c123b4a8cac8670552464e11882e69d573aac49c51919d5624da898d13115b5463e8988adca31b44c456f518b96662ce28c4cb331675461e5998b36a30b2d6c5af518396b62d828c0cb5b16b936966d28b6ea2ff36945b8517d9b4a2db2896d12d185944be8978c54a18f431c63f5121a242323a7adcf5b192d43de87b8cbea1f343e4663510ba216335a8bdd13115c145e68988ae2a2ef2ccc59e517596662cfa8b9cb33168145c65ad8b62a2df2d6c5b2516d96b62d9a8b5cda516e545a66d28b74a2cf44b46175165a25a30c28b1d12f18ad45868978c58a2bf431c640515da24232428adcf5b193145668988ae4a2af36945bb5155a2163362757ceaf14bd454e87b8cc0a2a343e46644eb39d6629ea8a7c5a90b560e2a7a8c8550c123d428a6c5730ada) (ReplayFast.packedGroup 6 0x49ec4f489e709a24d4a9aecaf116114d6e62d8c5d26b30b241638e6ca6af26cc04f89b4a6a7273c927935313654d565f088bf17bd4d4e4e78851249e49ec4da89e71f863afa9a8cb9f0cb22e829a7cbe117be08441038872a69b0c8c738533790a2013499b534b875e419a9a4ca671d9e29929a3cbb303ea2ec29a2c8550bf634747b2934391ae475a9a0cbb9179d3afe2538ebea67f14b442b533d9e72453299dcdb31ce14cae584932aa6730a144315337850a412299ad1a523894cce5f0820f17bd4cc68d291e2a65f3a24736532d9366129c4da532ba3164612992c4d126494ca67678e8f21054a5e74b8bd517de46348c48bd117d64a5a993c531109d4c9684b84cd1d0e39ba991c42b10e9451e7459146a6432004838531f8666408298ec10f22454c6e62d875318b94c660508e6ca62f403c13e931324114c561188864a6271ecc431510d8962443473653078aa64c1a988c67b0cea46a2987cbe1041a2f7a986c7ff1ce54c2e53390eb14c93db671e8f6ca613316c62e82bb057e39b2983c54b1ce5438687088509d43026c04b8ea123494526652914919454c161af83571ce14c0e433886d0dfa482471691faa603378c90a52ff89a2133473752fda416377c90252fb8996133c43a52f9973e077c5d052f78f66456a97ac5ad0a461742979ce3d1cdd4bc62d58856a5df422c42d52ed9fae3b1c82c4d0f9a12031c0698d0f21023b0476b52eb846208dc81f52e99ca241aa796cf2d10c54b9e429845d090e473a972c8671ed647ea971c8650e6a119427b92e19c7e438a96fc86308ba1194427886525bb011476652dba14221c296cca99229a2a5a96bc867250a4a2296ac863045e411a893c8830226449a88ec5ab0b463efc88e920ca5a7346c6b78e6ca5a346ac085810f0222213c856842f20294b3e0ec8f2ea59b24c48d58932a5972b9c8828ae8a59332947638ca2a58f2f845ef92b70d1621d2962ca67024e29927b5c7491ed54b0e8dc92c1814a028c73650839f3e420a95fce8320714af66cf8e70a35f08e48d74f5d8f66456c7ae52bb90aa21b43d192091cba478295cc9e90192279a95bcbe10d2e2f7a829d05310c93db66ee8f6ca56b42b480552b38ff644628d7c241046246bc43252b19a723e0a8d7c863086219448d752998f424a62957c7a323c239748ed52998f5239ca752c7eb0f52193c8f352aba55621b28b1c6b710e9490e18f83251ce13bee652903919453d4642a91a71ea1409e813884e9ca741ac7298f96a2b708e443150278862409a953c75d254d3aae78a8eab1e1a3c5c52d915b1e262a1c8008f1d1df63c6452e8a73151a3abc7888a79151e39f455491612486458c5528ff915f62bdc7528b11161a2c248b4917522ee49f48c091571ff646149228da522fe3a545d68bab17522f045de8bb917ae2f4c5e7918f17de2fac94c52ad83d23f6a883d0f1220e39c2955c7f70f424822954c7a11002476a953c7591cdd4a966d78390a547343c0078872a5432f843488bdea5372f0c5df924925354a7e3468e6ea53b08e4199838aa5372f5c5e98bed17d24a668c69297a2f6307460d924d1e0231bc7615295875e418a784c6171e114a3e9478854a5270f8442d52919a6e39c41908da307214a3e8569210a357011c8d5884ea51b0ebc6f34f3790ce42dc79b9074a05721540268dc7866648326dfcdbf1b8e40aa945d1f91cc246a2944cf411c5a3b7a943c2870e2e21b2942d035250708f44315281979a2f9a93fcbcd17c546265d28bb49d2f2e945dd517da2fa3a5a749d17d1d2544be8979188a4fb2c148c45187960a461a7fecffd15d944c68988aec9d4b3ff4579515da2ba2a72928ca8315393d6e8ae8aa2a0032a0c5514eff94ae29aa789ca5714e1454e8a98f129e173c2c7895159a2b23bfc8b5d16b20023fa67f4912fa25e458e8b18ffd9ffa4486890915da2ba3c5678a8f5a9fe342547f84f159e2a456e8a9915aa28f1e9c8a351539d4e454a755ceab24a146468c88ea4a49f46449274ea9a3223aa293dd19124a145668c891589dff464477f516ba32245aa800d19120013fa68c88fe8a25f46448975163a322458a7fed1911ff944868c89120a2bb46448ae4f5ba3223d6a78ad1911e29456e8c8915aa2a746448a950d9a322436287cd19121f13a9e8c88ea6a4a746449294f05a3223c1293cc7610e4949de3b084d4a4eb1d8422552738ec2105a938c7dd0f7549be3ee869aa4db1f742bc526b8fba155a934c7dd0fa5499e3ee8414a4cb202c2dc5263905a16da930c82d0aed497e0e683c0a4bb0b440f8525b86e607ea92cc3730265495e1b98370a4ab0fa41de4ead87d20b3a754cea91d59494675489f0a4a73aa49294f059e0a4942927cf05249d436686c89eca1f343e44f64ea59d4a27b2929d0d913e5494687c89f2a49f3a944f94ea79d4a3a9a8aad15519bd3a766548e9c9e0732ac7814e7999523c0a8afd15f19413b0e7618ca0a2cb459473c4f1b9e3639e2926d16518c9492e78d8c649d8b2fcc762518f97e6463a924cbf1231d491e5e38bdaa48b2f145ed516d978e2f72748ce91175d46068c08baea2e745cc8b65169a2e645a27ffcfff22d1490e57f8b149deb2bf458a50f795fa2c5a73ecaaf1cf93ace7598a949e233acc5494f079e0e3c42756cead21ed3bee78390f6a1b343644e94ea59d4a)) (q (ReplayFast.packedGroup 6 0x4d9c8c4543197d63ca47938ec6a85f47c447691b09d8f4f647638c1b27d950b68728e1f241150ae79493ed18363c9e8bd8f2726aa2f92a14d2f10b460e341998854a84f08e4682542582ae3ce2a11c2bf28454ace9598858a8470aec95394219d0239b2798c5311e6140c64229030a83f141424391c2a5bb4b7443151fd90da47f490c52e790a61414973541d855a0aac154885310ca117c945541b90da0a0490c4f8190ca19447c053dba7b621b2a0ccd231cd9505e433823904fa46fa9ced39d10d94de642b937927d24892a0ad2051c6a481a6d1cda71b463ceaa09c867048246faa08c8511efa472a6b1d2191ac64772a07c22f065a0e4a8b2d24917da463460e8be922f6306c8b28be522f230648b3915f18de31c46348fe522594b0693d924f1f864b02a06c9e913ce425c42d540b9ce20c7c1d291dc9e734b649ef8f38a8132d0c8c24fc393d23f0c4f35407952e4b649ef8d371e71501674f940398da50068638ca6a7ff213c686801b22a14eee4d9809513693c5e78b93baa6db0c7c9b653fd9efa41229fdd2ef0ba14fe60f5884ea73b0cb49ce53ed983a459478093eca7e74fcc5d953f7a342213a9e9c8090cda47d29f7ce3d1cde38b471591f4a7e34fc443393ef1f564f4a9f8d3f110cd4fd67c39048a7e719a45d853f1853e0ae477b53ef90ce39b47d582a5237d4f2e4338865233a4f2a97cc53109264f9c47285caa6cb4d9497c884ea7db31bc76153eb94ce4c1c53253e98a6a14c489f920ca247405c89153e78a62124c2e653e5a2661c3c83153e3807e4c9a965d2cb10b54f862d685d0a7bf2a6454b93dd82ba216a759c16b1d654f3635d93cca7b70cbc90c53d9995a3f8c73c53d79766199c5d84dfd9bfa37fc91353d590a2122428391c2a7a70af468253d190da099c1d39062a79f42dc68252e1a5c247429e6c35110c94f2e14f8ef6a7931dac8df53c78c2e21629e2c46510ad4f0e1c6838b069e3f5a9e0d1cf276e42029dfd39707154bee97d8f8f23a13e0e69b8f82a12b219c8e88dd921294ef61a891ac9e3343941e5906a9cfb21743078f2e9d571b2436191bea52f00fc79a4e1f8b460cbc42a5353835e216a9a8d35126a54cfe99f8e1f252d4a6e99f8e1f2535493670f933f24994b369668e1f26a24cfc75551679c3e459a8acd2cd26a245628b5d2cd26a245aa7f4d2cd26a23fa2890d351259a448278ad2cd26a23c52788cf111cf946469a89190a49f4d4492750d9a6a2436287cd35121f13a9e9a88ea69e0b4d447824f5ba6a24b347ad4f13a59a3c4a8a9d35122a53aa67548f18a4f74d4493d4f1b9c3e3c6a897d2cd26a244ba8b2ce1f22c9457e99f915e9dff4b3477f4ec3a67e3b0a863d33f218d492e70f924a9e03387c780512d9c3e44b28aed351259a45727fed351259a3ff29ddd2cd14b54ee69668a5c9d5f3abc53c53b79bba38e473752f3886a10e48cc51fd850e48fa864c8552332371c431803f219142568dd909523fa1c1c9794f7d9efa46ac42a53b5a14221c430b88591ebe216a95ecdaf257944ee42782290426085489d53b3802621ca9d8c859075a368c76a4f639ec621629d7c6bd0d7e0e2a9d6c8670d7647fa6e3c855008a371a9d5c68f0d0e21d29d4c8710ff6485a7c1cdb31f054e9e87291daa74b00fc42853a39c5647a29d0c35d06420e429cfc1e50ca6218a783cbe10d2a2f7a6ccc871245647bc6cc83db1ce13ad67178def1cde1d0443a529fa53e438a93fc64d23453c968bc8f2526aa49fa759c32f07153c467578f1114fe29f47598a65115e299a754d3511d52280c5008eb51e0d4d565fa935517ed387e61e8e1f10c630fc9cf928710cd4e7e61e9241187d387e61e9133187d4cfe64e939719353abe75792cda59a213c99f885514a6045452852cd90ae294c29c8a50a67f294499f8a52a6a324cc9a88863259a21542218930a6a324cc9a8885100a224c29a8c93312624b3421f88549d6729dc7594f07a4f63c1a97cd2f926a2218a711ce231c3e437a9cec28520c54e6e21e91c2a7331fe4904538d82ea4e32960c9b3258226d29cbc35310dd4e565cf81e517414e4e6d88e70a723218c21f842f25aa0774427538f850a48629c6c09320cd4e2e0ab885aa7130f34835533990da43943d293392431494e82491c51aca349c7365117a22e21c2782cf051d46494a9c3c1dd23693b3e76791e0a70b219c28891baa677365c99d838ea7070cb411c838aa50b4a141c553819d063f5a9bfd30724094df683888f11f2d470675b91c09b3f367c76a533590aa21448f091d51eca3df499a8858a5d3393c9744f7786663dda9bdc3ad1da94a16433928523754de642b922511c6488a9bbc80124114dd6807870f1a094dce22e85311ced4d36195934c9ceb219c8fe88ef23f54d0e42a934323c1372e5f0934f1b9639d26ecd1cf1bb247429b8c85308ba124c8e7536f9d82471a9b6c3a520c5386e7ea8ff51c36172a810c32d20414da69b48854a57f329495f8ca2a49b2f0c5eb8bed231a463c60e924d25363b0c5d48c6f1d2a3c048c28c1b231645ec5848be915e22f4c78e8bbd15422ecc5d8866925b14dae987934f012239b29b4c52926893b1e60b8f5718293e1e7c391caa343218c19691a0a57f4afc7635367976622f45d85365973e07ac5d05363a30e3a4a9b0c60b0b954d7e68f8ef8a6a7) (ReplayFast.packedGroup 6 0x435443255159d82020c82255138a661fac2e55511a41a382c9a64edf90ce1d2476f550f844e08cc4394ea99d524e565168dbf14554d76a7792cb16022a847908af5161a3fac7fd917f17564a6c5d48e95230a49448c58f1f26b9435686a9395109d4c369508f07261a39baa18cbd317722fbc5e78ec5286154367c79504aa1716bc2e755099cfe21d2a83d3d922a9541634690e2a18b3d5c118886508ca4312a2ec84f0a5e51729b3cd0d003a4542763d4ef29fa2fb48c6918f177e3f8c6568e791d8e4a6c8bd8bc917d24d9c5dc8bd4aa07316c7c88c5caa030e9c8ef54ff95623fe2a7ecbc317ae2f645e493671779500e780912d18de500aa7dc3a71e654f56428871127a953e67a592daa83f10c4a0f53f98cb24fe2810c86506a24082a7bc857272e0d2c73b846110c953d61a3834d1ce153ce84b922ea9e3362c6c18efd22aa4b2473c4df19cee37c491154ef982e3d5c60a54ed90aa215c2948e631a3953ae85a8858a01b119480654e9a4ee16f2a73c859234a4ad2a72c53510ad538e8e78e2127813f6e9a683951fb5538642b92f10b0e15f42c493789d571af43618eab10ca0aa44335327977245ec5ea8be89d9f3b3c42a500d836a214a7eed045239e033c7ee5133a2664032969d04925a6472aa5ac86d050a52d2941c8530e724a0aa62d4c510a1414e1179052a01340242ad9326a9bf0f7c42d54dd9f2247fa75cce891fa94c9e6fb91d2a96f214c23293a5296e214401f9326a96f214c9d286070a0a52dca2890450e6a3ae405b80b9237d49fe7c7927ea9b73df401f93a5109e14c4814503b90b23f4445a903aa5534aa443654d990ce09a4a3f53b3909e3b5c68093b2a9af0de48f754d590e20d9416091ef07d63ee2a69c1bd244153464388d8b07b6445a752c7cf1d49533e42c8ed5215a420c8f054cda72e0d4482e93c5a78a2192731ce771cc6474aa65cdbf01de3cbaa64c8670542505a807c4bd201d4df69be886ca64321b43d19320a5b73f3c1559450a85308e4a1454199af635aca0c5035a79a40d2967cdbf25e24b3a868c6072972434496d54c7a82e218a989d0eb240551fe43382bd20e951f68d2947d28fd42860e190a110b2188443852c390b2419c8d292c2a0c300fc8309312a98b00fc8244e5d9cba3dcaa61d0e51ec24e041c950d18c0e20fca5c885b0c42070c42c5327a64e43429f1cfcf05563d2c154885328a221949d2885127c6517a894ce431c8e215c7a582a9225153061bb8ef6a97f529487553b583a24bc49da8ed8a97b07449788f2f244223ac96d53a5892612249d2884ea97736fc0e99220a97336fc0e992289b3f3e0c6cf544590a21c54a22542fa85e218aa46c50d0a0a5232a5bc4330882213c0228862a3c7342c4394d6984ea46f28b1c8671dee46fc13a90b69ef73dec8df4dd79f8a061c8e251f190c619448f891e91bae10ac8b14f7b9ef634148e58d71027239b46b4903aa01f403c8f1528388ca473a7abcf57250552d6436833720c552ce428804d238d52c67eb91171ad247baa57d2410e32219aa56c27b0502218c21e8850a7874f0c7eb88c3072151c681e886e9f9f3f3ca388852a36746cc46b91e8a95721540b59198a953214486591b8a94f127c24e9036a94b3a3c98350bda17a219aa51d0ad21d64812a50d2f11c3e4832a4fcf8f239d526e75b949aa50b219c8dd93cd250952760d7885aa6ff4dfc42c549b9f9e03748e75499835e216aa4bcfcf292b3d2c15591cea927432494b549197964d9c5e4548f90b606bc437548d90a2506c4334f73a3a637d47d84dbf9b7e3dcc42850d1809a4344431548b9cd6438aa40d48110b152261f1885aa90f2144a41808d010246947d591caa90b0f8c42d4d9d9b3a34e4738548390a241248e280931f5543467be803f21a2437aa40c4b1223139967328f8ca8ff39b48d280a12565451601f90d1228951f604a92b2a8f747146b29418a62700fc020947726262152a3cd04928ef00fc7be91d49e07214438184a123714936877924ca18f431c7814eaf9d5e2a429dcceaf151d3aa675493b89d7f26cc4da93571d7e2162a3ac7470e9621d2a39c17b02e61732a38c2b510dd36fe07488530a1e03c442e4f738a263dcc42e513b846a44ea7ddc53b1f75449e8938854a1af435c429545f807e517aa29d45310a55146a288852a85316a4a145031a0622172a0fd41f10a14ce63d19338a72310f49c85373a6e6215a703ce071b7d42be30890ae9e33415c78c546f892e1fb48d1546d875a39c2a35c84f08be437aa34c86d10aa40b4197819320c550ce5e78bd128662f2aa33cccb28cb336c8aa5463850249047c5546185420a9c8d2545f9efa01348148862a33721b4140919aa8bb213c24984352051516e8f788b523d9516616991eca8af0f9c7385455977a2ee45e98bcf17de50c27c8c7451f21514e249845f239d43be9b290ef10c951462828489239d513e39c8ff0a89b143439c91baa8970e2c8a7944aa5e34bc4a25c17110b9512643687b30c1e41aaa23d0e50f5e4efaa22c51123854f56428843d0c124f52a21c87121423ccaa20c85d0bfa185c9144f959f2a1ce44324f9390ca0abc7c9531da63a2152a1fd2f102d63cba6b2d0491aca471295ad2b510b150f68a7943ba1ca387c83554399b0a0c9c9e1543786aa0d247dc54358862110480354339792)))) (q (q (q (ReplayFast.packedGroup 6 0x1fd28bdcbe922f654b45f6918d2a563f8c65694049ccb21c43fd8e6527515696a118ebca6ab4634a954da59b4a54baaadcbcf2ab54d3699993ecaa23382ca88934d224d43ce87988df1ae944f65338a650a9a44f287cc5110bfa43e29bdc859215a4dec7384ec598b631743aa875110e955164d989b52a8a126c73750f98c2e192a751d56d24a1436686c8ea321f14d2e04e934aa6c314a49b0518fa31e3b149aa8becab3721945fb959aab47219c3a786b91e813a567c1922ea8073adc844532da65a39bca9cc9b3096226d28bccaa12a953c9e74b943317aa2fac5f28f2722f254b4a9c94029f4b21742fc8fa4a2ff117486f4e619cc21f245f08bf727d94cae9558e72a0972ac442b900120954e66436870327313c7678e932a9e1b3abc8b0953316223c447ce9173230254a493d8f0d272a29bc5468aa51ff254d45868feb1ff645fca988bc322da2a1c5508f1d2a7a2c248c591851d2a54ec5df93ed17b2557474991872262494477f8f0b232226cc4da84ab095e4b1aabcd1912af144be75791612a6654a493d8f0d272a29bc5468aa51ff254d458989cf21b23c2c77f8a8915423c74a9e8b0f22ea455c6d2952f10a249448988b0b22ee3fec8bf953127da54ec74a9185231644bc9ab8b18aaef3c2cabb538780824e1a9c6d38d10b156867e791baab3f299ca5f8a64ab3b4bc490f51b19e1a4e529bbc86d0f424dda8f4d1e911a246c2acdd30f27d9562e43685ff2b155666088914b215a0ecc76a5405a9de2f949ec917922aa54e491c910322ce337498d912d280a442aaa3d5471dfd565e8c28a8723162a84aa58b08a21b26cc4da80a122194136826886cab2b217430b85f92451564e0ab8e70ab2300fc8b28193238d563e42a803d0246406a825cf1d2a7a2c24825558da146419c0bc885aab171fec9be50c790aa00fc86350b9a17244142e8558990aa214401e91c71a06406aac3c863009a4b5276fcedf1e8144364d989b5265a4eec8865585a6b63a04a8155799e1655e2a68cd8329a1560e0ba903aaaff55fc42a5581a916165aabfd0ad1fe555f6a7a8fb2aaf7046488b55799d2655de77f935d230d55d67dc83fb200955ce1a89004aae345eca96556f865e550aab6cf0b1dfd55ae436832f283555369988850a2b321bc0d8885a9d97011476550af90aa14a485754fb90e20f7ca7d518987fa477aa20c85d0a22210ca205563aac62172756cead01f1558e2889032a2932fdc4328d8b26664524ab1528190ce3d5c1178f410e22218a863c8551c16447480a8137224d4cfe438834d068e55026b6c86304d635b483154ffaa522a2ca9b924f1e1a4e545378a87154e3c8ca998b111f3a53fca9a8b0d1fd645bc6d2952f1eb6448478f953d1612462c8b8917f2a622f0c5eb91851d2a54ec5df8bd317de4634a958f1122e64604923918f2262461c749933f1d2e50cc5f5917b2a5a3c0463790c718da44b4a9c9281231245645d98bb103ee5532ab4ce952a76559e5df955caaaf555c9135565aa7a2ac478e5563a7da39e29f0ce731e8e4f82752c5331d4955861b2822b0725557e42791511a1a004400b8872aabb3a5c5ea94332ab72fbcaad5367a6ce213aaaac86329fa32b47f18e79177e4fb4a189554aab73b14a15555991d64882a6bd4bd29ad50166379404aaaf236c8e95555a54239baaa9d1792a71412e656918b230a3a54a9d8bb9179e2fac793942b1e5254b473c952b1e0232946518c6f2096431c96c8c6d24a244b48989539230e4a047499188aa0f541c88155519ff63c94965554f9ff63c968bf9530aa2f218c5e48e4d2a2d4caea9e932aa863218c5e493d72861545e5e995169e2f45b474a8f16a67f4cfc74b949117aa3c92aa6ca99152e49360ad924caa973c74a9e5549a2fe3a54a988f16aa8f464478554259532509454b5545936612944da4d7f9af635fca2155438752418aaa0d117074a39c2a9fce952a753bd645d91eca49b0554439516590aa4844441902c9e2f54ec9f6535da4a244c2877d0ef26b950ce8779432a72b4e5478b54efa9de459299fd0ef29de4cfa965d2cb29de4932966d39521de53bc9665159a5964e548779158a2d74b2c9ca916a9fd34b2c9ca8fe8a2434e548904f15a72a3c527add3951eb5454e9ca91529e174e547854e91a1de3a428c4d0ef23113c6ea778f1a9d2f43bc74b512fa5964e54897524ba9de492a8aed39522b9460687791809ffb4e549658ffca2634b2c8984f119e224b2c77a50f7a5963c4487b553da5962bc2a9dd0ef175154e6a778c189d5f3abc5544ea99d5229d2a9bceaf155554d69658af4aa674b2c57c5531a1de2eaaa97d0ef175954b6a778c1aaa5753bc60e55299d5229caa93d05707321742a92cbd317723c965f78f24aa4704340898e70aa0309aca80532787be216a95cd2b910b53bce82b8ef2a537172473b4d6d9ada3cb27a2cf4510a94fb6a778bc3177e2f645f6918d1d8a4fb494d8c1b29224c9aa90c231286d547e197816b072154761d48ed4a01f36fc807551ba8921c3c436504d8e1e4132a8cc9b3114626d2a8bcbb91e4b2f3ca15d4ef28554f267ab8fcf27914a069408f24a7734b6442b542b97d650aa867c2bd219d4356a0691909e233abc5588f109d5f3aa47578a7321aa21649dc92c514f943567548eaf14e64ee49b2d0e714fd43be877886326ca) (ReplayFast.packedGroup 6 0x455c6d28f1122e64604aa58b0922ee3fec7928bc322da54f48ae913124fa4614a9f8bbf2aba3a4c8c38fe9163255bc53e5067909e00fc00c9006a67b4f7499e4d819b6636047384d1d84560d941c75567aa7a559a6a3cd471a823dc2a9ecbc32a79434e9f990d310c55476a8e88589c5f2174281861d243d4e3e4368337271d4e4e6cb9393071d4a9e9538f6b20e9389e7138e2f23713d8642a87eb1ec234726cecd9d20cd55ee298913f1f954a56436826f2529576643890a32bb255eaa10d28704de09e4a10903eaaf70e54abd55e990e2541cac2955ca13f40e484f55e79996541a8a1ce1f07b134ce42c94d1222e42b495a8ed5015634caaa2c6030c0a2164851954529a2445c2e690ad256a3b0476a80af1a6702c46999142abcb420c97755e38b464bc430385312b6e213cac5937d10b21fdc8638e8f1e8d5126920828104fa512292ed25d07463b92ae8c85901265742aefc86f068e577aae8c8591ce242b4ae855e1a5e22154437803f1c16431ca7a95df87b64012a60c85529a20c9cabf501190ce09d4438886f1f5642dc80883dd298157767be84bb2091576e82b88b30b9d364642a920d2036364485655d987be216aaebd2f110a218148e18f3525a24472a88d511254b0d1c9529004abab21bc0d8885aaba7415c45985caaba305f481d5559aab23cba9cad39510cd573e4089118a8db4ad4849946ca9a7428ca6955cdaa8e4942aa2d0a32af55306a60945aa8573abc87b8fff23022c447ce91571b4a491c93d91b12a5e2a947fc8b0d1fd63fec7928bc317ae463c5378bf510ca27344288bbd17a62fbc9aa942b24962f3c6378bb91e0254fcab8918517d2462c9508b092a8a552c8c88aa12ada2a22ae5d05711664212aabd55710ad572685181b924413d067b5904f1e81564642a832f2b222142ae3ccad259239e48aa8efd1fae20cc1c98f571e85564e9ee9592a51f2154197885907220d547eb928f1f0a42b469980b120754d069f99340a7d34fa442a55c58bba2c629c6c5af090a174a875d0eb1d164c1a891d12310a941be42c91a51cda41bc9c685d0a5ab218c02281dd25a93e661c5838d1b223e629cdc8510e224e6aae1ce6b1ce555ee43883a90bba55ec97755c187be216aadfc0951e9d56f67758eef24e616f2751d18b24fa2c6c89890e71d4556ee635886710e2541c7f29534aa67214479a80452a653bfe2eb9220a55b044c1a792ac9e1f54a4a9d8b111f3a455c6d28f1122e646045528ff9161a3fac7fd8f25178645b493d90d91e1e29bc5438aa12a962c248c591852a7e2efc9f68bd92aba4a84749932d1dfd55de7578b111f3a455c7898aa51ff22c347f58ffb1d363c447ff8e911e4a2f0c8b68f0b150e2a84aa58b0923164614a9f8bbf27da2f64aae8f071d264facabb55b99dda4542adbc85529ca14c489f9198ab6b3334a835027909e14c48135597aa7e29bcacb502788c2409aa56d241295a470aad9c66323d156c6ad58862a66f214499b8f671ef156be2d685270ba556b62e085d723c156aead58850a6974d2c42c53639bda216c88285d91bbe188c7779263a4c61892a7ec865261e2fdcaa58b0f1fd645bc6d292471612462c7fd94091e4a54fca7e959b177e2fb474e935522624d8aad5d1b911aa35d2ad4c50d0ef947a68f48862ab4f441442d4d9f900616bc7374fdb86fe516a9cac2311f6e0fec7dc553590c653f48c78bc9177e4fb45e992b717de545aac5c83f2b154d767eb8fb9068e443aaccc85903825662795c1c110b54b2e78392caaa0f541c795517ba2f63caaa78d4f11e55440e8818f2a9dfb3bf4795552b9e262a947fc8b0d1fd63c447ff91812a762c447ce91571b4a491c7858f0d150e54ac9f54effa30e3bfc9ae55338e36218a9b1d3631e4d5126a248862aa632a94a9b552f94de3aa2a05d40b10d954ae78395509ecb1f243e78f64a2c32a6454b93df2b2555f61d2957ca6534ca49164f23a70e219298cc9b3136a4eec98c4dd79ad635bca215015a15a40528a1d1431162375a761c3db07ba539aa96d31f10c5560e42c80932b0539f62d18e7ca8673a5ca19534fa69e53ba9acd3591e65541ea838870a69b4b24738934d1cf148fe550900127be4c2cab65501aa0221b27cccdab1f093bd64388fd71dea3e62943d287247d4c16982887306c254b29adce6d26b6566a9c3d387109d457e82b90e51036477278dcf1b22bd492e9258ec2aa6f54dc7914eaf9d5e4582a9dd53722c13aa67548a8c9e273aa45455529aa522a2a8a9d1531e253c2e7858f129dff454c77f517da2fa54ea794cf292a553a6e74d952e9d333a64a984f239e4654ca8b0d1612a653c8679095349ff33fe4a9a4f0f9e1e4e528a4cd83229143ce8798850a50b42f49424fdd9fba214aac6d58d10b15666acc88589adb35b443650098ab2402293fce0d24fd36166c28fdaa96352c443851259b7e4492a26d44d10cd43e642190f8aa87550c436528184624a02867d0cf10cd36066c08d9ea943168ca505013a9ca404a9d4cdbf01ed50169cb87d09e7f415c79f5525836221baa2dd45b10e146ce8d98862a973428ca5c536da6da21b2772d0571dc94cc64288fab26614d1e4318bcb268e5492865d0cb099145e65848a8722f1463662d942318b954b61ac8e70aa7b2f5ca7e8bca9e3f3c7ca9e50f3a1e617a48eb5271a4e2)) (q (ReplayFast.packedGroup 6 0x215a968c8592c364404b0f886f108a214cad993c5107e211c433956711d21414968848910ae119422e8f4b10ca213c82a9575255a218ca99907f215a3f129e2c351278956ce42c961b2202587c41f8845108e219cab3886f2b660d34856835110ca215cacc8853299a55fc90893e3070652daad9c86f2b660f7c42d545390ce0e4c1fd9606ab672164b0d91012c3e211c4338fdf108a214c43790052b660e2c42b92f128a64b6e43382a725b64f8c42894611a4236fc452936f292d3486428909d279d514eb0d88592202587c4378857108e219c1548865054e3f3c429884f25ce2144249945327c614c49008dbf2906555cb0993cf290e37244318e811a42347c75d9029211e37dc21595bcab672164b0d91012c3e21bc42388671f9e0b7c16e95b3109e215c973885128c24f8c8e555b390b2586c880961f108e219c437885720770b7416f94f927c642c2ab3c86f2bbe0d1c1ed835528b60b4c7dc559990b2586c880961f108e219c422959925a22144aba94e510a621bc41f88e92ace4bc409f81352c1e215c7ef903b109e56cc24996131b7e3ac281dd523022604341d9885b07be070488b55b390c6215c73b88652aae214c42784930ca23aec2e5908f1bee205440b87ed1bca3ec4ad992012076560e7ab91e923f2198c71f8e6eab67218c34e95b31f1d40ee428886710b24dc46df948327ea216c055817b2075559e42c961b2202587c422884725a22144aba886510a6219c4379567299a0e4494e901728ba218aab3c8592c364404b0f884710ce2114acc92d110a255d443294e510a621bc4749127109e124c75d85cb28be205440b87ed2ace36447ab823923d2218c814908f11a237946fd95831f62198c7378f8f2c164802ac1c85710a621bc31c949710b60f7c8025599a5a22144acc810b10b2586c880961f108a04447eb884710ce21bc41f96012bbe0f6c09a82a728b6560c85b559990b2216c0b99598a5a34b44afe885aa5a32164b0d91012c3e211442392d12aea2194a72885310ce21bc4749621091258042e5945f102a205cab391af109e405c89394cd07214b46b0f88530a0a539442c961b22022114423886710de23a496884890b96205440b8f352c425804ab38239235e218c427907f224d559e1c594cd1f315886a7288592c364404b0f884710ce214c244850510de4bc4b078eb110ad4b46429850529ca21bc08781110216213c42b8fd7090e1174a4b93b72bbe10c4968886325e208e47a48392ac3f21bc42e81ad10b539ee15c8e7aac37586c197886caba34a0c4325611a72e4012b0ec2a32009586eb0d885d204a216ab0dc859064e23a441f8847108a219c19983211162586cb0e957510ca5754b08557590ce21bc1a88231055255d2b08c85710a60c9c42c883f108a211c43383211162586c6c588e90666336c1978ccb2a0e5844b0e95d11602218c635886f21ca3a94b0f9621139e559c53f8145299a51747ef8fab224a3ac476091c728c240141ef885a9d63214c43794971d624012b10c85308ca218c38d85050912409c94b8e0b1da610f4a1784c91c66538ab0fc4650666218c7528e83116223a419390e526ce14c4249945f0b96205cb0f85a3086a50bc2b28e5f1ce61f2473b561f9b1655fc7058d351df1559e42c92c52a5228049ab924f236229bc5438aa72a6e2c447888b1b1f3a45cc5e48fe510de3a9cab6923f1e422c347f5916f1d22216c5a194251ff6494474d8f1f248e2c248c58ab1035a50248988b791d32461c749953f2acd5876431885910a2575438d8853283e1414244884f20fe54cc705561b90de3f5c738935d2bbe0f6c169945aa02357448085101a20221b2b0cc1af10dd585e6df80ef244158564318bc927e65152abad5752c0d573693d91b11e262a947fc8a6f150e2a84aa58b0f1fd645dc58c8b0b22624d5cae65613847209f47c3561190de06bc42d560f9e92215ab06d3a12295582e71f91f8ac1321b440186ff23b5581e8ec88a51ded58166ed8de324014c5e98b886ca7e3219c11893f0aad3552c8988b09230e49f48c1ce93230655a29e7c8671f564f3ab01c1af10dd5266a4c886ea67b4e2c99e560186aa0d1c1c8557990a627a44f3932509163f729a3d24f23623c4c5528ff9161a3fac7fd8f2514de2a1c550954b1612462c8c2953f177e3abc5888f9d22ae3694788916923022f0c8b6953d231e4d1caae940d2af157fe2ec95aaabf757ec42d55fd835e21baafdc1af10dd38a699289e6a76f214c428884f090e473c9db90809caf395c73b91d31cc6393c89a4e1989be35d48e18e191c514ede6ba91c31c4638a671493b6a7274e4c85d4d81a146063c6c055f98f9e4c526b8cd791ae240128e0c1932395356e197941aaa8f49ec8d88f132a762c445528ff9161a45d48ab8da514de2a1c550954b161245dc7fd8f2527da54fc8c2918b24fa2c6c58c91310bfa4d5c92889cf2a8d360690f8dbf23954af6760885b10b242b495e8d811b6248bc84b8d5b23824202afbc39910dd57d670f944aabe714a49f455f1aa422192af7d50f217557b643283491b6a42eaaf5c39910dd464e8c988669f0f214443390e1009a3e1a9a4c0ed01c621ca9f5d3eb2692216496288549f3f04747cf88549ba749b493b85751ba6134aab7d27b236254bca988b11154a29bc8c8956d15122a847908b0d22ea) (ReplayFast.packedGroup 6 0xa0442d8dc321ea4a5496792f10c66588c6c0901b0312064c85691c707c23b0442b85a9277a3dd44329045212e48ba6c0c85110aa53849d292f128be21941a891ad0b52215ab11d2f110aa0634908901b29ca4e94a2f886506a246b42d48856a59f180c42a860510a221b46e190f5259e0a042fc885926de588c01f8d810c0a21442fc885910da57f46e19295072e180c42a82812c46423473682a110b60f8c01f94e921ea39f4aea8853215236fc286907720d241fc7bd94191a32353491750a990da57f41ca860510a20a042fc88590c06215473e885b259e370c87a90a910e253a4b11803f252a0e5c8468e6d07c60a84aea936f243e48c483490490136025c0c98fc529ca548c0128023068e36d49179093212e35ec0688d132a1d36d6ac98db52aae4142918c39710b221544288281211a39b415083e3007e0e5407680e32126564c91890971a2235f4a8a809b03263f1480d94e52a463504aab83472bdd5456428803f050221647e891c728da047c09195151b5a57beaf78864a463215442c8d4d1fa251b408f812302b236d491888729a9b215401f81931f8a406ca918d4102b236d487d9231856e48ca849c39710b221548468e6d07c6214401f8395245e0fc40688d7d2126026c0c98fc52a4604349829230a12721648468e6d245e35f4068909710a200fc7e891c7212651b484895152462353495e5623909e588caea885309264dbc2fc860310aa2164302885110da370c87a92cf050253dc851818f243e36fc28691cb28be465443254f790da57f41ca85f910b21814428860310aa39f442d8857109e588caea885308ba474cac9849329d2370c94a8281072e53dc7e89461234a58941f1922eac4b589442954f7abaa214c42784932bfa588c42d885708ba474ca74860510a217e442c886d1b864a54301885521ea0a041cb8395032642b4a7b83e127ba472c9178dbf212e4202a7bcebb109e588c2fc88590c06215443695fd072a42b4a7b885b07c218144288dc321ea0634aea88530926415c2e694e91eaa42a44389295259e0a041cb91ab009a04e4a2f886310ca0aa48d6885708ba451c8e991cd21be37dc99e8de50caa48bc8209097210236fc31492a7242d589684b941920ee4202b11c53110ad53a675d860310aa1814428886d2bfa370c87a85f910b2216c14090572baa214c8828189031653a401f884f27ce215aa74cfc5238e539476094729b87180c42a832f10d941de6df9076aa1f214c8a0907505e21434a87904510c94b3e436860310aa0cbc31a863710b63aec2fc88590c0a2144301885510da57f473e8281072e0e5482b936f16f22c0453f92c52a52575450089cf26ae493c8d88a6f150e2a9ca9b8b111e222c6c7ce91732302333485490f5252a4b3c438940d195a210c8c88cdb18d655b48008f21161a3fac8b78da516863fec7928bc32a7a45b46e1885715624584abd954b24a22c24898918b230e4614749953f177e374ca7894e92aba024c9844dd390ae21644298e712ae63a0c0bb884f092611749b893e72102398c8e98e391bc63bbc6e4909702ae374aa74c85719b621c44288281072e415c42c885329e2557462d8c5d261246343af87591d0205e484684971fa2213c2e6845d2102474c0d28dc91bee134ca748eee9b874b14a948a01139e21449ab924f236229bc5438aa72a6e2c447ce8853281a4644ab690011e422c347f5916f1b4a3c448b9918116863fec7928bc322da54f40c4818d215a0f84a78885715624584aa59251161244c48c59187230a3a4ca9f8bbf2aba4c248c6908d092e213c22e85312102474c84b93dd245d50064388efd257e4554a008e9ca31b3f948c68870aae7215401f95232afd42364288093211939f64368323075a43d2b10c2a92c4138be45c885aabfb57f4301885510da0cbc90c55fd90da3334aea88531d761814428936f16f217e458d8b010c0629fc42a8859258a54a450089cf26ae493c8d88a6f150e2a9ca9b8b111f3a2ac47fc8b0d1fd645bc6d295fd0502219cb058f1122e646041428bc9248e09bc13c940d232255b4800954b1612462c8b88f2510ae5024a9f832f2a7a2efc5e98bef231e14348998efd10e238bc73e91bb289a3f3cab988649c5f214c433850d1eb2218c7ab86c3279a1b148a78cad1c5e487c30d885b10ce4c6c4318c6910a6336c8aa91af1cea1d244188fd5194a48548e78e791b86545a8d7cfcf2c4322e480255fd8c0621542fc885910da0cbc8804e7d8c0a2144aea885310da0a0473e50bd90ce1c1485e544b8b52512ab05c8431d63586c43855bd9092210ca834ebb90de06bc42d528d90da09bc946536f90de06b442d507fa382406a73ec8670a1a1814428942107c6216a6e9c5bb1ba616f2967c841109221c485488669a43013443194db10ad4b6e7bf92a8a33721bc8cd8607007e4b6c6908dbf01de4b3c8188e7d20fd348601f8fdf10de42cca7c900507be216a96dcfdf10de466c42288472aea219423292db2b824012a5bcec10912520a96dd03b25b541fe7ef93a11c1641fca919015064e483283fcd8320fd56669d08e0b2a464054193920ca0ff362caef903b26b94b467f9957f0232577c9ae94f92b670b74a3091caa6630a9c1509330ac3f18447e052a3a54648bab0dd5d510b2586c880961f108a211c42995b325a22144aba886508ca))) (q (q (ReplayFast.packedGroup 6 0x3bf4a068b43263646448ab956d1b4a40047908b0d1fd63fec792953d1ba6362c42b8ab11a664f7caa59251161244c48c5918728123a4ca9f94331d2e2efc5ea92c917de2fac7948cdb22aa53c474e8cad1d961ce44328bf726663c9a765c863050a0cdc433885326e2213c8d08ecb289a2192699cab127be4d1a6e9c85b10aa218c026905710b242b47e294e51ba54ad642a885110b221b4421887107523b0c19794d120c64ad40578d32aaa757544298dc310ce143443695fd072e0e5482b860310aa181442885f910b2554c70884970e6e1c1485e927f239e468c8dd88651d6e4f149fc86551eae0cbc81a816902da48744278fb91d4236c495a83ad2ae5554ea32936f2baa214c6e188670a1a3aec90f886d2bfa0e5c1ca90570c06215430288510bf22164aa99545211a39d4980887107523b0ca7382c72885423675d85f910b2180c42a886d2bfa0e54aa290ad26de2de458d8b0114fe4b14a9495d5140218144e7885126ae493c8d88a6f150e2a9ca9b8b111f3a214c1cb9553211a4a54a0691912ada40047908b0d1fd645bc6d294651b86219c286921f18d2415c788917323023334399873919b621945fb946d0752429c761901f296a539c977809317924c3c2e6924709063f5455893d72a962f045848bd7231645c4a048f252a7e2ef45dc8bd3179e45ec3618f431e824d62a36d5d510a6370c433873917ee219466d87332a8a4dbc5bc8ebb0bf22c6c580860314fe215442c92c52a52280430289cf10a24d5c92791b114de2a1c553953716223e7443695fd072e554c8469295281a4644ab690011e422c347f5916f1b4a5194286921f072a415c7889173230221c442d8b4328da3fec8d28f25261e2f0c8b68b4310b6219c438931b10b24a54634885516362c044298ccd10da215c558954b1612462c8c2953f27da3d246e98d89075a4dec83194732b8e120c3618f40aa8b4dbc5bc8ebb0bf22c6c580860314fe215442c92c52a5257545008605139e21449ab924f236229bc5438aa72a6e2c447ce885310da57f41cb9553211a4a54a0691912ada40047908b0d1fd645bc6d28dc310ce1434634839520ae3c448b99181199a361c6c59545075221c477e885b16864c6c7fd8f25178654f48b692c919b64554980873910ca2fdc9998ab117da4584aa5935524a2551c58491311d3a462c8c391851d2654fc5df8f26a603219c4298e750e863dac3a48fd526021732a26c4651fe15516aa9936f16f23aec2fc8b1b1602180c53f885510b24b14a9495d5140218144e7885126ae493c8d88a6f150e2a9ca9b8b111f3a214c43695fd072e423494a940d232255b48008f21161a3fac8b78da51e2245cc8c094b51792491c6e1886720c65194286921f2526362c6c38c69072a415c66694f52a8a4b2498d8b43289a3d5c36186bb1f7232b44328bf71b663f5c5589333152e551c66d94f0a89b2d0c42d8dc310ce4c6c75d860510a221b4afe860310aa52d45e493e520c64a4c53f85f910b24b14a9495d51402273c9ab924f236229bc5438aa710a60e5c94a940d232255b48008f210a1a31a49b78b79160254dc5888f1116363e748b99181199a3d0c8dd944d28421d4c4198fcf19b6219410492331dfa069c8aa8ab1152e4944a7e508d90da180c1978854aaa721b43018855065e3aec2e394e528ca4dbcaea88531b86219c286921f18d221b4afe8397072a2de4580860314fe21542fc8859258a54a45008605139e21449ab924f236229bc5438aa72a6e2c447888b1b1f3a45cc8c08ccd252a50348c8956d20023c845868feb22de369442b8531250614cc292884f10ca2fdc01f8fc5023242b4a038e8f26660d2c9288e731e3e4fcc5848bc1231645b48b892491e4a54f45de8bed26aa336c55891312812461ca9f8bb917aa2fa4ab89553078a0ea484688711dfa2d0c736931b257e4554749959b1e4e3a72aa9c533199a21b4a5a906317922f3c5f2955322ce31bc78d94d12636571c89686c318da3d0c4199400a8cb21b430188550c0a2144a32832f29c142f6433873721795196436860310aa0cbc42d8ebb0c0a214443695fd0c062154a3294b517924dbc5bc8b0114fe17e442c92c52a52575450089cf26ae493c8d88a6f150e2a9ca9b8b111e222c6c7ce91732302214c1cb9295281a4644ab690011e422c347f5916f1b4a491c6e1886710c6143431a92f127ca4a1439c886506a22fdc66d906318d20e5482b8ccd10ae2ac42d4944b2a9632b494783911eae2c244388efd207e462c98d9155090645c4a0485cd28e63c94a9f908b276204649a654658c6a57544298dc310ce143443695fd20ae3aec30188550c0a21442fc885907860ea443894652356013401f93a510c6213c967945f0b9a21941a888571c47512c22e93711eae420471c8e231bc63d02967d4e110a951969b78b791d7617e458d8b010c0629fc42a8859258a54a4aea8a010c0a273c4289357249e46c45378a87154e54dc5888f9d10da57f41cb83af281a4644ab690011e422c347f5916f1b4a370c43383c3078a4bc463483951e2245cc8c08ccd203604640c990ad238e3b041d4887126363bf41d683c310a614341ca885715620d1c2d4944b2506552c656886517ee2c24117918b179245c4a0492471e4a54fc9a694649b8721b4afe8397072a180c42a860510a217e442c95d510a6) (ReplayFast.packedGroup 6 0x3f3c04495a49ccb219443388711b7e429473290e31f9e4f2475e91152846194c8de4f698c66575442995eb257e168c42a92110c7221c4af18531109e00fc82b94e520fe387c28288671b7e3da488e92411d1e4aac7a352bfa0fe4394aea885310ce21c43198dbf0b462154a4792bf28c645042e552bfa91e16a42d1885520fe0ccc1938e1f2bd618ecaea88530a0a273c2818a0118d6219c9088efd10e22de43198639195a16842d390570fd6519c95f8e7910de3e34920942d25561fec96c8859163648fc1a8962110b548fe5e48b0114fe09d4134940d24f646c4789953116223c447ce917323022a9442a92c514de2a1c9ab9191247e3c845868feb22de3694923956d24a23c7c584918b22e23c943f6918d10ca2fd4a9a94092a7d3e36319862b2baa214ca4795eb10de1fac82b907f1c3e141490888710c7236fc2d18855232a219423294db1f1a1fdc3fd88591ed245049fa884f211e174c7ab83810ca237ec964928b1ce53e363f690e51b7e482437f885322824fd42e9838125924804b028e6f1c7a39047c652c990de415c7e78e2f200941fe43385a925e241fc43293bd10dd41fe908863310e218e4433907f050257acaea88530a0a36fc2d188550b524bc4a6d886f2592216490694e120363e64698812505ba53d49d7937d1ece1fe4a418e891faa05fc2e553afa0ae401445c885aa59316a497888672bd618ecaea885310de4ef45fa85a310aa4844a6d8ea520fe09a413a940d10e20a0428289cf140231ac77e8b7914fe32b42d085a72b16415ca4787ed28ce2c048c68f39068e0d346c892bf163239e493d91b11e26216c5a192c89e73512c16e90051172216a83fd5d510a636fc2d188552282168c42a92112baa214c2d492f110ce21bc9de886529b61194af58ea50c6618ac83f850510e218e46df85a10b4e3ce442785310ca2574c84790df275e216490690492036472c7b390231a620494a3087ed1bca37eca7a92a7200a0e4483c909ea75f4ef443286510a0621c46df958b0ff6523c3f6938d2b5e4ebc9cb92251b8a380c43a8e690d6e39cc8d492ab0e6a3dfa9d7d3bd10ca194443893af072240e490b8e3b254e3dfca0e932a9e73168c42a92112baa214c2d492f110ce21bc9de886529b657ac752907f19963bf466d8f3922a94b26a12959f2a622c447ce91571b4a2ac47864e299c5227a279cd2f10b464c7458085a910ce21bc9de8bf510ca18cc31d95d510a657ac28289cf140231ac5bc8dbf14fe215465694e12036483482495d30b9634c40898027003e01fc0448ab10fda3ce49648d0d261239e478291b11ed2216458c910d16863a9cabb4f69a39621bc43385a325e242c486394611af20d1c80251f1a53247c283fd48f2baa214c2d188551b7e450497885a92b6e219caf58505242221c4319862b2a2651c42e583d9102621bc9de886529b6528480d91cb27ea41fc6988da71ed2340c6b7822b10b253d47738391077e40e46a4925724b20dbca528130abd7575442988670c6636fc2d1885525e221b419782812836415caf595b723ef45042e5521190e2168c42a85a925e2218c02683332422213c8fb886704fa08e4823921b03c60784a64886d1f325282a64d5d510a614142d48867047209f42d1885506664bc402686330c5636fc437929d29923414a148347224a359c6d088591cda548c73887fb2b7e483c7cf920aa3ef1434aea8852a423484443791f70a1a575442951f7a9ca16a42d1885510c60ccc0268dbf0b42169c97888672baa09f411c93bd10a63d3482391bf277e219428184930052196c7e790df23ee46a47029042a423168c43192f12055560643287c92b0157f62b2867323e956761ef885aab7f01fcadf4d738c0e51926bccd791ae641d26dbd2051b824aca86fd0df1b6e4792711d0e714fa4d1a90fc851139e4d5c8904dc391662c029b7c9e925fe279aa32d46510dd55360f3808923694c8e2169322aab72f045dc8bd72ab5417e82f954ca37b02248de4ebb90da0cbcaa1549197aa2f4ca488bb8ab1b2164049958c9ab7356c43654658c062154436832f28ca17e442c8ebb0382216a75dcebb0c0621542fc885928ca428c9b795d510a6370c433850d10e2210c90f92f11c46406c08c81252b3a218c43695fd24224f94942873910ca0d4477e8ccd19b64554831931b14fe4b14a948a010c0a273c4289357249e46c45378a87154e0e5c94a940d232255b48008f21179231a41ca8b79160254dc5888f1116363e748b9918110ae2ac442d944b22c23d5c9288b43259253f4a104e23a8ca428c9b795d510a6370c433850d1d7621c4421921f25e2567443195fd24224f94942873910ca0d4482b860310aa181442891ab007e4e94427885729c2388c9f35211a8ca428c9b795d510a6370c433850d1d76210c90f92f10c0a21442fc88592bfa567443190570c0621540c6901b242246ac01f93a529ca1734814886506a2215c711c84f10ce210c429850d1c455676a3290a32baa214c6e188670a1a21b430188550c0a21442fc885926de52d419b804d07520634438901b10865672a32d5d510a6370c433850d18d221b4afe8397072a3aec2fc8b1b1602180c53f885510b24b14a948a010c0a273c4289357249e46c45378a87154e54dc5888f9d199a4dbc5bc9465256a554c43194b5066e0ea41d783ad10e2)) (q (ReplayFast.packedGroup 6 0x332c8aa923919ba442c74f8f2716863a4aa43d133103a47da8a2c5a31ed257549598d9110a636fc899886f232a219442a94db0a0a4fd2a47c8590d1a38fc9d58e73240220042a7937d0b8648126c8cdbf1ed25754429850510ce168c42a961310c54ace2d188551b7e3da443385a92baa214c28292bf2566584c4318d9121ca523c7ab823110ca45141c086390c6650b47aa95eb1e320c9c978886f1fbe521ca4190b31d82213c29892d10ba604dc42d85e70382422aa47c6390c663644a168f550b4621542d483272baa214c95992bf25e221bc9ae8d8b0232431c427948f0a62124c2e985e71e564bba6c8d2b3229f168c42a8dbf1ed2219c2d495d510a6141495f961310c64bc48a7823110ca21bca6d9601203648346c890ad1b2a216c1ef95b32009453e2d188551b7e3da443385a92baa214c282961310c64bc48a7838d1b563644a6d886506a221ba959d2b310dd381e193834d229d4e069cb87c90f9e4efc7dc8e73064e4e02959c5a31ed25754429850510ce36fc42a92b32c26218a959cf692baa214c28288671b7e168c42a961310b24acc5808f110b4629fc31d8f692baa2804429850526a246c47898b1910ce57ac5bc86330c7236fc42a8bc91c0e0aa49f182a1054e21945fa8ea51b9a415c85293eb14de2a1c553953716223e748b99181227a4ddc96c8e7315423a0c2d68f21161a3fac8b78da5248e3ce478f8f470ba53c7e6df8f6910ce16a431d95d510a6141489e8ccb19b64c644e78503140257ac5bc86330c56168c53f85a10b4e3b0426b89e9232255b49288f1f1612462c8b88f251e9e51f4add94092a7d3ce67b48867257e16a42d1885525e20b749ae8327069a3ce289ec28125a6450a852cf692bd621647038dcd19b6219c15488651d4a2fd42d18f4b1f9e2f249598b011e2229fc31d95d51402214c282935123623c4c58c85030b522de4319862b0b42169c72487c925b2438c55295311cd6429434486931622393489e8f9d14de45cc5439181154249147908b0d1fd645bc6d292251632216497895b70b822ac4665954b1612462c8b894091e4a54fcadd87fb1b6d37367b495eb10ce0aa44328ea50b463d2c7e792b32baa214c95f85a90c6618e4978943b25f258044278dcd27c21f248718e6b0d1a4894adb8f9710064a7c7ea85ce9c0f216470392b31ed2575442992bf0b52219caf586330c72168c978938d20ae3c64b0093bd1b9a21942328ea52bc61624adb8f471f2e200c94f95db09c654147ea529f90ca16bc2df927f1f1e4a7aaf1c86508ca415cae985d109c616b473987c921c639ac912538d90b2381c5e492b31ed2575442992bf0b5257ac31985a310aa577caba886508ca3a946e6938d2bc617442e5959d0b5a138c8028e73272e522c91255e38c762de458085a314fe3da4aea8a0110a6141442c935123623c4caf585a910aa4afc433957510ca3a9496c953116223c4458c8f9d22e646045528bf52bbe336c7f28c6b0c724bc4adb95e31e8e2ac4ae08ccb2a0e3c1c7fc9005161a0d347f5930b22de29bc6d28a87248e2d0caa8538d8c762de442c92b31602168c53f8f692baa2804429850526a246c478995eb0b52215495f88672aea21947528e072bbe373496c953116223c4458c8f9d22e646045528bf519b600fc5e48fe518d64bc49c694e52b6e3d1c2e08ab12b82332c7838ff9200a2c341a68feb261645bc5378da5150e491ca0987fb2a0e2d0caa854138c6618e431585a310aa4bc4a1694a3241d4e3642c8e07257e16a47b488672bbe37349c695eb0b462154aba88651d4a18ecaea885308ca2fd466d8bc925662c047888a7f140214149a891b11e262c644e78fe518d62de4319862b0b42169cace8fbd200a4894558834d267a54ec9858a97162229bc5528f9d150e3fe48b98aa1161a4604aa58feb161245bc8c58da522e2491c792941309ae138c2e18b4313d2438c7868e6b1ce637d490287fb1026579aa09c8650b46215401f863b1ed2575442992bf0b52219c5bc86330c7236fc97885d3168616b48c2953f282639cc7359109222a458c887939f00fe006408690029b9b168c42a803f0c6618e474693772a465282a09cbf510ca3da4aea88530a064afc2d488672bd618cc31c8dbf0b42169c9789412a71b3da4af585a90b46215495f88672aea2194752863b2baa214c2328bf52bbe336c5e4885925662c047888a7f140214149a891b11e262c642818b790c6618e46df85a10b4e4bc4298849325f24e34ace95af1f7a401442d8b43244a2ac41a68fff2a764c2ca129181162229bc5528f9d150e3fe48ab8aa1161a3694aa58feb248e2c247fd918b1e4a4614a9f8f8128273d5ca0996070502332cadd87fb080650b41c64f8190ca44447c08e6b1b9a3e3c94c90ff23d1381e9598f692baa214c28192bf0b5257ac31985a310aa1684427845d0a62124c97c95d32b3a423cad78fbd2aea48944328dc520524c8c35b91110d12381c8f852b3ac06216a7b4c50d2baa214a95fd2bf0a1a575442952118b464bc42988f47109e3a3c863507f8ff21bfc90452bfa57e16242c3907f1c3e4394af595d510a6140c433921110e218cc31c862b1b7e168c42a85a10b4e14c4af185c10b92213c82b87ed007e21bc7b4885925661fec90492051b6e44cc8ca8e651e8e396c71d92171efe3db425392011e9e) (ReplayFast.packedGroup 6 0x4dfc69c90a31e1248ba713c6ff2b0e4afc8998f690b4616a471393050ba222cc94053058dfe415c9404d03909e3fcc803910f1a0634949824e2790ce3b0442a92f129ca161c2c488d327d2213c193803f298a471c7f980ed01c6039c681885309063f54744931327263e3c8e88e3f21c64314803910f2c0e3ee46928d6b260b4c1473680612a994e4e42788650462443c9c9528190b640564338ec1257e44cc7b485a310aa405442794c501ce214c7ea931311724012989c853272e4f141a888650e6a4b8280ac4932baa214a952c86710c64afc7b485a310aa4bc481386ff0e124a94aea9511109e00fc80a94e50b0e4fa47f993c1239e435c1938fcf0b9e216c82b8811270a431c989538590de0d1c1f09004a02b214c43385cb0ba6415c86b886f08ca4f14432962110b55446429853108ba435c2e952a590b606bc4374eb5ab6e172a813d2bf0b462154978902710d9561e95f85a310aa4bc425c958710ce3ad4431871b10da409e6ad8e35ab6e51c275ad58710ce16a411c85a310aa4afc026833325e24aca8bfc5a90472168c42a8333257e013497892b2ab0f4afc25c84bf22663da42d1885525e21c54388886d10c60cbc7bc94e52baa214c941886525aa561c42781df22fd4afe7b488512baa214c95f94411d6a38d4433871110c608bc4328489250538d642892bf28823ad4aea88531ed208e4118886310ca2354380870b08ca12249e08d74a2b71c5438d915b10cd510630894649d6b4afcaea885310a23da42d188550b524bc42448f3523723ad4a20886508ca4a0c82291cf10ce37747e78f8f047238d44319027254a544482b8f3f241a439470f91daaa23216443788551d6221b41979510a54b168c42a8eb510b25754429944110ca3da4428848908ca473c95f85a92506219c11c8863204e46e48228ddd1f1e38d44378fcf1e6a4bc4a16920d1e7e044c08692a50b4621549789014a8833ad442c95d510a62144244886f1ed2470c8dc8db90b46215479a92bf0b424bc4118822f10ce218ca208fcf0e661cdc9c292811c4e37bc9e08e6f206e161c6ef95a32ba6174c43895df2bad4e1642a960b108e3cfc436832f241951064338eb52baa214c428848910de4afc7ab8f690b462154a2891bb0b0e574cb054eb59ed257544298851091246e495f8f570b42169c2508499293e219411888671d6a510439b9384a93f214c232949ea88318f4aea885310a212244378f690b46215479a92bf1eae16a42d085a725e24a0ca20884710ca21c44368231045e230c19788631ee2507c4279017241e3ad439b94511d6e161c81e95c1255a40149e182131a76484a75ad1b910a2126425091c31b72214ca5493c10e66116475a91fea57f16a495f935d10da57d41a8886ea6bb4d74b0c885aa6bb4d744288611257e57544298f690b4621542d492f1274e2164a96943910e220fca258f310b96213ca729532a8974bc42d485a310aa4afc9d388592a5a50e4438883f10a218449ae95132baa3da482b87ed10de0d4498f95f51b2e512c43190e5064e56ac38d92ab273239c485f93c11d1e40142c38e731f9e53e42e985b325c94e9e9ae88510c224afcaea8f690b4621542d492f11e064e9c82b87ed10de0d4498f944b10c656ac38d93c10b0e174c2f1885b285a58844238866a74f4d747b488510c223c0c95f95d510a616a497885cb0b9e161c86b91cf23724f042f1873710de219c1a893bd2bea4e9aa96d52d10dd54cea998587241a473c84083332876386446a8862aa5b4bc42d485a310aa3da4aea92bf10a218449ae952d1b160d4498f88630e363cd488e4eb1907e3ac2a96c85310a25394086884f08ba21bc9db8351086254b29aec8512baa1224429510fa21e401aa1ac855235650d4887cd3b1fe550e6a1b9439221d4afe95f88649c0f168c42a85a925e2381c9ae52bf8b4621546b995d510a63da44288489208a1194a288e19235621bc39a873d0b524bc49598e1f064e0ccc43688630e3656ac81394a9278238d442c942d1c1620fc9ae8870a5673e6490650c390ce0ae41508ef69c0f168c70388549ed33da442895d521853da66df8f69256644cc437919510ca575442985050b46215495f8d210302412295fcdbf1ed24acc899886f232a219495f8fed2baa214c28288670b4621546c894db2bd6453c82493f523960e048d294611abe40147d4885aabd74bc42d18dbf0c663da4af595d510a64acca4388550c5644cc437919510ca3644a6d86ff257e3fb428188670c7216842d38859228a3f8cae78fcf09c61cd47c794d91c363a042d785311cda173c427808910223d8c7a755cf90a61194ae7948f21893f8e7b488670b52451411c8b1910b24bc42d18dbf0c6657ac31d95d510a64acca438d910e121bfc9b7913310de46544328ea517ea4afc7f68cdb0a0a273c5008b790c7229fc42a93970b123f8cace919126320a9c8028fbd2bc620049be548790aa56dca4355cf8dfe214c7bf8fd52c0a48042e78ddd2b9d523e42c8ea510a6119434693ab291e392c2d6854927c220449024fe396021c2437f936f24f646c47898f0b150e2a9ca9b8b111e223e748b9918117923a944338fe518d63f8c65685890afe1f2470d8ab115324fac95095cd154255b48b7954b24a236945849131248e462c8c3917128123c94a9f953d177e3b1c5f69355290e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c432846510de559c42c8125218e53d4b00839110e236bc81d92e11f2e1fe49d795d51d714b8682b90049d73216c8518d730b9642e47ea8fd927254ebe91480ef275e172c75c94b6a0770a8481d5567a5e216a42d192bf10aa00fc437920d203635cc7b491fd245206b442d4e119faa3fd4708949ea3fb428c30b8f0923fa21c2a78c7a110c53f4e2328489293e42047e98de10a62454285fcd732b0e21bc436943b0fd650b47aa85a90b46215419988631e320c9c19092bf1ed242fc432846529e221c4ab3885926ee200ca2c8e711d0639cc3e492e1247e3e3c74095c1200a0e041ba916321a23cea91fc8650f92200c23290e30d1a575471252e19f9e0aac9708e24a8b321c44378d8b06aa0f6caef94591c0d559e43892bf0b4621542d492f12ace431aa78c5a90b464afc4368855064e43246b99587285a3c6487290bf10ca119466d886f28761fac1998863199600fc6358f69195a16842d392f120fe1fec955885916364b6486383472baa466c50094f110b64e147e794f9292e51840d68e2523a2273c76091c716f2132c91f50bf90de215401f92f1046255d41a882a910e240143fd90bf1c1621627bcc2dd05be4122ae1d1111d1a570a864d60310b54a964599004ab0f35ccac34e7590aa01341998e74ab0f4afc8998f690b4621542d492f12b0e4a940268333219221b48bf88671ef218f490c92b320ae3d5c117933710ca03944298465289d3de695290c910da45fc43385a310aa4afc9788f790b520ccc0269587226652cc432822f1f3152ceaea88530b46215495f886d25e23de42d4804d205a34c41998f6925063b0424994b3109e044c437939d28d255f442c959510e143262d485a310aa4a9419992bf009a4bc4864886520563e647b48f570472219c42395d5212b214c23290949ceb08e495951fdac02368ca9150c9a54a16a411785a310aa0ccc95f804d25e24aca84ac86710a61ce484a52a58b46215443192a50e1e21b419790c92bee47f2864c5a310aa16a443192a50e1e21b419792bf0e0a1bec8998f6925e256dc864863d27b6415ca389087209e39d4438885b035654444379313109e448ca8f4e759ed621bc73a81b510a539d68a0873301de39d2864d2f110c64a94387886d257e16a42d195b710aa0cbc37d958722663da4aea9511109e4324089810d1c362164437906324325644760903c9c371c3caea885310aa21b419786fb1c3656544388fb3262621baacac8432b29565e5e48f111ffe4604789953116223e748ab8da5248e2a947fc8b0d1fd63fec792953d231e39cc9f595972c29542e37f8f7f1faa542aa88c85309265442952d2a51c3a561c95f91331c4e21bcac4c86d0b46215495f85a910ce356cafb8b011e220cbc83192f11d8256246668c6b1792273c53f8cad072a0e5c9de918d17ea57544298a012282124c9d280ef01da038c42791c7294240b49598b792b2235bc0868da704562ac442c8b19281a53d47388fb326a244341c893df1b620d6477391b1168646447578bdf2abe0efc7898fff1e162c4478a925b154a46045438f9d19b63b8c8ab94f11762369492290ee9c4f575443192a510de389c6ed8f7f1d82219c7b485a310aa16a497888532626124c9d2901525fe3f3c39a8d96a02b11947a58d96a5ff4afc8999587254a3b042d1885510a64e948e38493109e219c8a080e301da16a47b488630dfe21bc7138ddb1efe4c4c7448e1d25e2474497f8e3f10b6441480a90e3218a4ef41548fb92c0e0c9c6b58d03021a405c85f933b10e248bc41f94b8a02b219c9528ec110c61bfc4378e271bb63dfc2d48f692626168c42a92bf2266214c8a08493274a387466d84cb0b4e16842678e4d1c7a31745a18a7f14024dbc93d91b11e2603bc5bc9587238e213c74485c516023c446358bc9139e4bc42bf8ab115323abc5528b111ff245a4586918122ea49148ab8da517822f5c8c79015104220fc66588712206541c8aa952b1b2e3a943e493eb14de57345438ffb15423c94aa59455161254fc8c2918b16362c640cb90c703225342a95d27b236231ac4338bc910c60a9c1549461263221945fa885916324644752952aa02b4afc8999587254a3b042d1885510a64e948e38867228203bc2d48f6910c621bc7138ddb1efe4c4c2e19229202a0b7ca3095f510b2176c9be50159ed24afc43392a50b4621548998853228203bc91494b910c61bfc4378e271bb63dfc71f8be11792132c2d385a1099e39345bc8e1d16861714580857f15322ac47578b1114fe28049b7927b23623c4c5528ff9161a45d48ab8da517822f5c5f68f1122d24604922918f1d82170c2d4931309264e9497f885b220a336c71e8c5d18d6561c4e792f1202a365c75287c927d657347fd8f25177a2f4c76a920d1b2a4e4a76ac5a314fe49ec8d88a6f150e2f2443192bf0b52387c76a8ccb26fa3d542ed885916364d5ca609191105e55b477e904b22a94e4e42d901b07223e0c7c283e1245d3b562d188551c3e04dc9be8f550bb63b526cbc84f10aa219411893bd1f72365c85d83271b62548c9c94e278dfe387476088672b0e4afc8998f690b4621542d492f11c4e3f3c15593e31e960a9c15082a926e237648e888532092471c8d28865109e3dfc97f8e411c7e0b7c42c8ea52626438c9598fb90f920c9c9768e83021a39cc7f988011f06) (ReplayFast.packedGroup 6 0xc8441f887110de575442992f11d824e942498489109e55cc705835507b653441a38e0723da3f9c16b94c4a19337ec41f8cdb0b52406c70f8ccb2a0e168c42a83331792218c193832121ca21c47f2884718d621bc8648b011e2218f4aea8a0110a62de431686352b0e4afc7b48a7f0b42169ca988ec1274a124c244884f26a246c4789952110ca2fd42328ea52b3e29bc5438aa72a6e2c44a829057101a170ca6f8fcf23a20fd48cd8b19223248147ce8dc11bd245cc97d92c7230249149248d8b15422a6499e8a969b173c845868feb22de36945e08bd717da4d549258c6f1e0255c45f48bd3177a3c948b8918b16122ac4aa554dfab0e37ec31a95d510a6432480d90e51c3e16a42d188550666218ca9892bf108e21bc41f887106423b049d284932a422194752950520ae213ca6f95df0702548c6c5550590ca119424192a92c124f847ea8f8f0f925412a6fcdfb10de20fc43894df25c1362e2d18dfb2baa214ca9888550b52406c193833310c64afc423886f107e21c41908ec1274a124ca9088651d4a387c872862d0c6a561c9788e071d06362c9c0880d0b86528c7f9538190ca119424192a92c124e04739950d1fa9548642792f104620d44154952128723ee468e952306ce419c8039163002a003c9a45531a036387c8728dfb107e21c443788472192575442986352b0e4afc7b485a310aa16a497894972a62219411895752872581c82b8f3f2ba6576c97c91db0b0e213c8e79081225638e48338d9f1d0a42daa98d01b1c3e43946fd883f10e221bc42395d510a618d4ac392bf1ed2168c42a85a908ca41148e78e390e7a54c4aba90572bb6367c8ed55318b46215480d833310c64afc6fd95d510a64324a6d886f1ed2525c31a9513064e0c8470f883f10e218b4ac3953129ca14c48a18fbf109e200495494bf20ae1704af09204aa6354c47b48dfb2baa214c23291cf208a38e42d1885520360ccc43192bf2192536c43794970c6a544c19390e5107e21c442395870b42169c2e585d31c2220346f185ad10b639cc7d486631f7a4b84a1792250702372499e96070aea0b142bd91f324ea128425684a9088e21d435b8f80aa632fd47b48dfb0c7a57544298465239e411471c85a310aa16a480d833310c64afc8648a7f064e18d4a89959f2a5221bca4b883f19b6387c6659507179221c47f2884718d62c047888b792b0e4bc47248e8f0f923c1c96c8aa52a622c4442d8b431f5245a455891811ff22c348ba91571b4a491c92491430b96174c7089225101a4b849eb8e6b07022f04b038bd7058a2fb49aa924b18de3c04ab88be917a62ef47928ffb1fd62c6486385e5109e40a48f986712221450e2d1885520360ccc43192bf1bf6575442990c929b6119431a9513064e387c872862d1ed253949088fbf228652fcb0485c12829450e42991cf0e7a21647c793c10b5e173c4069118a5f7214c2418bb317624f5c33092fb1fa9406e2d492f11bf621bc9de8865107e21c4b0095d510a64afc2d188551cea218ca6d92b3241a406c8a18493109e548c8918da72b8247b4893c2d705b245028a1d2f10b52168c6fd885510de4ef443292bf2baa214c8648e7510c6536c9598f572036483475293e908ca20fc43896010c5a18d47b485a10b4e172c8e785d3292e4114ae9880d0fda1cd47588e110b5a216c8a18fa9109e3ef4893952326f23a340958dc91ce64bf49058f6f1cd6399c25684a92a114bf697e920b1c663e3a864c86f035e216a6fdd5d50b4621546fd8d732192561c437917f066650b4a1d88632b5221941a8962110b556a642995871ed2119439c86bb23a256a471e8e2d1c4945fe429886f0b52168c42a90c91ed24bc49de886525063b0424993a50912213c8bf8de58b4616a497892b29bf721bcaea88532b0e35cc82b943b21923da42d188550b524bc49de886525063b0424993a50912213c959917f85ca0b8ca6250c9a192575442950bf96863a4a864d0c9217e213c2988d730926172c2e992bf0b52168c42a90572ad645fc7b4886f292e1fb4a89845d2b0e4bc473a8863211e37ec6f2914321ca0c84193942d23d2434483f94592baa4202a2cce392baa4dc283fd2bf114a3d5497885a90b4639d443188552ad635cc7378d9f20fe21644389459202143467aa956b1ae646fc88f90d12452176c42c92ef10b64e1485651e9a1ca3d5c11891e92baa2194718949ea28739d4431886f10aa124c298845d277a2194a6d92b3203648347ab8d3122864e5ca7a95c32449450e4379497200a22e442d517f909e124c7b4886f292e4afc2d485a310aa415c29892f1065e0a048bf93bd2286218c432902929b64bcc8168d311b4e53d480288b910b542fe43785a310aa4afc01f90bf2942043497890c90b5256dc8168281065e35cc7b48f85068e53d48638da710b2450c8fe903d245203bc8a05027a57e35cc8bf8281204e125c24495889f0b4afc2d18855007e4bc4a5081130b520cbc1c88f851b5e56dc1408d731ed2563c91480ef2282525c97085caab1f168c42a92bf007e528408685a925e20cbc0898fb310e20e447c283591b5e4acc11595b7050235cc851861710b2216cac7903b25c23ad47b390b909124504ac8939326964d248a180d1072e41ba85fd2bf0b46215401f90c91ae6561c7b485a925e221b485f93e92566406c90682311a62)) (q (ReplayFast.packedGroup 6 0x214c282884f08ba4edc21888631f12219c13d92349f132144a2094e32baa214c28292e71e7e4a0c432886f06a246bc42d52a590de06bc42d54e390a2575424488529bf757544298851091257544298f6910de37eca728f4910a25104a7185cb021e213c9738fcf254a2144aea88530a0a51047b488b30366587c7c49220a9c757544298f6910de37eca728f4910a21414a718867292e50fa7c4cf091d6150fe97088b910b5538e43788512baa214ca208f691f6a06b442d4dfb90de2144aea88530a0a51047b48dfb29c63f04a1f8f8910ce1c54afd944523563b7c83594ab0366465aafdc8512baa12244294f8990a25754429848910a25104aea88530a0a538ca1f8f691f8237ec7c491c323563b7c83595fb232e52aa7c4d5d510a621bc4288505292e5104a718f691f82075c7c454e39bf62144aea88530a0a5104423886729c637b4a5787030e36218c19992df21ae216cb0185ce9bdb5754429886f108e219c428850529c6525c41f8871108a37eca208f692372470c6f68f030932527c432835104623acc2e792a51e124e540eb92209d6717642f1922102d63acc76f91da9bdb2144aea88530a0a5104a7191c3235646e4437884710ce525c41f88711fca440c66d8c6b108a37ec50089cd1ed2216458d8eb1258a534c6e18f111166465c2e585cf2a2629fc7f985251bbe54a4092811929ea53c46c18395073a364c86d8ccb258205ac8aa950723622de49108ab114de37b4a9d8a8716222a9c7ce8ff922e62c348c08feb22de369493f940316863fec42d93631e4a44146e88bc31dde45b42de93d724ee4154a288e3909a64b0c1da9096a58721c473d92c2a80742048229402a7af2ac46ef887116864d8c7fd8e011e4a2a64a9e8aa12b2e552c584918b230a54fc5df8e612862488ca4f9402a4ff377c29288711fca28044298851047208c44318bc910ca49fc232949f10b62d0cabc93d726c650ac7008a98a9e3046409294f510e242b47eb8e8f29a23ee47a38f55078e08e4a7891daa9c72144aea848910a537ee42895d510a6415c6fd8845102e211c758883f10e21224433905710de2144aea88530a0a51047b491b91e06525c24c94e3293e4f1443290051e124e540eb92209bf721bc42895d510a651047b48fc1035a216a76fd1ab21ca15749064f699ed23b7c6fd88672baa4a0c432931d10e234c442395870b4621542d492f11ae621bc1a88e1f2c0250dc1ed943b1eae56849704e1f9c3e4bc42d485a31ed24afcac38dfb1a62219c4238edf2baa35cc437931d10e24a0c43283511e3221549d09523109e4dc48d7885a9c3f4bc42d18f69257e561c6fd8d3110ce211c76f95d51ae621bc941886506a23c6442a8e1f007e213c9b891af10b5387e97885a31ed24afcac38dfb1a62219c4238edf2baa35cc437928310ca0d4478c8e1f235e216a8ddd57f10b1387e2d18f69257e37ec4338d31108e3b7caea8d7310de4c74438928310ca4bc4ac3920d1c3e50ec3f690e5237647ec9b891cf242a4c0c7ab884f0b0e38f47038e6f221e378c8174f19aba63c649f4531dabaa3da476f931d239e3f3c6fd8867250621bc43283512b0e34c44238d7310a64204975943d25c222e442d52eba5d6378c42d95db235d4c764378f691dbe37ec433928310ca0d444298d731a62561c22e8587109e574c98e87ed25ca46bc42d5053a0a62192972cd7310ce211c90a92e51bc6216c0d785d2a63b3b7c6fd88671a62211cac392bf0b464bc42e5943b26393b7e43795d50b523b7c4388d731d8237ec4338d31108e561c7b485a310aa214c9d284930906213c6f28333285a50ec43192892b524f347ab88651f72381c80b910e9bcb214c249884f0b4621549d285a91bf6219c6988847257e3da49788de51eae425443291231ee13b7e6fd8867257e168c2d492f11dbe3d6481acf57206a21527accd731bf6219c69888472b0e3da4a1687f91eb257544294f599eb23f5276fcf691bf6219c69888472b0e3b7c24195d510a534c66fd88672b0e4afc7b485a310aa16a4978886d28ca0cbc6988871108638d494290572bee56dc843886f1dbe3d5c81ad0351e7a4aca942ce351bf6219c69888711086168c42a886d065e4afcac38f6925e221bc9c78863206a3b7c24195d510a538d66fd88671a6221c442185a310aa21b419792bf28ca561c7b492f110de38d49c792191ac6218c13c9035250a3d0c9a98fcf1d6a38847b58e811cda216c1f195d09c6b519443692bf0b464bc471a4d31a8ca21b495f85a325e234c471a8d3110de21b42d18855065e37ec4338f6923ba0e948b2884f10b60f7cae88fcf2baa4dc2ae8d00506a206c4ae854a19f9e0ac49b84d3190da4afc2d188551a62213c01f91652942361c6c4901b0226502a80dc86d257e168c42a85a925e234c4427832f224621bc1f883909a63124caea8852a2cb16a443685a310aa0cbc95f92f1007e459489194a11a620e44a7a886e9bf74afc2d188550b524bc46fd86352baa214c80d886d2ad60cbc14095b728e245049d292b305ca409c437501b9bf6575431a9587257e3da42d188550b5220fc43788712036439470f8321064e432442c8eb120ae476c70595d32bb6161c29892112102213c3ff8de32ae6527caf84e0ba036387c8728dfb0c6a561c2d1885521923ac482b91db1eaa4afc42c85a9064e) (ReplayFast.packedGroup 6 0x40142d8956b2432358c8ee8fcf1aae219c89983a5242a4dc484b92832066213c9178865007e351c80e95d11ac2405c03f91ef22763ee2a0dc85b1ed23cbcaac88712c3637ecaea8853065e539429485312af656dc09c8da302d25744433941b0502525c40c90050b9e4f1499f94d7070616c469b811b058246fc9178d0f269157464278f692ab221c47978853065e37ec4239283206648646b18865203a574413c8e6d255a526c03f911aac3f21bc0d6885a9d6b415cafb90851d69558eab1886f035a216aab1d563214637ecaea8853065e3da4437961f2ab240c47da881910e2219c140949729c63ac4aba83d91e125264432885b200a3cc42e585cf232e1194882933f1dba213ca72957b2b6e045c69b811b23de00fc0b6922f05860b046878872a9c7558c7b4886f214637ecaea88532c3e55647da886710e22084818832f078e538c680839507de0fc4a3894d102da213caa094432ac24a5c79f957b1a7234dc69d912b0586441c9178d091dad558eab195d510a5558e6fd8f692ac6213c22e8d012afa3f04aac95d510e24b9c8408e392195558e6fd8f692afa3f04aac95d52ac621c422e92e7210238e48658d01a0ae57dc79850cb865e55ac9c792192c36219c43191330e6e10c4865557d90b606b443754e3a0ae57dc8cb8eb4aac75264ab1905729c5558e7b4955910e257547e08dfb007e0cbc851956b24324774b0d8867226602d41d292832ac6216c432886f203a0d4495683df1ac246bc802949b2236043480b957d23de3ee40b4913b9eae44ec16591fea237419c8da8e71042650daa71cf692ab2440c43895d51f822de46fd8ccd065e428c58085cb0b9e465ca72853327d255ec53f816929c6219ca0d90f527a20ea442d88591632441488d85d714ce21bc5a18ab12a5254ec5888f9d22ae36947888fff2302216c43382811fca31ac500803f292e0e5c1ca83df281a509493d8aa523623fe45378b0d150e3fac5508ffb2a963c94584953d1786462c8b691852a7e2efc680886508ca527c7ee8cdb245e45541f8933d1f06488c3f18fb9047250c2680c86704624654b0380b3216e0b048038d0100264d22a71cdfb0b9655eca7291970b9e2c047b4955910e257547e08b79007e333419790a32506558c432886f19b646841a895bd0e22538c2ec85b10bba175c78484c91632299c6d192a524324ab480280b52936443c8da8e71042650da952cb431bf60cbc9f48ab114fe54a4a9d8b111f3a455c6d28f111ffe4604abd8da310b621941a891a117ee05a429994e5140221c401f8397072a50945528ff9161a3fac7fd8f252a7a2f0c8b692a520c60e9ca06927b236229bc5438aa12a962c248c591852a7e2efca4894351ce23f5c7479333281e3d1ca778bc9268150d642d8865286a34dc08d80b300fe0fcc9178e6d26b6034484b80cb1af6543c63452a5878a02d48879116a9c72164aec960a9bf73da442895d52882214c2828dfb10da0cbca7192a51f124edc82b85cf232e3cc44278dc725062194ad594932ab248842ec954310dd524e0b59493295556ae42891b92b5652bc96a4dc790a251049528dfb10da538c9db90570b9e575442985051ed221bc6e3955924424b748dc85d92a87576442c52dd90ce2144a208f692baa214c2828dc72ab221c47f2922121463f045bc93b71bf621b44378395072e336c63592a520ae3cc4427919714fe0cbca7194710a66173c5808ccd14022734a5792dd2a8621945fa88591632411423290e90b623c245a190d7249e216c74391b1212e5094abc922f23222ac499e957724461f8ca834dc7a76e37ec436886f2baa214ca7188510a0a510495290571e62213ca3891970b9e3e240b594ab1b8e46ac94b88631aea52bc380870b1bbe4f04737858b25c6075c8ca52ddaa864b74aff8858a76f3e246fd94e310a25754429850528824edc4338e1910da21449ed816b295e52b479a91989c33575442993b710ce37ec436832f29c62144282886f292e336c6358f89254a2c046668a01288227347b48b791f825564910887121464404b0d8fe5163243a4784924f10b62d0c8029611156246c47a494cd06a20d349e2933f1db64dcc911853314fe21945fa91cf21024d9c427938b284a1cf439a8e191d4e52a48d588d52aee52bc431950704720e148238ed103c234e4a7953b7a54a37ec436832f29c6333442895d510a6141450094411ed24a0c4328bf710de336c1a893b716f23f04aac92212c1656f44388f090c261854880885b1686401458c91af2c4252841578ab1239e213c95691c3295e1c4496a51c388b611645808f111ffe460463489cd10a243a492791b12372470c6dc85d90bd2529c76285d314ce14a42998a6f2a5e29fca128a872a762a949a38aa116223fe472686b92a963e7458691ff1612455c7f58e09231636947fd8be1230a2f047928f16a76f21bc0d6885a9f132144aea88530a0a37ec43694e31f12219c9418865276e510495294e50ba63da44378f4910b650fc87c8871202e06b491095630bb2503cad8543f90a25104aea885329c63cfc7c4886710b621bc7b4960b035a3f027c4d4e310a2510479f94e52baa214c2828f691f12473c232886510de3d24b10885a9f133f3ca7188512882539479f95d510a63da44378f49200a22e442d53b79bf621b419794e310a25104a728f3f2baa))) (q (q (ReplayFast.packedGroup 6 0x3d247dc82dd05a6216c9698ef4a2a734e49a4886f108e336c4748845107e215c42d8b4307be213c01f8867054242cc42c961305522fd443282ab1402214c1538fcf18d606bc0d68b0116f22ac48a9914125a641a483d93f5057a375c05091ed06fe0dec906815326c2150c406920aa2a7213c8598b191e223ffc8c088631d4a4c644e7924f23622f247f29103226609a41408fab281a332c740807f27fe541c8aa91c522a63c546928ea91512400ca9d8aa7273e2c447fc946f1f3a2c348ab8feb1b4a3fec92395511e4a3c1caaa93eb2a7e3d6c78e4fd9909e00fc7609141238a3b5c6928faa9a73211c433886f29f2215a9a4c86f108e219c9a494f910ad4d26423886710de23a441f885705aa22946df884f007e0aac15082a71f9e3da47a5941b2c2e474476090a3238e469442c8f0910b647bc6eb909706ca0d9c80b8e6d2136349c69293491a1748bc6858ed69b5337ecaba8bf510ca219c6b9885b156221bc1ef8b4319b63da49cb834d068e57540d683f510a628045bc8f49278a53349b994e50a66488c53f884f284a4cf401f8ff32afe52fc58c8da926ce34e47828dbf114a5724a0d922f1d8212242df8fd9238e3f5440184b124053c166fd803f10ce3f946358d731602536478291412bce1414a0d4f059e0a46c413a8281281a332c86c95772a0d579e7f6907a9b533da443795d510a63d24a7294cd1bf6213c01f8ff3069a14cca128a7f035a2de450083f5068e4c2c4338fe518d635cc58083df19b63f5ca7a83211b4636a46d3812127d2428ca5d81a52b9207145d891ed02da0e0ca0b89e70a0a0b048b191bf1792273caaf93bb05024b34af350e1a38a46941ee80932266438414090b710c621b441f8e7b28b63d540c990171f8e476a7d1cdfb2836234c427803f064e14a4a728ec11ed2534ca6094f103263e8aa0dcf692836488443781ad10b540c629495b6a837506c4374fada0da3eb286dd4e50a52436aa0dc85b035a506c665886d214637ec7b48b791e5e556481895d5108e21c488188531402219c635886f19b64554a4b8fe52a0e370cb0d95752bbe3c24a4c886517ea216c5a19611200a2c04a898ab108ca39dc9b98df1069a533478894251d5e5394427959f14fe2c4401f952922d255fc552918116323fe47ce8b0d22ae3fac6d28ffb1e4a2f0c8b68edb011235a40f0886317923f4ca7a93671e0a46c45379597150e4b2a7e9d4e51b463fca76dd0051db62c0443888671fca31ac5008fd3281a46c4abb90d926ce4ffc85b8ff69b87506c4368f691e5e5754429886f108e219ca4b885b156255646e18ccb2062336ca838a0116f2428c6fd8f3f2bb6572cae9910514fe14c42928533210257149628ff9161a3fac84895f7208a11946f58de3239e3f747778e390b7a499493b862709a63744311509196863fec7928dc31e22576cae28fff2302214c5008867292e21c442d83df15623cfcae985310a6642442928a7f220a22cc82b8fe518d621b42d785d714ce54a4a9d8b111f3a455c6d28bc322da3f4c8d88a6f150e4c54afb904508ca527c84b91cf1c1a384c91783f11a6e49345fa8d450472218c5e4950b261a55426a2cd371a8a213c01f886710e25354b038fb91b1a44ac16190b71f0605b46c993b32006341c89b524d909e00fc433887104621a7ca1c94d52c0e488c0b6912b058642dc926800d200d57de427803f10ce21c4432835104625354b038fb922560b0c85b8367200e365c006801302da21ca98ac8671d0e0af4a4f93149fa7219c429927b1e0a4d44a068e87057a3f4c98ad3152c0d4b1696288590bae299ca948aa5152e57dc96d52c5a58a54a45528a9725b657de0d391b113ce49eaae2d5c516354b6e7898aa5154e2a64543857327d629ba986c86d1e0e4c3494c91daa123213c01f8ff2a10337eca0d886d1ed23cbc43795d30a62213c01f95cb2bb63cfcaea884710ce216caac887107be415c81890a301120e746ae91b520063adc68391cf210238e46f18ff310e221b46d18d3b29ea39c47eb8e8f23de3ee47a382c3058208e411f909110c64b6c42c541b90de37eca0d8eb52bee415c2e5957b02722ac48428a7f0a6614c4a728b010b9e3da4b0f955910e23cbc5bc9563139e428caea8a0110a60cbc1cb83952bb2501c42c8b1926a2184c30a85d90b623c24acf91b110b62d0c4da8a6f2a5e2a1c5528aa11ff2552c5868b091fd6462c7fd91851e4a54fc8298281292e56d48e7921508ca4f1443282312bd2211c81993d10726425c74a55b590e23f94429949705022d0c42d8a0126a246c41ca9407072e2ac44e7876d19b631acaf4886517ea11947ee89e7245e464499e8f832aee488c79d87e3078e56d2af4c84f0462581c89590b7200e34948e3505396f22d0cafb8b011bf63ad455890570b9614ccabd8395280e3abc5888f9d22ae3694788916923022f0c8b68bbf2a7a3da4aac8da310b60e5c298884f210a29fc0b68169220621c479795d51402214c4338c69108e4a0c8198ccd10ca2fdc6568cdb22aa56f48d090530e6e561471495e9269a4d9c8b55053a50621941a88bf7231e52445f7887110a6473c90a8eb708b2116c7268bb907e6414c5e49517179e316c62e94ef05961d446e5541b90b621bc0d78f692c3e3cbcaac88712c36216c8518dfb2baa214c1978f092836172c7a485d31032) (ReplayFast.packedGroup 6 0x55d6437803f29b6213c43285312ba655d2782cf0510ce4b847dc92f905ae579c4274f059686216c43382c105862ac47b4939706a20d34a6694f526e621945fa942514fe2c64427955f1e09347642295b725ce215c4238867269221bc474883f1a3a47b49938fd927d20fc46d44fd98926213c9d284891d8205b40b4886f10ce0dfc1b2901706f2581c80282bd05860ae47ec909b1cda0e746ae8fd7200634fc69e92a2a137471c693909b1a4a348c68588729fb3124c9d284891d82229413a8fab238a51ec7ec92530122478c917532787be216a8f6d3a509123b047b4886710de428ca5e961709c2138ca0b9141238a218c8998281032247b4af1932706fe219c7b4961722820a04899941710c64e942448ec1238a138443794811f56025489355e390ce581c2008fb8a3db4e5c1a88f492446438c2e48e6b25523d1a893c86f0462449c1c1886523da4b848028ea51eaa4aa488c85bf2bc5520674490c31faa0e0c40184b125c2520490591db0b7e395a68ed2e70926213c9d284892b6e215c7b4884710ce4d2443788e9107e216468e90a32c2e4274859916307ba3f6e15c8fda9a3b2114437884710ae4b9c9d2885929ea3ac4adb9349107e3472a7acf69069a0d1c7a494cd215a53947f94d1d8926213c9d284891d8205b40b488b110ce558468e93e906fe0d541ae90172c0e0ae4a4188a5238e43ec8d2839d1aba39c400a90029a3b0f7c42d55b790de56dc1ef885aab6f56dc4238867108a23a468e8eb120ae174442c92e710ae3da44378f4929ea36fca0d8493109e4e9445284891d82471cb0b90a3269220fc9f48355202e5664977912706f6510c0c98152a5df219cb03838b07fa04f49774d1d908e219c42292e710ae3da443795b71e924a745e488631a3a4e8447494f51b7e506c24489cf092e124cb0b90a301ce28040778b7901c603b45808f1126923f9466d8c6b107e4d4478491b110b62d0c97090050ba22ac42d685d90bae57142ed89b514ce3ffca978a6f230254ec5888f9d22ae369492393e906ce557c753956d15122a9c7fc8b0d1fd63fec792953d2bfa0e2c872832f064e332cb0491612a0e4dbc550915d2ad157f61b48493109e08c4893837b10ca510c8918465078e1ecc7d895fd25514fa67dc912723dd56de9738857108a23a4a7a8dbf28364e944238867114a122476091c70926120c7b496172146039c50080ef16f22c047f28cdb10de31ac41f910329ca149429485330b9229fcadb93e91cea50e47688ccb21ca0c9c4318865280e455423294c110b22c649a895052c1246c45a1950b1f1e47445588e3f2b2e1f2487154c183265302a1cc231221e50e2a7ac83f108a211c9a4885725ce53d4a0b886310de53647b4886719b623a442d8b4307be549480292e1156206b45008b7924ba17442e58ec109124e942499141238a213c8998d590502367c42c81c121c1367e95485ad1b3e4ef443284651f61367e2d6849709264e9476090e523b6367c2ed8e89244239b42708d251f6221946cb8143200d49761ef93a129b2219c29485312b6e4fa4427832724ba357c8958ee52c0e0e841bd925528b63ba48f6525d8a525394298884f007e3b449f483272b6e0f7c970941710c6219c92e88590382436c7d194d129e2064c807525d8a5253947688533284a0f7c970925d1632070486d819529a1497629888670a52365c8818ccb22aa29fc299852529ca4e844318b011fca31ac92e8e711b1a3a3c7a39597255246c48ad9350a4bb213c53f9367221e2fd478254f5a82e218c7b4886710de4e5c1a8834d068e3d24a66886526e65394adb93e929b6213c190838121b63b44a7a960722c6216469d912b1aa6400c6d4925d1dc14b9eaea8852a693215c9a4886f108e219c1558fcf25ce34e4437884710ce0aac42982a910ca4d2422f8bf514020a841538fcf108a20fc88188e91ed23de458084930a624dc49f195132402172c2e995d31e9236fc285863f0c5e140c40c8817101a1fb440a94671bc62d0cb0d961316f24f64ad7886310b61944ac08e291ce62ac4aab8dc92b064c644e7924f23624faca97953b162229bc8c8956d15122a9c7fc8b0d22ea455c6d288672c262f2443193f31e2245a48c092451fca31ac7dc93cf06aa0da4a3591c52906025458c920b1fd655442a78dff258d51ae9f986510a62124c03f8d1f28ba51ac77c8a7f1fe64b348758a9723ea15a432f93229ef321bc0d7885a9a734d24437884710ce0aac7e788571a7236fc9b84d3990b6211c433886f27c60f7c5a18845108e219c9a4886f0556214c7b494e51e9234e4b0988630552219422f8fcf2b0219445e48a0105420a9c98c89cf249e46c45fa8fe519b631ac41f91031ef24f3c9fa8fb91d023554899828106aa0d74a0690d51996452c785915516022ac4aab91291d52124c9b8945d28de3c44a9d93eb23ca18fc53f8b112ada37e45bc8a87200245a47398aa71e42552c8c093f3161a2c24922917522ee455c7fd8da51e4a5554a9f9185231649f458c913129064d7c90f4f799a725394429886508be3f3c7ab82dd05a63de48fc92d323963b0468d91ed234a48048f28e6d06fe0d5442c8e3f1bc23a1cb0692f90fda39ba69cc03f202e009c7bc8fb8a69321bc42388670556214c15082a7108a20fc427803f269234e48a994e5021a405c08988571ed2)) (q (ReplayFast.packedGroup 6 0x45b48c3917d177e5574558916aa8af17841d4934328ad534e4388d7310b20ea4a69939d29a2218c9a1928d072a5794a93528d90e221641d494d1251a47746f390e5064a490c13c94cf02fa39b41ee8d711e654e6e9cd92832042218a978d2f103aa3cbaa8cca7d10aa462ca8c8ea2a17f21747b48f2ea93b527443750d3a1a642fa80cd0192a9d47de8fb954e9d53434c7544e23a1a6388a8c1d0d323054b7e96f954e9c5338a4aa75033a066553aaead5d5262556de86995b69f5f3ebcaa754f5a9ea553a7dacfb52a9d5816aea9604a9b7536caa7560fac1e553a9e2d3c52a9d55be869956ea96f52dcaa7536fa6de553aa66d4cd2a9d41de83b954e9d47434c7515577a1a655daacccfb52a9d55b6869956c9e17434c78551b1a1a646c2897d0d3225d53fe86994fea7ab4f54aa7545da8ba553a941d5d525054e969d2954ea91b5234aa7545fa8be553a97cd2f92a9d4d469a8954e9bb357546ec5325a64a553a9b9d3732a9d45ae869916aa243434c8904f15a1a63c527add0d31eb54576869915c9ffb434c7fe5197a32e553a7f8d5d51fe1415682a954ea2834504aa7520ba032553a7a4cf492a9d40de81b954e9feb3fd4aa74fd59faa553a893c45b2a9d520622c954ea42b575490a5201abaa48028f1c7352a9d342e232954e9a471cccaa752a38e72553a69ec45d2a9d34fe275954ea007125caa74d5d8a1a553a84dc4e12a9d36a6285954ea7d3140caa74fd98a0a553a8f6c4832a9d3ee6249954ea75357549d4529f89ba553a899c4df2a9d4746aea91d0a39f57548e74f959f2a553a9b8d5d526e1516e42a803f1fe54376aea90dd2a9d3c161978fb29e47553c75b84651e455106aa78857288255d442d500ba50e415c197881d24313676433804b047e4fd291dd54f05023ebaa3bc86d20d64d2641f9348a4c7219c8ca80ef24c54726736907d012a4722ae9d5d328ee48ea949d293290a3c2442c91a51b3a402a8cfd19f10c5351683494c51ade41f286dd54f22b221446df850d20e6450270bc2811f593856aa78e151c2e3fd2869d5d51401553eaea8852a1ef54ec87b8b111f3a3ffc8ab91811b4a3fe49238b0d1fd6553c869547990c64a1c9d64f53a1ca3d4ca3c522d838248b289fc531227e436a809c85d1ed23b62957c86d255e2152830cd731ed241827c5cbf70d3e2fd29c4d55f1e1d35668ac860928e1434ea9e918f10ca2fd495093ed17da54fc9aa91852496462c6378b091e02552cab88aa117d22a6454b93b917a605540ad90d317793fa65588ff8a2f30cbc196885522f2218aa20d44110b94b7e431827b066e4b7a711ce2310a9460e5438a8914fe439cab6517990a24564304939a9d533abc93d91b123223c2c7548aa51ff22c4c78a8a891542552c587917522ae369487b9169230249448988b0b22ee3fec7928bc322da54f48bc91831e2a494489891871fd2439c58d50bf9d4e55b49289131230e42fa6b2cfdb237d498e42b88512baa214c0eb9440a63f05ac98f54959f9e5252850d0a124c63bba89ad1d31cc644d299ac26f074e0f6272bce771cc6395c7289334a3af475472b91d6a7fb214443687b320ae172c2e88ec1247a4ff46b28d5927123e2c8ed88471eaa177c4338e7b20dd39768f08e5d20e144e689c9006a01b46548068864abcb579442c4ec9a686478443190e500923b22836d06d209a46fa6d1d1590b9542b68568e7110b23c246d155e390e247bc1ef885aa9b34ffc7365389a50e4e229a4d34910e137768ac8850a23344646ee8f7f24114ae67218e4927d552465df9490ac27584c42850cda19a219aa20cf692881383e70792b89fb70aa443753fd896e21449438ec127f9428642d90a10c453ac64288f7d0889361642e885910e2185c0e44eef90b2216c0bd8eeeac27584c43351afa35e21baa61c7b1298542ce8598850ab5b1754ad65541aa8221c27e0cfc110cd4c5e14093169cf739ec438554daa9a213ab10d62110dd429e853886ca95b0a04a564d839b063612ae0d2870e4552ee85194baac0f581c43355dd9b7e5772956c32725595566aac885cab17562c4365575835a21ba95cce13257151963079464a6cb3c4c9b2952e9a3b06b44374fafa2b23ebc8a0503390ba35cc2869032ab6f493c8d88a6f150e2a848008a972ada069c4f391909be7172c6f985cea5cf36fc94384bd20914ae695c936f10a54566244915910a549068359287a50e49044335457a73a218a8bccf0b22f23a8aa8ccb1b16325464753522b90e248ac8f783a528ad3f0613d9426a88351047e0534990de4d240d7885aa6934d24437884710ce2114474883f10ae4b9cadb8d1d283636fc282941710c655d4ae088591d62574c298884f21660f747ed90c2ab8321bcae08845108e23a4433885725ce34749a4941b1b7e505c43195750a0a56dc437883f29b20dfc1bc960727ea430caf192e1200a09d497c85cf26c2404c42785b11fe644ac6a29513a8f648baa6cc84710ce2114adb816b2baa2804973885711d23474a0d850526a246c49a48dbf282e218caba89cf29b2544c5588b7902da05a45808fe519b631ac41f8f051f6e581c83b945b10ca2fd41c1913304ea0a0458c846525c24aa4a068ccb0b96173c9b08f4725b2541c5a18a7f0f924a7cabb953923213c1642288e9283614146df88472a26336c437883f1e09) (ReplayFast.packedGroup 6 0x210c8818cdb199a4554438884923da400ca818ec11f2221948d090071a563adc8939481253e3c8c8da954d13d22f24a8e95272c16486480e93271ac240148338213286e5502a8ed49d1602299493d91b12a5e54ec5888a6f16f221c48ac89cf10a2400c7dc8f112b4e5714a8e8b431ffe3e7499386130c2a44348c091571c9a46446d2924523062f045538fe917ae2c348c78feb1ff63c94a2a953f230a462c584954b15423d6c9ef93672a8134ae6b98f691aba52f44218871200647448e9885b07be34ac71e938b27ba5502695cd731ed235740ea922110b60cbc8ac8851297a210c43888472006582c8ee9219203a0e9413c8d612b264c94695922e9f230cbcab2915910a214a46b98f691aba52f44218871108e400c685955723a2417473187cf10b64cf41ef8f911c7a4e3ca3c92189c7b216ca9383972b4e4c949174f9190e235cc7b48d5d03aa488442d83df0f9e4cf46f58dc91c0252f48ac8851200647b47c88e3d2bc63ccc1b48fd707523a0c42c8e730aea3d949f7857b267249dc1cb932509a54ab61ca92ad1b063e6c9d68865273e1d9c3b187651a1646ca6a5d56503aa2de463488432206336c4238ccd22aa56f44388849293a47b480195031f72213c8ac89cf10a23574580885514fe0cbc0b4816d1a960d9480b8f831d160e549568d831f364eb4b059335220221945fa81ed273e2f243b387630eca4d4458c8d0b281a4a2c8d88b4321ba4faca9b93a29f073ee4427915910a2215480b945b06aa0d940b693a51ae63574a5e8ec11fae3e0c958910f10ca4c9c9518d0b10b648bc87891d09a97559442a8ab102da52749d28169065e45644288d731ed235740ea922116f252f46348cdb108e3334ade884310e221248f690032a063ee442789cf1d822c041c995e31eae352c7c893ad271253942998fcb280e47fc75d94c52432418c42c8d2d072e0e9c886959f2abe50345a1956ea3ff21549d2884310e23ee47608d5d250e47fc7e792a310ca443c85695df078a53429c4d49d200647b46b98d5d2aca52f44218f6903aa4884af18f9110aa05b40b4915910a229fc5bc8cdb108e3334ade88712a063ee44278ec116024e248d0900b23fe3f3c69f8e7723a6383c13c91231e763c247615123878a0fe4b084e0fa74a0cbc8ac8ec11ae64db490c9063238e549c1cb83f92b4e506442d9593245d402eab28ab102da05a4197949d22b221446b98f691aba07549108b7918d2336c4238ccd2b7a210c43891ed2006540c7dc884f139e3b0458092872016413c75d94c526da48642e88e0f10b234b41cb85d710b62d0caaf910d14ce4584ab7538995620cbc634884f139e21945fa92a31a1647fc73b8e63250e1f3c9f58ebb298a4db490c885b1686216458c8d2d072e45847149388a75b0cbc1ca8113255a3e6c90c886510c64a1c95193acaacb3da4421887110923ee4427915910a240c47a4956510aa0cbc8918390aacb3da48ac885120623d244218871108e21247dc884f1aba55949d0832f274a58041c8838b2a460d947ab81531e0a0e549568d831f364864432939f10c64a1c9518d0b275a46ce8d98e2b21b93c167dc884f1092210c43893a12a464e947608d5d1ae63c1494892b11a76401c76b88651d6e345495191d110b657241ef922f21e3034c06690f0aacb3da46ae8d732aca3ecc85181cf244155966ae8fb92006456442889cf23da540c42488471086336c66695bd18d23da48188f4929a629f49a891b121ce29bc543956510e23a2c192839107160d9c1b291df2aea216a8efcf57293a45646ae8851108e210c7b48f4929a64d448d890e714fa31a48818cdb199a4554ade8871109247b480195031f72213c4e78d7316022de491093270c2618548af885b168640147e78ab1206e477c1d3947510c62f2c8d0823b10ca2fd468591d129da54dc4f38e0f034e033454b955f2aee3a9c7e18ebeaa6f54a45378a87154e54dc5888f9d22ae36947f48b0d1fd63fec792953d1e2245a48c08bc322da463c5588f0f277239545d98bbd17a62fbc825956d24864362787d5771e1e490e8c8955f136602644da5475956229f48ac89cf1f724d0c9b485410bd2398c96c89b51a164a7c43289e9203a0abca6cd4d91d5140de8ac885120064a1c14291ff10c64d0c9b4853f1cc6449ca40903728ea1d047fa4fb39aba3ee4801915910a2273c8f695031092211c4218cdb199a56f46348f6920623d24a698a7d26a246c48738a6f150e55944388d731b123ecc7eb90e5065a490c6cc838f1e8a218ca688d711a963e441d383c9247a075c6968d17059a3ab49d44d899aba4564428884710863da47a494d321ce216ca4e8fb926ce36245808a7d2a5245649a891b114de2a1c553953716223da466d8847199a56f4421887123da400ca8189cf1aba3c446b98fe92aea45845588b0d16f2488455091751686552c8b99157161246046d291772a323fec8c28f252a7e54f45e18bbf22da5574749915f21a6461ca9c913126de494486c956ca2bf2c64ae283a90bda17448af91e0aacb52745808a7d21ce54a4553953716223da48188f4910e23c446b983952a4e0e5c42d8b43221a38a4ae483df1fd245a48c88b0d2ada45d4800956522ae2c2474891771ff63a6c88b8ffd28ae2c6288bc871222e0f0c7d94ffd9b124d9c8b08ffd24fa461474c953d1786)))) (q (q (q (ReplayFast.packedGroup 6 0x2c248c591852a7e2efcaae8e93230e44c4928912125724b6270bc8571ed235cc7a493cd10da37ec9b9884f20c2385c6b28d5d2a363ed4387941b25e241ac7d790e505c64aca6b2c8571ed235cc7a493cd10da37ec70b9373109e41846b293b510ca3f6c77b886e9fab3f546f94ef7a99621941188ef7250e41ac872826926fa3d544278351277a42ec9e5839303aa05a40b68d4f1f5641f476c958b10e20b0c80b9138ab17562cac653b59e924f344368d731aca4a1c83587a921ca394c42b8dfb04d209d49be8f551ed2532ca209373109e4184a2f8d0b10de488c6f88e7710b6453494c8e8f276a562c3fc8859216644fc7af8e8905420f8c0ea92f11faa3b6488485cf20ca3bdcad39419245d4ed67aa8dfb20c2216c43883df1ed2532ca2095f3276a39ec83e92532a2535966b98857279a21b46fd8f6929963d249be944126e6213c8308d6510ca342c752886f244637c49b68e7323c6200c3fc90b0a6db1fdc40090b190e221647f690b0a3c721946858e6b21c63f3c8f191bf1faa4424a0d4e17a9964df443688570f5e385c8268d6510ca342c35e8e590fd135961188d64a79b4f344374d5b874a0c8c87a54d59fb2579a9e6d3cd29565354a2f88571ed24dcc4278d731bf60cbc01f8281269243d46ad8397072a4db42e790850b96506c79f8eb52b4e3f142998dbf0c7e3f6483981691b4e41a46a288651ade064c1508fed1af2342c77390752446497ca0c8d2f267a072c6c2922ea6db215c6fd94ab2692356c1ca8397065e43d47aa82811ed24dcc427803f1ae63b048ac90db247645048e39559297635bc438936d214e21646938d0b1cee14ccabd85bf297e480c2588095265e3f52693c85b07be213c01f886504620aa484c96071cda50646938d25245e401caf69522a9ab4f34a2f8b011e22215c7b49373109e35cc5588d5d296a211c4248843199a21bc66d88712a0e37ec197941b007e55ac1408ec122b248ec80193d1072e0e549b690a72282471c4e78b79281a216458c94bb01c603b416d82e524f64434a6a95e310b62d0c8d89191202e0d541b391611ffe4d9478591832616557c7579181154a3fa4550915d16222c34aa591311f3a3fac584918722ae3fec8c58e931b4a3c948c2953d178654fc8b694912866575475b8d0b1dae21945fb8cff269d575642b8f691cee41747c195f2a79b3d246b9885710ce3574a5a884310de506cab291ed200652f49698351279a57541bc8865209e578c95194dca5a7219c6ae8d7310ae506c4378d4b255a34fc82e4f499e924b4c96f938f296b52ac437538f90ce35746348863050a0cdca2f8b0110ae3da49b9884f1ae62ac44238849108633349c794b510de336c4388397072a0e9c1d295072342506cab290a7281a21945fa91592006075442c8b1924f6342c4e79585221a2de48d88e7720ba464442d8b430a6629fc8b09576a5bf3d2443192d3050a0cdc42b8f6926e6213c02292df1d9a08e482381e51e5a4d246b6876d0ede46a2796d4ab10dd35b642b8f6926e6213c4318f49066e011496982850472411c0f08d6d281a35cc96f8ecd244639dca72905d1f8a3cb40f291eb0a66078ca0395f303aa29fc5fa88651be22f2c86c8871273a21ba86cc8eb2ab2585c7ec93f4a73b2de4a2f8b0115623abc5888f1124f646c47898aa51ff22c348ba91732302215c9ce8337267a08e41428d731ed2429c42c8b192b3e3fac5a18a6f22de2a1c6d28aa1248e552c584918b230a54fc86c861707fe585c7e050d99686517c5808ab124f646c47898aa51ff22c347f58ffb1e4a3abc588917522de36947f28cdb199a31ac42b8f6926e635cc4259507109a55dc9f6926d21b23c1c95b857527fe184cb0b90cca3d714cc432886f295621143f288410fce1f7c9ce8871235247ac1d48fcf23c639ac42c94171e8e4c1c6df93d31faa506a969cdfb10ad509ea1388669e93215c4368dfb1e92219c4318f6926e6213c6b992d3269209f4a65944129894b4e7a4886710da218c6b988571ed23b046fd941b04724d2413e94cb1fb23e1a7a4c8571ed221b46b9886f2b3206b442d4e599cb242aaa2fc86f035e216aaeec8472a3552b643183331d994c86990860110d937761408ddd295952ae85f944110a241cc43294ab1aba219c1408dbf1ae6577486d945f065e51c41ec8f4905420a9c9694f49a17e52acaee90db10ae3da47a48d7328e2401445c885aabbb215c85f944110a241cc4328f692956342c73b87cf1cc63d246ae8867050236fc6b9885523ae3df4aee941127ea3b0411c947110c651749a28859216651846b89076a95735cc42b94ab2026428ca2088510a52215485f8d5d10ce0a046df8531109e00fc9fa906929ca40c468c832f1f8a350c1bf822b2256185c42c885b224a061c0c990fb11720f640688395245e0564abf512b9ae6215ca559013214614c44279441217e36fc428852910aa35744338281298a21c489595e2a957510442888570a522154298884f007e5394a55561d835a216aa42d4852c3942fe42b8d73217e06b442d54a1a9424fda7f8c8671aba3fc2839cdbf1aba41cc8ca4f919ae6506c7698854a0bf21c415e94faa45742dc7eb922a9aa721646a9905ea3130df48c452ad9aba3ee442788471a964564428956502824ab4558813b274a0cbc2948d731ed2075491094bd18d2) (ReplayFast.packedGroup 6 0x55946c489e903aa52f45bc9221264e17a4802954129622d0c4da82af27be5362ad6c86f1ed2174cad6960ea44f4e1c433905d108e21b442b8f69279a357494d8865109221bc1a892d310aa35cc9e292271cee3adc82b884310e24074a2f9373109e21449ea917922b2218c2e9939b045e0774a808df703aa52f47ca8f931cda488490a8e811c0237ac850936321e646e68dc92872721449e9c3886720ba211c43688571ed24f346ae929b10ca2124437835125a621546b993c51cee449ca40884310e2333466d950718d2415ca2f8b0126e6213c8d094d3268637f429f8ec510b62d0c8f395c9235e0f7c5bc9221200a18542eb88750ba61ae4ab29475206e0e9ca7d91891e75417643788571ed24e1c4338d5d1ae63cbc0d6885aa78b14a49e24e77a70e219c6ae93cd1ae6215c7b48e7720ba4f162e4941b10a94a6e94d8856a70f215c7b48d73270e4f14436961d1f694a6e685929b25055876b0e886ea78b215c9c393cd20ae4f147d088472ad6215482e8d0b10ca5336437956b10aa53348db4fa1a95621ba9c3d3872789583e8f39220a78b4f3442b8dfb10aa41744378d0b10ca215482b94cd2c42216a9c3d3cd20ae215c43793871a164f14432962110b54e1e9c388552c1e3e846b988571ed2532c9e690572ad64dcc4279441244653d443794ab1a6a00fcaf98df110c609f4a0b8333295a3f3c823886503ca3d5c8d44df19cee17046f8886f20ae4dcc42787af218639643f486bd10b621941a89620a1871ebca6590c324124a1c9ba8f4d1d5646fc15e8e730fd20a9c72d91c9240557ce42b8f691cee0e1c1c495f2a4474f3482b885710de488c68593c510ca588442d52239f4235cc9e69057270e215442b886f28823da4a65961310c6488c6f88e7729ca17042e490ab06a2588442d4f578d7a218c13e8f571ed2532ca208f869a6b1fac43694ab10dd3e86b07938710aa4f3482b88452ad5583e9c38855279a415cab59349279a415c42b886f1ed2583c7d08d0b278a2194b10885aac1f4e1c42a88571ae63da4a6594412c1e584c431560f90ae4e1c42a93cd20ae35cc7b494cb2c1e16042e485c10a4a539443794ab288242fc66d9373109e34d485591192a0e53d442c8e6b179208e413e94171e9a3f3c7a3931126ed39aea2f8b011562215c7b49373109e4f3482b938710aa55aca208d732996539429285c10b92160485594f510b24d448d893652a762c447888b191f3a45cc7f28bf510ca21bca5587eb14fe31ac735834d068e4cf49858a9714de2a945438ff915422c34aa58feb161245bc8c58e9122e23a6c92391e326ee39cc5a18f072aa243f45bc51e390ae4f3482b938710aa55ac7b4886f26e6213ca208d732996539429285c10b92160485594f5250e1bfc40891e328b63d1a735c859288235cc42b93cd10de52ac3f58f6926e6213c735937710024a1ca2dc85910aa00fca2d85532406579c05090689cd721bc82b8e7310b639ac1ef90e31f9e4012a7ac86f007e53d47ef90b2a23342ac6b98857270e2154a0d93cd20ae55ac43794ab0fd63da49b9884f007e44649558e7310b63a3c73583df21c63f3c80290fd069a3e9c8dd5119a996510401f928711e2204488c947f2bcd42ae6b98857270e2154a0d93cd20ae55ac43794ab1ed2532c3f59373109e00fc43890ab1c921e843fb92ab250e44648df8e6907020e0c1a683471fde43b49e3937ea23352aca208fcf0542438c90091251c7e216430b91189cd321bc80288b910b542ae6b988571ed2532ca2093cd20ae4e1c42a956b10de1fac9b9884f007e39cc8558e691cd6442482c90e310b23f3cb0394f51ae242ca69ac86f06a2588442d560f90de215c9e690571ed239dcb078f4b200a22e442d5387a70e21ba8dbd62110b54e1e42b905d1a1621941a893cd20ae588442d50bf9996333440c94aaa0ab342c4328f4b06a241529e6d45f10ae3da49b9884f1ae64f3442a919720ba14a476988511d6e52048938d0b244e174476088651bee42fc43181dd270e01048db8d352bba219c116827d1d9a3f248728d8f1b3647848ea8e711bfa36ec74793dd1d6211249308574abbb215c9e6885520ba342c4328f6926e6213c85f945f1ae6465c428886f234221b47da81ad10b542fe42b93cd10aa4174685886528be35cc769909b0a5217448cb88511ed24d0c85f886710de5774a5a83511dff219c421884710aa3da4ab294d303aa3bfa8f3c1ad10b55776aee886ca17f4f3442a905d28be215c6b98ed3253e27a468588652136400c2948f69244e3adc8cb89cf10a229f45809373109e08c485f886d19961ecc43783511e96422482d81e903d646348f3933d152e336ca8d8845108e20fca838c6b2c0e21c48ce90b726324ffc9318d1d10b5498e5588b7916863aa2a8dd51b2892498c79750bf90ae4f3442a8d731ed214a49a1886f1ae6215c9e6885520ba517c769909b1a16219411885290ba23adc8cb88511ed24dcc42783511e9642fc82d9193108e210ca6985d710b6347491051938502219411895a72326447c8ec94bb2c2e55648ce85d710e221649a583a920dd4f3642b93cd10da37ec7a48d731c2e219c6ae88470e1e4134437941b25e24df4a8d906b23da439481a92889c2f215c9e6886d1bf64d2470b4f4d90ae46547a691bf24463f3ca45555d9e2a2ac442b90012a96)) (q (ReplayFast.packedGroup 6 0x215c8ca886517ea37fca7c90af298d37fe5808ab114fa215c7b488550a52398c9b987cf27d654a4a9d8b11107e21c49cb8fdf263251948eb8f7d23a63f9478889cf249e46c45378a87154e3fe4586917522e64604769881523c253b46dd8dff1ee62c6c42d8e5f20923fac1ef8bb31d8245bc97095b71b4a5254aa58bc127d236a45848b4322da4b1c8c58ffb28125522769c85710aa3b4c7609048a32f215c7b488552aea14a4a32909923ae3df49b9931719b6332c3f1886d107e541c860949d18d6219c53e90572b96465c80c90870ba23b0480189cf201247846dd904910ae3da429491d31bfe37dc73188711fca2c04788946526e62ac46df94bb2c2e3eecae2936310b2428442d8b431dde26d49608dcf1baa37ac7148fff0b7646c48e891912302499c9378f131f163c2c776953b150e45445888aa71e2a3e747fc900122ae2c34aa58da51fd62c247fd918b1e4a5024a9e8bc32a7e45b49f6955d17c21f3c71b8ef0a1335274433931710da20fc4388fe526e6336c66587e32a0e430442b88552aea2c046358a7d156234f4685858520aa3d2c4328a9910c608c484c90af2c0e4c644e782bd216e50349ff8b431d5143069b9931719b61f8c42b88552aea2c04a4e8c6b10ce519453e8f6915624a1c13e8281114a09a4431886d1996503486090af107e213c4e788712206541c8308fe522aa3d145bc907d1a1616144328a9927e24eec9ff8b431d5141f65808ab114fa219c134940d24f646c4789953b16223f9413e886310aa215c140886d0f66273c860884f0a524d0c5e488a5250e32b47888c6b272e41f482b85d123b64abcad385df1eaa44d47b9885916363a2cafc912926ae3e749e59163232245cc8d293ff1e16460478a8a8720022a9c790954b161a2c247f5918b22de50248b88da52a7e3a649239149210648b442d507d90ce09a442b828110da09f443190c1109e215429493430f66229494393971fbe41f472b85d123b6177ca4188589caf4e5c4338fdf10ae215429488631cae4d0a7a2c86d107e21c442b8f6910aa5194860884f2aea14a49a187b3215e4dcca4e8867272e3d1473191d31bea3edc82b8f611fbe53aa7dbc85710aa14a443393970ba2476c95785df226a3dcc42c95f9279642d27a2c1d510da20fc43888571ed255d442a94650f663d142949343215e4dcc3f1949d10ce4e5c6858f4b10ca08c47db838f08020fec9fe9610a62f215c42a9465262e404c0d6885aa62f4c5c0d6885aa62f336ca558ccb10da51044e7885528ca527443388571ed2532caba8529160231ac9b98ab116f23cbc9f48da9262e46544328d0b0f9a1f3c3e491d71efa4bdc7e782a126324d8442c8b190c2e53b49a288712a0e2d0c3d18fe525b2388a9b0c85710aa14a4aab8e011a16475c43690491d824d842e992010fda58142ee8df72012216c77793251b92428473991e10b7a4aec72d8e5f0a8a49dc93c887509a61d5c70993ab2b8219e473f52f790ae21542948867299646544328d0b10da46fc97b8e5d1f7a22e442d5317a14652ac436885710aa55d4294949d10ce51949b993971ed24a1c98b944904fa4ba495d8f55101e415c43191e1218244d42f5884f1d6e342c84d8f4b10b221942e98231290a569c84491a503d24ca2abac86f035e216aa4ed49d10ae2154a328f692b3255d442d549d9aba2154a32937310ae3da4436949d0a523bfc4289179288245646ac87e310864a0c2e9886f10ca4e6c0ea922123ba43cc2ec91b8a3bb21b48bc887110b20ea48ee4eff9dfe409442d4eff90ae357477f928310ca2154436949d0a5251942e9947126e64e5c7b49559244221c443794d32b3a175cb08934329413bfe77f886d293a2c04788885710aa14a46ae8ccd28ca29f49b993971ed22ac48ac91ed1f72400c4e7884f2a063d4c5bc90331e5e55649108871214621bc66d94d32b7a439c9a886130c2a457ca9491b110b62d0ca9d8a6f1ffe2c4454391811f3a2a9c8ab8ff91b4a2c347f58ffb1e4a54f45e1916d208e46849a193690a7e14ec2eb85e91cc61744a9389b529024a7c779962113d21fd4634955d24ce56e2823cb4310b62154873886f2a06215c2948b0110da29f49cb886517ea342c95187c92aae475c8e894ed268a3df4872886317960a148238c69231e2ecc72a93e1246e49c4779518f956254a4a9d8b111f3a455c6d28aa71ff22c347f58ffb1e4a54f47888fff23022f0c8b6918f177a2f4c5f7955b26aa54fc925918518de462c7808b092ae2552c5f492a1265a56da823c8631b9221949518d0b10b621c43b7905f0472411c1c981e303ca07841ae8fd72b2647e484b8e830aea38fc2bd927709a53d4e43691591d82215c42a85291aba51947b481d51ea6219468591d710de3df4a5586312aca585c6ee90489ea72154437886d03aa3ee44278ec110ae14a46ae946526e64e5c7b494ab0fc618c4ab296171bba3d4c8d64eff90ae2154436949d0a523574a329373272e3da472887cf1c9e40648cb8ed30ba2219443791e1109e2144a5588431dfe534c6ee85d7299a585cae9537390ae3da45588d7326e6213ca2f8b01279a415c9c3886718d2357494d886520ba211c424884310de336c4368ccd2a0e21c41a88e77278a4074969885514fa489c8d094d3224e4d0c7238e451d161eb43f88f511c2a540c4e795ad253e) (ReplayFast.packedGroup 6 0x55d46fd9373272e415c7dc900510da55ac1978867291a210ca0d8871255a3f3cace9610a00b3ee442b9575269237ea7dcd37320ae21bc9cb8fb9200a22e442d4fb99f7251946ae886710de52aca208d7310ae55d46fd8f6927c6394443382a910ca3f3c42b8f4b24020a846df94612c2642cca4191cb10c6213c9438fab0a6219447408d1f0ba6474c84790df1bee37247758fb124e64ddc2de8eee9ca321bca55886d26e6215caba8b0115623944a328d5d10ce0aa443287c927d651044e78dfb05420a9c98c924f236254bca9d8b1114de1f343f6918d17ea3f3c7a58c6b1b7e42fc66d8f111ae63da442c8b191f3a45cca7285c12c0a16b45a18fb122ae216c74881ad1c522de47d291911b4a541c8c18aa71ff22c347f58ffb1e4a2f0c8b6961310da2ac442b886317924ddcaa892a11efd53969b98e5110ae51946ae886710de0aa443287c9288255d46fd8859295621b49f18fb91b7e35cc2e994e50a5214c47a3884f1002584c7f9886326fe4ddc30b928728b621c27dcd4651aba219c43794ab28824dcc728905710ae55d46fd93971d823ee42e485c3274a213c84e885929124cc415482a710ca51f442c88571ed2426c8e99575274a3b046ae88671b7e51046b98dfb25ce584c8a091c528f6494c4318fab012a4ddc7b9914d240e428c917547d9b7e52ac43694411ae63c24ace887128fa4712998c86f200a22e442d548990de0a84a44509d9aba219c6df886f213a520c9989489a9124012a32cd7310ae3da4797886f035a216aa4ec5311f72172aabac86f10ae2154aba8529293a31ac433946526e64e5c7b48da3262e0a9c75b91d723a63f348e791bf047208fc431945d14fa215c7b488550a52398c9b987cf27d654a4a3291d710c610f44e7936910b24d5c92791b114de2a1c5538b1b268644d45e48cdb0f9a3df413a82a71aa22c045588089216a41245bc8dbf01c60b64aac8c5b223e415c1cb9087255e21b46658f7f2a0e216c5a190f6a23f4dccb0888b910b546fe42b8f6910aa55d49b99397293a219c6d19317054e3adc7e687cf04ea51948df911f1b7e585caac8e012c2222e442d4e0190e2215c42a852923a638047319057072e0e7484385d110da530c99e8df729da42847778dcf0b7649b42ba51cfa72e219c1538eb704ea215429482310d3e465488f8dbf2c2e55648e78dd926e247447008ec1109e37ac0f38ec91fc237d47b29057214217427e6c8571ed22154aba852926e64e5ca4e88671b464c5c1538eb723a651948eb8e6304ea21941189195223e36fca6596172ab21f8c7e6884f2416415c8574fcd9c02219413a82a710aa14a404481e71d923f347f08df51b7621b482b839d1f76421c2e8885921423bbc6e785bb24d249ac93694050aea390c9ee90830aa93ade75b8d3d1a16213c432823120b5368e42b88552aea14a4a4e886728ca4dcc4288da329f2415cb0888b910b54c5e42b88552aea14a4a4e886728ca4dcc9cb8f69262e1f8c860909903aa03bc31f900d232a398c8eb88651efa1f3c9c1886d107e3d7443894ed1d9e3fb442c91a5296e06f47e895a70ba54e0e3e78f7d10ce03bc42a8529272e4e0c431945d11ae10f49b4923d2ba62164a4a96111af242d284cd0c126e64c5c3f1885710aa14a4a4e886728ca4e5c7b48b7921323f7c75b8d3d1a1641547a5884f10ca218c118919520e64d0c84494bb2c2e55640f488712c0e415c8c99526ac0f581c9b993972c22514c1fc92929fbf2de484c90c126e64c5c42b88550a5252744339465272e3da48eb8f7d1fbe465443287cf1ab248847ec95cb246a2164a0891a528c235c475e5235a9da439440f9234ab972154ae58ec12091356642b90c11ed22154aba852928ca475c7be90991ab23cdc82b8ed29e6f4c5c6ac862f10ae4dcca4e90c11ed22154294946523ae3df44338f37292a3b048244f3791d621c47f690a31d7a584479b83f91e12354a6acc85710aa14a46ac4fdf96f2426442b88550a5251947b48dbf2ab23f7c4e78d599ab238ba7efd49d10ce21c47f288571ed22154aba852923a65194b0b8e0101da038ca5d8dbf21324dcc98b8cdb0fc62c04635939715623f7c1ca95271bee57149b1885b168626d482f912920323334a6995070bae47849a18e4f284a388a80cc85528ca55d482b9019109e215c2949527262e52744339373272e3da440f83c723c239ec8378f6523253f7ea4e886710e203b4071909926e64c5c9cb8fdf263244a4b0888b910b544a6a4e886710e23f94881885528ca215c7b494bb1b7e55d42948e6326e6336c3f18cad160231ac53e8ab11f9e0aa4894949505aa4dc45fa93eb2006578c1b2836710b62d0caaf8e2907be3ccc1d48859163253b49a2881f10c62f2c66694ff22a942669b9931719b61f8caba8b011e22215c42a8529293a31ac433946514fa4e5c7b48ab110da332c41f88712a0e3f9484c8e63232e3f7c98c8dff1b7e52ec07180ed1c5e273c92791b11e2654ec58890af1f9e44a4a4a82d526e24fac8018a6f10b62d0c5438e2907be45a455391ef2b6e46047fc836506ce552c586955f161245d4754917722ae4b647fd8da50f463c94a76953d17862c6c8b6955ca15f4dccb0888b910b538be9b98857293a219ca7c8e2f2c2137fe8cb909926e64c5c66d8ccb0fc621b441f9507218255d4a4e8c6b10ce))) (q (q (ReplayFast.packedGroup 5 0x440c8aa959910ce21c47f28f111686216c82b92f9109e51044e794cb1e5e31ac5bc8b0126e64e5c55887cd0f9e1f249f08cad27d64c8440092a914fe4df483891951fda218c5e590e517ea4494a0b929d0472433486794272ac22c64153816d27764ffca0682c329fd3c4691d88572aea4d246fd53e18f9e1f249f052a9a50e09f49548862a9574d24a55523ba0ae21bc6b988572aea37ec7b4886d29560cbc91d8f1110b2488414090f5214e21c442188eb2ab2585c8ca8fd92c2647dc43288632af6536c8e052219e22216442b957510de21b491d94ab20ae35cc9b993971ed2219c6ae88432836488443895651a96428c1d4852902764fea788c8572aea21bc436923b065e37eca5590571ae63da497c884f1e223c249108dbf11c23f64a46885b10ce0fb41f18281222641d291dd4ab1ae637ec0ea863f283648ecab288669e23215caba8dfb20ae4be4427803f26e621bc43694ab0fc632b41978ccd19b62c047888d731ed22ac45bc92ad108623acaac886718d6585c7ec90db20e6523414090f5298a47dcb0993f5239635148428df31d6a21945fa8397072a367403f85830a66218c5e4822b032e3f0c1508fed14fe3bec5a181690f924c2454c959f163241d477e8f471ffe34bc6bb915527e64604aaf8bdf1cf2491489752ad96f2215caba8dfb20ae4be4427803f10da0cbc43794ab10e24ab414093d11ab63e446df877129a9356e5a188712aea21b419788571bf60a048538b1916022ac46ad886f2ad60e5442d91611d5e2c447ce91571b4a3c447ff918127a20e5ca06927b23624d945528ff9161a3fac7fd8f25178645b4a9e8fe519b633349b994ab0fc6541c82b92f9109e00fc6b98f691d82456480190db238e273c88695c923223c2c8c18aa12a962c248c591852a7e52448a08c6b1a4e39843e793eb2ade4ffc9b3922aa283215caba8dfb0502450407680e310b621c47b48d7321b657248ac89cf109e00fc76091c7200621bc1ca916116860e5ca069373272e52ac3f1832f2ac22c0455882db05ca1db48f793bf06aa0d9c7c1930b2abe14a48ae9131230e3a4ca1995932aae21945fb936b29dd564e42d83950b0a564c71e91d0a55b336c666937310de21b4a5587e32a0e21c45bc88572aea37ec82b92f9109e00fc6b98b01272e3da4558886718d23574a0d922116863b048ac91ed200655946a592ad2146184c30a89cf2a06050429492f521ce3f3c3b492a31a461d8c8998d3f0ba25844432932d1fea27a473191d32b4e176c2eb85d9072e401c8d08e87234e47cc2b28dbd0cba10ec43a85711b8a2a5c91791511a5255bc73683c51afd415e4378d7310ae) (ReplayFast.packedGroup 3 0x213c43794ab26e64e5c7b48d0b0f9a1f3c3e48df71ce6394c943929d1aba4a0c951870f1f5e3fc47bb8862a53b219c077929d2532218a6fbc8570a4a17446fb9556a5334df401f92991ce641ac943936cab33215caba8dfb1ae6415ca4e884f007e21bc91d94ab26e63da4acc88671e22510476c94cb21464be442c961310c64df47aa906d0f9e1f248598e891cf61fdc3fc8fd51ce541b643388650462532c154906d232a213c01f8ef6a5f335cc91d88571ed2566443395751bf63c44a65886f2956415c97c884f007e3e9c43282a9232a505c7d68ef710c53e9eaba88571bf621bc91d94ab1996336c7b48d731f4e)) (q (ReplayFast.packedGroup 2 0x4dcc7b48d7310de415c91d94ab293a213cacc93492882219498f906d10ae55d46fd923b2b324d246b9886f2956415c9b9949d109e5104432931f26fa07549cb8d5d283647b4387904d28ee4394a2393bd25ad4c7e9cb886306664c7c8cf87e12481510642b95751bf648ecacc9349288207546b99057293a) (ReplayFast.packedGroup 0 0x21bc42d81ad10ba21bcaba81af10b555d642b95751bf6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000142000000000000100020000000000002100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000142000000000000100020000000000002100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000142000000000000100020000000000002100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 61, 113, 128, 181, 186, 188, 252] 0x1000000000000000142000000000000100020000000000002100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
